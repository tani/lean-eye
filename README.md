# Eye

名前は数学英語の *by eye*（見て確認する）に由来します。

Lean 4 で、目標と補題の命題を渡して証明項を探索する実験的なタクティックです。
Lean 4.19.0 で検証しました。Mathlib や外部の証明器は不要です。

## 実行

Lean のツールチェーンを利用できる環境で、このディレクトリから実行します。

```sh
lake build
lake env lean Demo.lean
```

最初のコマンドはライブラリ、回帰テスト、48問の開発用テスト、公理監査をビルドします。
ライブラリだけなら `lake build Eye` で十分です。
2番目のコマンドは補題発見のトレースと主定理を表示します。

別の Lake プロジェクトから利用する場合は、両方のツールチェーンをそろえ、
利用側の `lakefile.toml` に次の依存関係を加えます。パスは配置に応じて調整してください。

```toml
[[require]]
name = "Eye"
path = "../Eye"
```

`lake update` の後、利用側の Lean ファイルでは次のように書けます。

```lean
import Eye

example (P Q : Prop) (f : P → Q) (p : P) : Q := by eye
example (P Q R : Prop) (p : P) (f : P → Q) (g : Q → R) : R := by eye [Q]
example (x y z : Nat) : x ^ (y + z) = x ^ y * x ^ z := by eye!
example (P Q : Prop) : ((P → Q) → P) → P := by eye_prop
```

## 数学的な助言の与え方

[Demo.lean](Demo.lean) の `cat` と `rev` は独自に定義したリスト連結と反転です。
次の例では、依存する補題を先に列挙し、自動発見を切って実行しています。

```lean
set_option eye.discovery false in
theorem reverseTwice {α : Type u} (xs : List α) : rev (rev xs) = xs := by
  eye [
    ∀ a b : List α, rev (cat a b) = cat (rev b) (rev a),
    ∀ a : List α, cat a [] = a,
    ∀ a b c : List α, cat (cat a b) c = cat a (cat b c)]
```

- `eye [P, Q]` で `P Q : Prop` なら、両方が必須の証明課題になります。目標だけが解けても成功しません。
- `eye [h, P]` で `h : Q` なら、既証明の `Q` を利用して `P` と目標を証明できます。
- 命題を証明できた時点で後続の探索に使います。証明項に一時的な局所仮定が含まれる場合は、実際の証明項を代入し、元の文脈で再検査します。
- 補題の発見を有効にすると、この例は `by eye` だけで通ります。`set_option trace.Eye true in` を定理の前に置くと、証明できた補題が表示されます。
- 多相の定理名では、裸の識別子に残る暗黙引数を一般化したまま、レベル0と文脈内の宇宙パラメーターで試します。複数の宇宙を異なる値に具体化したい場合は明示的な引数を渡してください。

## 入口と計算資源

| タクティック | 動作 |
|---|---|
| `eye` | 高速な探索と式の列挙。既定は各義務につき64ラウンド |
| `eye (fuel := 4096) [P, Q]` | 有限の探索窓を指定。0なら証明候補を採用しない |
| `eye! [P, Q]` | 同じ候補を使い、1、2、4、8、… と窓を拡大 |
| `eye_enum`、`eye_enum!` | 高速な探索を省き、局所項と式の列挙のみで探索 |
| `eye_prop` | 古典命題論理の判定器を反映して証明 |

各ラウンドで優先候補を検査し、解けなければ同じ位置の列挙候補も検査します。
偶数位置は局所変数とそれらの一段の関数適用、奇数位置は任意の Lean 式の符号に対応します。
高速な探索では命題論理、簡約、合同推論、`grind`、`omega`、構造帰納法などを組み合わせます。
代数的な補題候補は型と再帰方程式から生成します。単位律、結合律、準同型・反準同型が対象です。
補題発見の候補は最大12個で、証明できない候補は破棄します。

`fuel` は列挙候補の位置に関する上限です。高速な候補作成の計算量や経過時間を直接制限する数値ではありません。
候補作成には残りの heartbeat の半分を目安に局所上限を設けています。全体の上限を無効にした場合も候補作成には局所上限があります。
`!` は探索窓の固定上限を外します。Lean の heartbeat、スタック、メモリ、キャンセルの制約は引き続き適用されます。
証明が存在しなければ無制限探索は発散し得ます。通常は有限版を使ってください。

## 完全性定理

[Driver.lean](Eye/Driver.lean) の主定理は次の形です。

```lean
theorem eye_iff (s : Scope) (target : Expr) (claims : List Expr)
    (hints : Expr → List Expr) :
    (∃ ps, Returns s (plan target claims hints) 0 ps) ↔
    Derivable s target ∧ ∀ c ∈ claims, Derivable s c
```

`s` は固定した環境・局所文脈・利用可能な宇宙パラメーターです。
`Derivable s t` は [Kernel.lean](Eye/Kernel.lean) で定義した次の条件を満たす式 `e` が存在することです。

1. 式と目標に未解決のメタ変数がなく、候補の束縛変数、自由変数、定数、宇宙が許容範囲にあること。候補中の直接の `sorryAx`、unsafe 定数、実装用の局所変数などを除外します。
2. `Lean.Kernel.check` が `e` の型を返し、型にメタ変数がないこと。
3. `Lean.Kernel.isDefEq` がその型と目標型の定義的等価性を認めること。

したがって、Lean のカーネル API に相対的な証明論的完全性です。
独立に定義した依存型理論とカーネルの対応、カーネル実装そのもの、構文解析やエラボレーター、機械資源の無制限性は証明の対象外です。
環境に既に入っている定理や公理も信頼境界に含まれます。タクティックがインポート元の全定理について公理を審査することはありません。

`Returns` は実際にタクティックが使う `block` を、外部からの中断なしに有限回実行して成功することを表す帰納的関係です。
`block_total` は各ブロックが解を返すか4段階進んで停止すること、`returns_sound` は返る証明列の各要素が対応する目標を証明することを示します。
高速な探索が返す候補列 `hints` には一切の正しさの仮定を置きません。
これは、候補生成の終了後、固定された入力に対する保証です。ユーザー指定の必須命題に偽の命題が含まれると、元の目標だけが証明可能でも全体は成功しません。

### 証明の構成

| ファイル | 機械検証した内容 |
|---|---|
| [Encoding.lean](Eye/Encoding.lean)、[Grammar.lean](Eye/Grammar.lean) | `decodeExpr (encodeExpr e) = some e`。宇宙、名前、束縛子情報、メタデータ内の構文を含む全 `Lean.Expr` |
| [Preflight.lean](Eye/Preflight.lean) | 構築前の束縛変数検査は許容される証明項を落とさない |
| [Schedule.lean](Eye/Schedule.lean) | 失敗した窓では両方の候補列を調べたこと、成功の安定性、複数義務の処理 |
| [Search.lean](Eye/Search.lean) | 具体的な列挙の被覆性、有限予算版の成功と導出可能性の同値、必要予算の上界 |
| [Deepening.lean](Eye/Deepening.lean)、[Driver.lean](Eye/Driver.lean) | 最小不動点としての無制限探索、再開時の保存性、実行ブロック列の健全性・完全性 |
| [Propositional.lean](Eye/Propositional.lean) | 古典命題論理の判定器について、全付値で真であることと判定成功の同値 |

例えば証明項 `e` が存在すれば、単一の目標について `2 * encodeExpr e + 2` ラウンドでの成功が保証されます。
これは有限性の証拠で、ごく小さな式でも非常に大きな数になり得ます。実用上の高速化は、主に列挙の前に作る候補によります。
命題論理の定理 `PropSearch.decideValid_iff` は任意の有限式を扱います。一方、対話用の `eye_prop` は反映時に8種類の原子と重み付き256ノードを上限とします。

## 検証結果

- [Bench.lean](Bench.lean) では、HOL Light に由来する論理・自然数・リスト・集合各12問、計48問を Lean に移し、すべて `by eye` で証明しました。
- これは開発用の問題です。Lean の標準定理や既定の簡約規則が使えます。一部の命題には既存のライブラリ定理が直接適用できます。HOL.jl の依存関係を再現した比較実験や、未知問題への汎化評価には使えません。
- [Tests.lean](Tests.lean) は自作関数の二重反転、リスト以外の帰納型、発見の有無、逆順の補題、偽・循環補題の拒否、無効な証明候補、列挙の境界、再開を検査します。
- [Audit.lean](Audit.lean) では48問と主要定理・実例19件の推移的な公理依存を確認します。`propext`、`Classical.choice`、`Quot.sound` 以外の公理があればビルドが失敗します。
