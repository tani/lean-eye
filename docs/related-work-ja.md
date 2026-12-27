# Lean-eye の先行研究と実験設計

2026-12-27 調査。対象は Lean-eye のコミット `80e1ff2`。原論文、著者公開版、公式実装・マニュアルを対象にした関連研究の選択的調査である。査読済み論文とプレプリントを含む。網羅的な優先権の調査や他システムの追試は行っていない。

## 研究の問い

**検査可能な証明を再構成するために、著者はどれだけの情報をソースに残す必要があるか。探索予算を増やすと、その量はどう変わるか。**

固定した環境と定理文の下で、著者が保存するのは `by eye`、補題や中間命題を伴う `by eye [...]`、または穴のある証明項を伴う形とする。再構成結果が元と同一の証明項になる必要はない。保存されるものは定理の型とその証明可能性である。元の証明の復元、数学的説明の保存、カーネルが読む証明項の小型化は別の評価を要する。

## 1. 理論上の比較

| 文献 | 何を比較するか |
|---|---|
| G. Dowek, [A Complete Proof Synthesis Method for the Cube of Type Systems](https://arxiv.org/abs/2306.05835) | λ-cube の8体系に対する完全な証明合成と効率重視の不完全な変種を記述。完全な探索と高速化の関係には先例がある。 |
| C. Norman & J. Avigad, [Canonical for Automated Theorem Proving in Lean](https://drops.dagstuhl.de/storage/00lipics/lipics-vol352-itp2025/html/LIPIcs.ITP.2025.14/LIPIcs.ITP.2025.14.html), ITP 2025 | 最も近い Lean の比較対象。型に従って候補を精緻化し、証明やプログラムを合成する。論文の §1・§4 は当時の Lean 翻訳で商型と宇宙レベルを扱わないと明記。現行版にも同じ制限があるとは仮定しない。 |
| 同著者, [Implementing Dependent Type Theory Inhabitation and Unification](https://arxiv.org/abs/2603.01463), 2026 | Canonical-min は対象の依存型理論で健全・完全な項合成と単一化を扱う。メタ変数の制約下で項を列挙する。DTTBench も提案。Lean で実装した理論と Lean 自身のカーネル API を仕様にする研究を区別する。 |
| J. Limperg & A. H. From, [Aesop: White-Box Best-First Proof Search for Lean](https://people.compute.dtu.dk/ahfrom/aesop-camera-ready.pdf), CPP 2023 | 規則と優先順位を使う探索。論文は公平な探索時の規則集合に相対的な完全性を予想として述べる。Eye では優先候補が不十分でも式の列挙により被覆性を示す。 |

### 完全性の主張を限定する

[Kernel.lean](../Eye/Core/Kernel.lean) の `Derivable s t` は許容され、型検査と定義的等価性の検査に成功する式の存在である。[Driver.lean](../Eye/Core/Driver.lean) の `eye_iff` は任意の固定された候補関数について、探索ブロック列が有限回で成功することと、目標および全必須命題が元の文脈でそれぞれ導出可能であることの同値を示す。証明の核は式の符号化の往復、候補列の被覆、公平な検査、窓拡張後の成功の保存にある。

- 空の必須命題リストに特殊化すれば、導出可能な目標には追加の著者ヒントなしで成功する有限の探索窓が存在する。証明項に依存する上界は、目標だけから実用的な予算を計算する方法を与えない。
- 候補生成後の探索に対する定理である。エラボレーション、利用者が指定した任意の穴埋め、有限予算の既定設定、カーネル実装自体の正しさには及ばない。実装中の局所変数や unsafe 定数など、許容性条件の除外対象を明記する。
- 「完全だから圧縮できる」という因果関係はこの定理からは出ない。完全性が支える表現の限界と、限られた予算で実現した圧縮の実測を別々の結果にする。

## 2. 証明の省略と再構成

| 文献 | Eye との関係 |
|---|---|
| [Translating Between Implicit and Explicit Versions of Proof](https://www.lix.polytechnique.fr/Labo/Dale.Miller/papers/cade2017.pdf), CADE 2017、および [ProofCert の実験資料](https://proofcert.github.io/translating-between-implicit-and-explicit-versions-of-proof/) | 概念上の重要文献。暗黙の証明情報を明示化する elaboration と、明示情報を省く distillation の両方向を扱う。Eye のヒント最小化と再実行もこの観点で説明できる。Eye が同論文の証明書体系を実装したわけではない。 |
| F. Wiedijk, [A Synthesis of the Procedural and Declarative Styles of Interactive Theorem Proving](https://www.cs.ru.nl/~freek/miz3/miz3.pdf), p.17 | miz3 では参照する事実を与え、手続きを省略すると既定の証明器が複数の方法を試す。`by eye [h₁, h₂]` の利用者体験に近い。 |
| [Isabelle Sledgehammer 公式マニュアル](https://isabelle.in.tum.de/doc/sledgehammer.pdf), §§2, 5, 7 | 補題選択、一行の再構成、前提の削減と再構成失敗を扱う。一行化に先例がある。前提数と再実行時間を測る動機になる。 |
| T. Zhu et al., [Premise Selection for a Lean Hammer](https://arxiv.org/abs/2506.07477) | LeanHammer は学習による前提選択と証明再構成を統合。利用可能な補題の集合を揃えて、ヒントなしと補題名供給時を別々に比較する。 |
| [Draft, Sketch, and Prove](https://arxiv.org/abs/2210.12283) と [POETRY](https://arxiv.org/abs/2405.14414) | 証明骨格を作り下位目標を埋める発想が共通する。骨格を誰が作るかが重要。手選択の部分項を使った結果を全自動成功率に含めない。 |
| Y. Nagashima, [Definitional Quantifiers Realise Semantic Reasoning for Proof by Induction](https://arxiv.org/abs/2010.10296) | 問題と関数定義を解析して帰納法の引数を選ぶ SeLFiE。再帰で変化する引数を一般化する機能は帰納問題だけの層でも評価する。 |

## 3. Lean の証明短縮とコスト

| 文献 | 実験への示唆 |
|---|---|
| J. Limperg, [Tactic Script Optimisation for Aesop](https://sigplan.github.io/OpenTOC/cpp25.html), CPP 2025 | 探索から明示的なスクリプトを生成・最適化すると再実行の探索を省ける。同じ目標で `by aesop`、生成スクリプト、Eye の長さと再検証コストを比較したい。 |
| R. Ahuja et al., [ImProver](https://arxiv.org/abs/2410.04753) と A. Gu et al., [ProofOptimizer](https://arxiv.org/abs/2510.15700) | 前者は長さや可読性など目的を指定する Lean 証明の書き換え、後者はモデル生成証明の反復的短縮を扱う。原証明を入力にできる条件を区別し、Mathlib の人手証明とモデル生成証明の数値を混ぜない。 |
| J. Lu et al., [Lean Refactor](https://arxiv.org/abs/2605.20244), 2026 | 長さ・コンパイルコスト・バージョン間互換性の多目的最適化。同じヒントが別の環境でも通るかを測る動機になる。 |
| S. Rao et al., [Par for the Proof](https://arxiv.org/abs/2611.36985) と X. Guo et al., [UnderPar](https://arxiv.org/abs/2612.07926), 2026 | Lean Refactor Arena の報告。トークン・heartbeat・複数ツールチェーンでの確認や、モデル呼び出しを使わない局所編集の寄与も扱う。記号的処理の採用だけでは差別化が弱い。 |
| K. Rögnvaldsson et al., [LeanLean](https://files.sri.inf.ethz.ch/website/papers/rognvaldsson2026leanlean.pdf), 2026 プレプリント | 保護定理を維持しつつリポジトリ全体を短縮する。空白・コメント・import を除く Lean トークンの削減率を使う。Eye は各定理文と補題の境界を固定する。測定単位と比率の向きが異なるため数値を直接比較できない。 |

## 4. 実験計画案

### 現在のパイロットの位置づけ

[測定コード](../pilot.py) と [集計](../README.md#mathlib-の小規模実験) による。Lean/Mathlib v4.37.1 の3ファイルで対象161件。ヒントなし114件、空欄なしのヒント16件、手選択の部分証明31件。Nat はヒントなし 0/10、Logic は 54/59 と分野差が大きい。開発用データとして凍結する。

| 数値 | 解釈 |
|---|---|
| 238/496 = 48.0% | `:= by` の行から数えた残存行数比。削減率は52.0%。 |
| 16,057/20,908 = 76.8% | 同じ範囲の改行を除く文字数比。行を連結する影響を受けにくい。 |
| 2,239/2,494 = 89.8% | import を含むファイル全体の行数比。 |
| 244 → 238 行、108 → 114 件 | 追加5機能の増分は6行とヒントなし成功6件。全体の258行減のすべてを新機能の効果とはできない。 |
| 187,435 → 263,926 heartbeat | ヒントなし試行の合計で約41%増。採用した161件の再検証コストは未測定。 |

旧版の111件とは対象が異なる。同名94件も型と環境の一致は未確認。単純な時系列比較を避ける。

### まず実施する実験

1. **標本を固定する。** 開発3ファイルを除外し、分野・元の証明長・帰納法の有無で層化する。短い証明も含める。対象抽出と除外理由、乱数種、コミット、依存関係を公開する。定理の直前の環境のみを使う。Flyspeck を開発順に再証明した [Kaliszyk & Urban](https://arxiv.org/abs/1211.7012) が参考になる。
2. **入力情報を揃える。** A は定理文と直前の環境のみ。B は元証明から機械抽出した依存補題を追加。C は元証明から機械的に部分項を削って穴を作る。D は人手でヒントを選ぶ。B・C は今後の実装であり、現状の JSON は D。全条件でヒントのトークンを算入する。D では作業時間も記録する。
3. **比較手法を揃える。** A で `simp`、`grind`、`aesop`、[Lean 標準の候補探索](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/)、Eye の内部手法を順番に試す単純な組合せ、標準 Eye を比較する。候補提案型では採用スクリプトを保存する。外部依存が許す場合に Canonical と LeanHammer を追加する。B では同じ補題リストを処理できる手法に渡す。手法間で使える構文の差を記録する。
4. **完全性機構の影響を測る。** 優先候補のみ、列挙のみ、併用の3条件で、成功をもたらした候補の由来を記録する。列挙を局所項と一般式の符号に分ける。一般式の寄与がゼロでも報告し、公平性を維持する費用を示す。現状の5機能オフ条件はこの比較に代用できない。
5. **予算を動かす。** 定理ごとの heartbeat 上限と壁時計上限を事前に固定し、複数段階で測る。候補生成・ヒント削減を含む一回限りの最適化コストと、保存した証明の再検証コストを分離する。元証明も同じ条件で計測し、並列数とキャッシュ状態を記録する。
6. **正しさと再現性を確認する。** 変更前後の定理型、許容公理と公理依存の増減、元の証明や将来宣言への参照の有無を確認する。個別ファイルに加え、置換後のファイルを依存順にまとめてビルドする。別バージョンへの移植性は元証明も通る共通集合で測る。

### 推奨する主指標

各定理の元の証明本体を p、予算 B で検証に成功した候補集合を C(B)、Lean 構文トークン数を L とする。定理文と `:=` を除き、`by` とヒントを含める。コメントと空白は除く。候補集合は手法別に作る。

**全体の残存比 R(B) = Σᵢ min { L(q) | q ∈ Cᵢ(B) ∪ {pᵢ} } / Σᵢ L(pᵢ)**

失敗時や長文化時は原証明を残す。成功例だけを集計する偏りを避ける。同時に、長くなっても Eye への置換を優先する実験を分け、置換率・長文化件数・置換後の総量を報告する。全自動、補題付き、部分項付きで曲線を分ける。中央値、ファイル別の結果、ファイル単位の対応付きブートストラップ区間を併記する。共有の追加定理や専用データを新設した場合はそのサイズも別掲する。

最も有用な図は、横軸を再検証コスト、縦軸を残存トークン比にした散布図と、探索予算別に必要なヒント量を示す曲線である。現在の実装が見つけた最短候補は、理論上の最小ヒント長の上界として扱う。
