# Mathlib 161 件の再現と比較

Lean と Mathlib は v4.37.1。対象は Basic/Logic/Basic、Data/Nat/Basic、Data/List/Basic。
元の定理に含まれる `:= by` 行から字下げされた証明末尾を測る。ヒントは元ファイルの行番号に対応した手選択のデータである。

```sh
lake build
lake env lean Experiments/Examples/Settings.lean
(cd "$MATHLIB" && lake exe cache get Mathlib/Basic/Logic/Basic.lean Mathlib/Data/Nat/Basic.lean Mathlib/Data/List/Basic.lean)
python3 pilot.py "$MATHLIB" --minimize --audit
python3 pilot.py "$MATHLIB" --minimize --audit --matrix
python3 pilot.py "$MATHLIB" --minimize --audit --set eye.grind.suggestions=true --set eye.suggestions=true
python3 pilot.py "$MATHLIB" --set eye.order.basic=rfl,simp,grind --set eye.fuel=128
python3 pilot.py "$MATHLIB" --set eye.enum.localWeight=0 --set eye.enum.exprWeight=0
```

各実行は `.lake/results/run-*/` に分離する。各条件の settings.json は追試用設定、metrics.json は集計、
plain-failures.json はヒントなしでの失敗行、selected.json は採用したヒント、unsolved.json は未置換の行を示す。
試行時は計測のため eye.stats を有効にする。明示的に false にすると heartbeat とキャッシュの計数は行わない。
`--matrix` は追加5機能をすべて無効にした条件と各機能を一つずつ外した条件を加える。
`--minimize` は引数を末尾から一つずつ除き、再コンパイルする。最短性は保証しない。
`--audit` は置換定理の推移的な公理依存を各条件で検査する。
任意設定で未置換がある場合は、比較用コピーに原証明が残り、全件置換の line_ratio は null になる。

## 前提候補

- `eye.grind.suggestions` は `grind +suggestions` を独立の追加探索として試す。eye.grind の設定にも従う。
- `eye.suggestions` は Lean.LibrarySuggestions の候補を取得し、重複や現在の宣言、非定理などを除いて、書き換え・直接適用・特殊化を試す。eye.library を無効にしても候補源として使える。各処理は library 側の共通スイッチにも従う。
- どちらも既定でオフ。Eye は Lean.LibrarySuggestions.Default を読み込む。`set_library_suggestions` で選択器を差し替えられる。候補の上限は両経路で共有する。
- 非同期の宣言処理で Nat の候補検索が待ち状態になった試行があったため、ランナーは `-DElab.async=false` を使う。通常のライブラリ利用でこの設定を強制しない。

## 今回の試行

| 設定 | ヒントなし | 置換 | 行数 | 文字数 | heartbeat |
|---|---:|---:|---:|---:|---:|
| 標準 | 114 | 161 | 238 | 16,057 | 265,104 |
| 前提候補の両経路を有効化 | 115 | 161 | 236 | 16,012 | 292,888 |

元は496行、20,908文字。行数比は 48.0% と 47.6%。両条件とも公理監査に合格。
heartbeat はヒントなしの試行のみで、約10.5%増えた。Nat.div_right_comm の成功経路は grindSuggestions。

### 既存5機能の切り替え

リファクタリング直後の非同期実行による比較。前提候補の両機能はオフ。7条件とも161件の置換と公理監査に成功した。
現在のランナーは上記の理由で同期実行するため、計算量の比較には同一の実行条件を使うこと。

| 無効化した機能 | ヒントなし | 行数 | 文字数 |
|---|---:|---:|---:|
| なし | 114 | 238 | 16,057 |
| 5機能すべて | 108 | 244 | 16,587 |
| library | 110 | 238 | 16,213 |
| skeleton | 114 | 238 | 16,057 |
| memo | 114 | 238 | 16,057 |
| generalize | 112 | 243 | 16,390 |
| specialize | 114 | 239 | 16,133 |

標準設定は旧実装と同じ結果。generalize だけを切った場合は旧実装の113件・241行から112件・243行に変わった。
