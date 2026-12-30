# Eye options

`#eye_config` で有効値を表示する。数値は自然数。順序はカンマ区切りで、重複不可。指定しなかった手法はその段階で試さない。

## run

| Option | Default |
|---|---|
| `eye.fuel` | `64` |
| `eye.heuristics` | `true` |
| `eye.stats` | `false` |
| `eye.stats.json` | `false` |
| `eye.traceLimit` | `16` |

## enumeration

| Option | Default |
|---|---|
| `eye.enum.localWeight` | `1` |
| `eye.enum.exprWeight` | `1` |

## deepening

| Option | Default |
|---|---|
| `eye.deepening.initial` | `1` |
| `eye.deepening.factor` | `2` |
| `eye.deepening.blockSize` | `4` |

## methods

| Option | Default |
|---|---|
| `eye.assumption` | `true` |
| `eye.rfl` | `true` |
| `eye.reflection` | `true` |
| `eye.simp` | `true` |
| `eye.simpAll` | `true` |
| `eye.unfold` | `true` |
| `eye.grind` | `true` |
| `eye.omega` | `true` |
| `eye.acRfl` | `true` |
| `eye.solveByElim` | `true` |
| `eye.induction` | `true` |
| `eye.generalize` | `true` |
| `eye.split` | `true` |
| `eye.constructor` | `true` |
| `eye.funext` | `true` |
| `eye.congr` | `true` |
| `eye.resolution.only` | `false` |
| `eye.discovery` | `true` |
| `eye.library` | `true` |
| `eye.specialize` | `true` |
| `eye.skeleton` | `true` |
| `eye.memo` | `true` |
| `eye.suggestions` | `false` |
| `eye.grind.suggestions` | `false` |

## limits

| Option | Default |
|---|---|
| `eye.reflection.atoms` | `8` |
| `eye.reflection.cost` | `256` |
| `eye.reflection.hypotheses` | `true` |
| `eye.unfold.depth` | `3` |
| `eye.unfold.limit` | `12` |
| `eye.grind.gen` | `4` |
| `eye.grind.finishGen` | `3` |
| `eye.solveByElim.depth` | `4` |
| `eye.resolution.nodes` | `256` |
| `eye.congr.depth` | `1` |
| `eye.generalize.variables` | `3` |
| `eye.generalize.single` | `true` |
| `eye.generalize.pairs` | `true` |
| `eye.generalize.all` | `true` |

## laws

| Option | Default |
|---|---|
| `eye.discovery.limit` | `12` |
| `eye.discovery.depth` | `1` |
| `eye.discovery.leftIdentity` | `true` |
| `eye.discovery.rightIdentity` | `true` |
| `eye.discovery.associativity` | `true` |
| `eye.discovery.hom` | `true` |
| `eye.discovery.antiHom` | `true` |
| `eye.discovery.cheap` | `true` |

## library

| Option | Default |
|---|---|
| `eye.library.rewrite` | `true` |
| `eye.library.apply` | `true` |
| `eye.library.hypotheses` | `true` |
| `eye.library.subterms` | `true` |
| `eye.library.queries` | `12` |
| `eye.library.indexQueries` | `6` |
| `eye.library.matches` | `64` |
| `eye.library.applyLimit` | `32` |
| `eye.library.constantsPerTask` | `6500` |
| `eye.library.matchWeight` | `5` |
| `eye.library.sharedWeight` | `3` |
| `eye.library.targetBonus` | `8` |
| `eye.library.arityOffset` | `8` |
| `eye.library.arityWeight` | `1` |
| `eye.library.rewriteSizes` | `"1,4,16"` |
| `eye.library.simpSteps` | `250` |
| `eye.library.batch` | `8` |
| `eye.library.reserveAfter` | `16` |
| `eye.library.reserve` | `20000` |
| `eye.specialize.limit` | `3` |
| `eye.suggestions.limit` | `16` |
| `eye.suggestions.rewrite` | `true` |
| `eye.suggestions.apply` | `true` |
| `eye.suggestions.specialize` | `true` |

## skeleton

| Option | Default |
|---|---|
| `eye.skeleton.cases` | `true` |
| `eye.skeleton.intro` | `true` |
| `eye.skeleton.funext` | `true` |
| `eye.skeleton.congr` | `true` |
| `eye.skeleton.constructor` | `true` |

## cache

| Option | Default |
|---|---|
| `eye.memo.success` | `true` |
| `eye.memo.specialize` | `true` |

## advice

| Option | Default |
|---|---|
| `eye.advice.facts` | `true` |
| `eye.advice.claims` | `true` |
| `eye.advice.sketches` | `true` |
| `eye.advice.universes` | `true` |

## budget

| Option | Default |
|---|---|
| `eye.budget.initialPercent` | `50` |
| `eye.budget.extraPercent` | `75` |
| `eye.budget.initialLimit` | `100000` |
| `eye.budget.extraLimit` | `150000` |

## order

| Option | Default |
|---|---|
| `eye.order.basic` | `"assumption,rfl,reflection,simp,ext,acRfl,elim,induction,omega,grind,finish,cases,splitInduction,parts"` |
| `eye.order.cheap` | `"assumption,rfl,reflection,simp,induction"` |
| `eye.order.enhanced` | `"specialize,skeleton,grindSuggestions,suggestions,library"` |
| `eye.order.finish` | `"rfl,assumption,omega,grind"` |
| `eye.order.skeleton` | `"intro,cases,constructor,funext,congr"` |

## 設定の読み方

- `set_option eye.fuel 128 in` のように局所指定できる。`eye (fuel := n)` が最優先。無制限版では fuel を使わない。
- `eye.heuristics false` は優先候補の自動生成を止める。局所項と一般式は別々に制御できる。有限版は両方ゼロでも実行可能。
- `eye!` と `eye_enum!` では exprWeight、initial、blockSize は正、factor は2以上が必須。
- `order.basic` は通常の探索、`order.cheap` は補題発見時などの軽量探索（basic と同じ名前を指定可能）、`order.finish` は部分目標用。`""` でその順序リストを空にする。各手法の Bool 設定が優先される。
- `eye.grind` などは Eye からその手法への呼び出しを切る。Lean の他の戦術が内部で利用する推論や、局所項列挙による解決は独立している。
- `eye.resolution.only true` は有限版 `eye` の優先候補を単一化探索と指定したヒントに限り、列挙の重みを両方ゼロにする。`eye!` との併用は不可。`eye_enum` 系には影響しない。
- `eye.resolution.nodes` は単一化探索を呼ぶごとの作業数上限。基本探索は最大12、`eye!` のブロック間は最大16。`eye.fuel` は別に最終検査の窓を制限する。`eye.solveByElim.depth` が制御するのは補助タクティックだけ。
- `eye.order.skeleton` は構造規則の有効化と導入・非再帰の場合分け・構築子の順序を指定する。再帰的な場合分けは帰納法の後。`eye.generalize` は帰納法の候補選択を制御する。
- `eye.library.rewriteSizes` は試す上位補題数の列。batch と constantsPerTask は正。
- ランキングは一致点 × matchWeight ＋ 共有記号数 × sharedWeight ＋ 先頭クエリの targetBonus ＋ arityOffset から引数数 × arityWeight を引く。下限はゼロ。
- 予算の Percent は残量の百分率（0〜100）。Limit は Lean 全体の上限が無制限のときに使う局所上限。Limit と reserve は Lean の maxHeartbeats と同じ単位。
- `eye.stats.json true` は `eye-json` に続けて設定、規則、候補、キャッシュ、窓、結果のイベントを出す。窓の検査回数を再現するため再走査が入る。性能比較では無効にし、`eye.stats true` で軽量な集計を取る。
- `resolution` イベントはスライスごとの増分。`nodes` は選択・再試行、`unifications` は単一化を伴う候補の試行（Lean 内部の `isDefEq` の総呼び出し数ではない）。`backtracks` は成功した推論の選択点への復帰、`deferred` は依存による後送りと順序変更後の復帰の延べ数、`hits` は証明の再利用、`timeouts` は局所上限で打ち切った試行。
- [前提候補の使い方と測定例](experiments.md)
