バージョン: Version 6.0 (2021-05-26 09:57, Coq 8.12 or later)

---

- Basics.v: 特になし
- Induction.v: 特になし
- Lists.v: 特になし
- Poly.v
  - 型を明示するかわりに穴`_`でCoqに型推論させるのを Type Argument Synthesis と呼ぶ。
  - チャーチ数の符号化に多相型が関わってくるのが面白かった。`exp n m`は型`A->A`なる`n`回やる関数を`m`回やる
- Tactics.v
  - Inductiveな定義はinjectiveness, disunionessを含意するので`injection`や`discriminate`が有用な手立てとなる
  - `f_equal`タクティックは忘れがちなので覚えておく
- Logic.v
  - 排中律の二重否定~~EMが証明できる事実は、Coqが整合的なら~EMが証明できないことを含意するので、Coq+EMが整合的であることを意味する
- IndProp.v
  - いつも何気なしに`inversion`使ってたけど正確には帰納的に定義された命題（の証拠）を`destruct`で場合分け分析をするんだったよな、と思い出した。
  - `omega`は古い。今は `Require Import Lia` でインポートして `lia`
- Maps.v: 特になし
- Imp.v
  - InductiveなPropertyの構成子の宣言には面倒でも`:`の左側に色々持ってきた方がCoqが自動生成する名前をある程度制御できるので好ましい
  - `Coercion` や custom grammar など結構便利だけどややこしいのが多いので機会があるごとに見直したい
  - ひととおり見たけど、whileまわりの評価関係がややこしい「初期状態stにおいてループ条件を満たし、ループを１回回した後の状態st'で再度回してst''で停止するなら、stはst''で停止する」。それ以外は楽勝。
- Auto.v
  - Hintデータベースに登録する `Hint Resolve`, `Hint Constructors`, `Hint Unfold` あたりは使いそうなので覚えておく。
  - `congruence` タクティック便利じゃん。`discriminate`できそうなときにも使えるのがうれしい

---
Options

- Rel.v: 特になし
- ProofObject.v
   - Falseの証明項を直接書き下すときには `match x with end` というように何ともマッチさせないという形で作れる（Falseの帰納的定義からも明らか）
   - Coqの帰納的定義によるequality はLeniviz equality と同値であると証明できる
- IndPrinciples.v
   - Inductiveに定義するときには可能な限りインデックスに引数を持ってくる方が使いやすい帰納原理が生成される
