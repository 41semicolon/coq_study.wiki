# 論理的性質が付与された型`{x|P x}`

「偶数な`nat`」「ソートされたリスト」「長さ`4`のリスト」「深さ`5`の木構造」など特定の型を持つオブジェクトのうち特定の性質を満たすような部分集合を指定する型をつくれる e.g. `{n|even n}`。これは `@sig nat even` のNotation。以下 `{n|even n}` を例にする。

このような型を持つオブジェクトを構成するためには、オブジェクトとその性質成立の根拠とが必要。例えば `2:nat`と`e2:even 2` とを`sig`の構成子`exist`に渡すことで型`{n|even n}`のオブジェクトを構成できる。逆に、この型を持つオブジェクトがコンテキストに存在する場合、ウィットネスと根拠の二つを `destruct` で取り出せる。直接的に取り出す場合 `proj1_sig` 等の関数を使う:

```coq
Require Import Even.
Definition enat:= {n|even n}.
Lemma e2: even 2. repeat constructor. Qed.
Definition a:enat := exist even 2 e2.
Example ex1: proj1_sig a = 2. Proof. reflexivity. Qed.
Example ex2: proj2_sig a = e2. Proof. reflexivity. Qed.
```

この型の演算、すなわち演算によって性質が保存されるように演算を定義することが便利な場合がある。例えば「ソート済みリストに新規要素aを付け加えた新しいソート済みリストを作る」という関数を`{l|sorted l}->A->{l|sorted l}`という型で実装できれば、それはすなわち正しいことがわかる、つまり関数出力がソート済みであることが保証される。以下の例では偶数同士の加算を定義すると同時に、加算によって偶数性が保たれていることも示される:

```coq
Definition eplus: enat->enat->enat.
 intros [n H1] [m H2]. exists (n+m).
 apply even_even_plus; trivial.
Defined.
Example ex3: proj1_sig (eplus a a) = 4. Proof. reflexivity. Qed.
```

このように構成された関数のうち実用上は論理的アノテーションは不要なので `Extraction`コマンド等で論理的な部分を除いて出力することでCoqを実用的なものとできる。

最後に。`ex`, `exist`, `exists` など似たようなあれこれがあるので違いをしっかり理解しよう:

```coq
Check ex even : Prop.
Check @ex nat even : Prop.
Check exists n, even n :Prop. (* 上記3つは全くの同一 *)
Check e2: even 2.
Check exist even 2 e2: {n| even n}.
Check @exist nat even 2 e2: {n| even n}.
Check {n| even n}: Type.
```
