# 直和型と決定性 `{A}+{B}`

二つの型のどちらかである場合の型――直和型――は構成子`inr`,`inl`で構成でき`nat+bool`などと表記される:

```coq
Check inl 1: nat+bool.
Check inr false: nat+bool.
```

一方二つの命題`A B:Prop`のどちらか一方の根拠が存在する場合の型`sumbool A B`も構成できる。`sumbool`も直和型同様`left`,`right`という二つの構成子のみを持つので、`destruct`した際には二つのbranchに分かれる:

```coq
Theorem e1r: 1=1. Proof. trivial. Qed.
Check left e1r: {1=1}+{False}.
Check left e1r: sumbool (1=1) False.
Check right e1r:{False}+{1=1}.
```

特に興味深いのは型`{A}+{~A}`の証明項がある場合だ。これは`A`またはその否定の根拠があることを示しているので、そのとき`A`はdecidableと呼ぶ。たとえば以下の型を持つ証明項は存在する。e.g.`{1=1}+{1<>1}`, `{7<9}+{~7<9}`。習慣的に`*_dec`という名称を証明項に与える:

```coq
Import Nat.
Check eq_dec 1 1:{1=1}+{1<>1}.
Check lt_dec 7 9: {7<9}+{~ 7<9}.
Check le_lt_dec 7 9: {7<=9}+{9<7}.
```

証明の途中で場合分けをしたい場合、直和型の項をdestructする。例えばnが7以下の場合と7より大きい場合で場合分けしたい場合、`destruct (le_lt_dec 7 n)` とすることでブランチが二つに分かれて、それぞれのブランチのコンテキストに意図した場合分けの仮定が含まれる。

decidablityの証明は一般に煩雑だ。`Nat.eq_dec` を Print してみたり、自前の帰納的に定義された型について証明してみるとわかる。`decide equality` というtacticは便利なのでどんどん使う。

```coq
Definition my_eqdec (n m:nat): {n=m}+{n<>m}.
Proof. decide equality. Defined.

Definition my_eqdec': forall (n m:nat), {n=m}+{n<>m}.
Proof. induction n.
 - destruct m. left. reflexivity. right. discriminate.
 - intros [|m'].
 + right. discriminate.
 + destruct (IHn m').
 * left. subst. trivial.
 * right. injection. auto.
Defined. 
```

なお、直和型とorは住む世界が違う:

```coq
Check 1=1 \/ 1<>1     : Prop.
Check or (1=1) (1<>1): Prop.
Check sumbool (1=1) (1<>1): Type.
Check {1=1}+{1<>1}          : Type.
Lemma p1r: 1=1. Proof. trivial. Qed.
Check or_introl p1r  : 1=1 \/ 1<>1.
Check or_intror p1r  : 1<>1 \/ 1=1.
Check left p1r         : {1=1}+{1<>1}.
Check right p1r       : {1<>1}+{1=1}.
```