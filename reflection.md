# リフレクション

 `x=?1 =true` から `x=1` を導いて利用することが多い。後者は rewrite できたり subst できたりと取り回しがしやすいためだ。一般にある言明`P:Prop`に対して、`P`が成立する時にtrue、`~P`が成立する時にfalseであるような型`reflect` を構成できる:

```coq
Require Import Bool.
Import BoolNotations.
Print reflect. (* 
Inductive reflect (P : Prop) : bool -> Set :=
    ReflectT : P -> reflect P true
  | ReflectF : ~ P -> reflect P false *)
Check eqb_spec: forall b1 b2:bool, reflect (b1=b2) (b1=?b2).
```

つまり型`reflect P true`を持つ項の存在は`P`の証明項の存在を含意するし、型`reflect P false`を持つ項の存在は`~P`の証明項の存在を含意する。なのでそれらを `destruct` することでそれぞれ`P`と`~P`の証明項が得られる。

例として`even`をreflectする`evenb:nat->bool`を実装し、実際にreflectすることを示す:

```coq
Require Import Even.

Fixpoint evenb (n:nat): bool :=
  match n with O => true | S n' => negb (evenb n') end.

Definition evenb_spec: forall n, reflect (even n) (evenb n).
Proof. induction n.
 - repeat constructor.
 - simpl. destruct IHn as [e|e];simpl; constructor.
  + intro. apply odd_S in e. eapply not_even_and_odd; eassumption.
  + constructor. destruct (even_odd_dec n);intuition.
Defined.

Example evenb_evenb_plus: forall n m,
   evenb m = true -> evenb n = true -> evenb (m+n) = true.
Proof. intros.
  destruct (evenb_spec m);[|discriminate].
  destruct (evenb_spec n);[|discriminate].
  destruct (evenb_spec (m+n));[reflexivity|].
  destruct n0. apply even_even_plus;trivial. 
Qed.
```

なお、`P`と`~P`という組み合わせでなくても、つまり `P`, `Q` という組み合わせでもよい。その場合は`reflect`ではなく`BoolSpec`という型になる