# 二項関係と同値関係

対称的かつ反射的かつ推移的な二項関係を同値関係という。同値関係である二項関係が満たされているとき、`reflexivity`などのタクティックが使える。具体例をあげよう。`{¬,⋀}`を使った命題論理の論理式を考える。「任意のモデル――各命題変数に0か1を割り当てる方法――の下で真理値が同じである」という二項関係`sequiv`が同値関係であると示し、`rewrite`などのタクティックが使えることをしめす:

```coq
Require Import Bool Relations.
Import Bool.BoolNotations.

Inductive wff := Var (n:nat) | Not (f:wff) | And (f1 f2:wff).
Definition model := nat->bool.
Fixpoint svalue (m:model) (f:wff) :=
  match f with
  | Var n => m n
  | Not f' => negb (svalue m f')
  | And f1 f2 => (svalue m f1) && (svalue m f2)
  end.
Definition sequiv:relation wff :=
  fun f1 f2 => forall m:model, svalue m f1 = svalue m f2.

Lemma notnot_sequiv: forall f, sequiv f (Not (Not f)).
Proof. intros f m. simpl; rewrite negb_involutive; auto. Qed.

Require Import Setoid.
Instance sequiv_equiv: Equivalence sequiv.
Proof. split.
 - intros f m. reflexivity.
 - intros f1 f2 H m. symmetry. apply H.
 - intros f1 f2 f3 H1 H2 m. rewrite H1. rewrite H2. reflexivity.
Qed.

Example refl_ex: forall f, sequiv f f.
Proof. intros. reflexivity. Qed.
```

上でのポイントは、(`Theorem`でなく) `Instance`を使うと同値関係である事実が登録され `Setoid` モジュールをインポートしたときに `reflexivity` などのタクティックが賢くなる。 

続いて、命題論理式上の演算 `Or` を定義してそれが `sequiv` と両立することを示す。こうすることで `Or` が含まれる場合にも `rewrite` タクティックが賢くなる。これも `Instance` キーワードで登録が必要。

```coq
Require Import Morphisms.
Definition Or (f1 f2:wff) := Not (And (Not f1) (Not f2)).
Instance or_is_proper: Proper (sequiv==>sequiv==>sequiv) Or.
Proof. intros f1 f2 H1 f3 f4 H2 m. simpl. rewrite H1. rewrite H2. reflexivity. Qed.

Example or_proper_ex: forall f1 f2 f3 f4,
  sequiv f1 f2 -> sequiv f3 f4 -> sequiv (Or f1 f3) (Or f2 f4).
Proof. intros f1 f2 f3 f4 H1 H2. rewrite H1. rewrite H2. reflexivity. Qed.
```