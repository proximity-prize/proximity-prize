import ProximityPrize.SubmissionLower.Fast055

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Band78A1.Chart90
open Finset Polynomial Module
open scoped Classical

namespace TarDX
open scoped Polynomial nonZeroDivisors
abbrev Dual (B : Type*) := TrivSqZeroExt B B
def dualPair {B : Type*} (a b : B) : Dual B := (a, b)
abbrev fstHom (B : Type*) [CommRing B] : Dual B →+* B :=
  (TrivSqZeroExt.fstHom B B B).toRingHom
def liftDual {A L B : Type*} [CommRing A] [IsDomain A] [Field L] [Field B]
    [Algebra A L] [IsFractionRing A L] (g : A →+* Dual B)
    (hg : Function.Injective ((fstHom B).comp g)) : L →+* Dual B :=
  IsLocalization.lift (M := A⁰) (g := g) fun d =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr (by
      change ((fstHom B).comp g) (d : A) ≠ 0
      intro h
      exact (mem_nonZeroDivisors_iff_ne_zero.mp d.2) (hg (h.trans (map_zero _).symm))))
theorem liftDual_apply {A L B : Type*} [CommRing A] [IsDomain A] [Field L] [Field B]
    [Algebra A L] [IsFractionRing A L] (g : A →+* Dual B)
    (hg : Function.Injective ((fstHom B).comp g)) (a : A) :
    liftDual (L := L) g hg (algebraMap A L a) = g a :=
  IsLocalization.lift_eq _ _
def polyJet {A:Type*} [Field A] {B : Type*} [CommRing B] (g : (Polynomial A) →+* B) : (Polynomial A) →+* Dual B where
  toFun p := (g p, g p.derivative)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' p q := by
    apply TrivSqZeroExt.ext
    · exact map_add g p q
    · change g (p + q).derivative = g p.derivative + g q.derivative
      rw [map_add, map_add]
  map_mul' p q := by
    apply TrivSqZeroExt.ext
    · exact map_mul g p q
    · change g (p * q).derivative = g p * g q.derivative + g p.derivative * g q
      rw [Polynomial.derivative_mul, map_add, map_mul, map_mul, add_comm]

open AdjoinRoot
variable {A : Type*} [Field A] (f:A[X]) [Fact (Irreducible f)]
abbrev replay (g:A→+*Dual (AdjoinRoot f)) (z:AdjoinRoot f) :=
  Polynomial.eval₂RingHom g (dualPair (root f) z)
theorem replay_val (g:A→+*Dual (AdjoinRoot f))
    (hg:(fstHom _).comp g=of f) (z:AdjoinRoot f) (P:A[X]) :
    (replay f g z P).fst=AdjoinRoot.mk f P ∧
    (replay f g z P).snd=(replay f g 0 P).snd+z*AdjoinRoot.mk f P.derivative := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [map_add, TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_add,hp.1,hp.2,hq.1,hq.2]
    exact ⟨trivial,by ring⟩
  | monomial n a =>
    induction n with
    | zero =>
      rw [monomial_zero_left]
      simp only [replay,coe_eval₂RingHom,eval₂_C,derivative_C,map_zero,mul_zero,add_zero,and_true]
      exact (RingHom.congr_fun hg a).trans (AdjoinRoot.mk_C _).symm
    | succ i ih =>
      rw [show Polynomial.monomial (i+1) a=Polynomial.monomial i a*Polynomial.X by rw [monomial_mul_X]]
      have xa (r:AdjoinRoot f) : replay f g r Polynomial.X=dualPair (root f) r:=eval₂_X _ _
      rw [derivative_mul,derivative_X,mul_one,map_mul,map_mul,map_mul,
        xa, xa, map_add,map_mul,AdjoinRoot.mk_X]
      let P := Polynomial.monomial i a
      change (replay f g z P).fst * root f = _ ∧
        (replay f g z P).fst*z+(replay f g z P).snd*root f =
        (replay f g 0 P).fst*0+(replay f g 0 P).snd*root f + _
      have h0:(replay f g z P).fst=_ :=ih.1
      have h1:(replay f g z P).snd=_ :=ih.2
      rw [h0,h1,mul_zero]
      exact ⟨rfl,by ring⟩

theorem carry (g:A→+*Dual (AdjoinRoot f))
    (hg:(fstHom _).comp g=of f)
    (fn:AdjoinRoot.mk f f.derivative≠0) :
    ∃ B:AdjoinRoot f→+*Dual (AdjoinRoot f), (∀x,(B x).fst=x) ∧ ∀x,B (of f x)=g x:=by
  let z:=-(replay f g 0 f).snd/AdjoinRoot.mk f f.derivative
  have hn : replay f g z f=0:=by
    apply TrivSqZeroExt.ext
    · exact (replay_val f g hg z f).1.trans mk_self
    · change _= (0:AdjoinRoot f)
      rw [(replay_val f g hg z f).2]
      simp only [z,div_mul_cancel₀ _ fn,add_neg_cancel]
  have hx : eval₂ g (dualPair (root f) z) f=0:=hn
  refine ⟨lift g _ hx,fun x=>?_,fun _=>lift_of hx⟩
  obtain ⟨P,rfl⟩:=AdjoinRoot.mk_surjective x
  rw [lift_mk]
  exact (replay_val f g hg z P).1
end TarDX


end Band78A1.Chart90
end

