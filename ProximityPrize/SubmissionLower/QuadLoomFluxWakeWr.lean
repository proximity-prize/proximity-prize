import ProximityPrize.SubmissionLower.QuadAngleCertDegree
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Tactic.FieldSimp
import ProximityPrize.SubmissionLower.QuadPivotLead
import ProximityPrize.SubmissionLower.QuadTensorPlait
import ProximityPrize.SubmissionLower.QuadFreezeBudget
import ProximityPrize.SubmissionLower.QuadTensorRock
import ProximityPrize.SubmissionLower.QuadLensFirm
import ProximityPrize.SubmissionLower.QuadFreezeExact
import Mathlib.Algebra.BigOperators.Field
import ProximityPrize.SubmissionLower.QuadTensorPair
import ProximityPrize.SubmissionLower.TwinJetJoin17
import ProximityPrize.SubmissionLower.QuadRecastSource
import Mathlib.RingTheory.Polynomial.GaussLemma
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
section
open Polynomial Vertical FormalFlow
open MvPolynomial (degreeOf eval₂Hom pderiv)
variable {k K : Type} [Field k] [Field K]
variable {P Q : Form k} {H : MvPolynomial (Fin 4) k[X]}
local notation "y₀" => MvPolynomial.X (σ:=Fin 4) (R:=k)
local notation "c₀" => MvPolynomial.C (σ:=Fin 4) (R:=k)
open LocalRow
variable {m : Form k →+* K} {A B : Form k} {U V : (Polynomial K)}
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
def switchIndex := Equiv.swap (2:Fin 4) 3

def flip23 : Form k →+* Form k :=
  (MvPolynomial.renameEquiv k switchIndex).toRingEquiv.toRingHom

theorem flip_var (i : Fin 4) : flip23 (y₀ i) = y₀ (switchIndex i) :=
  MvPolynomial.rename_X switchIndex i

theorem flip_const (a : k) : flip23 (c₀ a) = c₀ a :=
  MvPolynomial.rename_C switchIndex a

theorem twice_flip (A : Form k) : flip23 (flip23 A) = A := by
  suffices (flip23 (k:=k)).comp flip23=RingHom.id _ from DFunLike.congr_fun this A
  apply MvPolynomial.ringHom_ext
  · intro a; simp only [RingHom.comp_apply,flip_const,RingHom.id_apply]
  intro i
  rw [RingHom.comp_apply,flip_var,flip_var]
  fin_cases i <;> rfl

theorem flip_inj : Function.Injective (flip23 (k:=k)) :=
  Function.LeftInverse.injective (g:=flip23) twice_flip

theorem flip_cell (a b : k) (H : Form k) :
    flip23 (cell a b (flip23 H)) = cell b a H := by
  suffices (flip23 (k:=k)).comp ((pin 3 b).comp ((pin 2 a).comp flip23)) =
      (pin 3 a).comp (pin 2 b) from DFunLike.congr_fun this H
  apply MvPolynomial.ringHom_ext
  · intro r;simp [pin,flip_const]
  intro i
  simp only [RingHom.comp_apply,flip_var]
  fin_cases i <;> simp [pin,switchIndex,Equiv.swap_apply_def,flip_const,flip_var]

theorem flip_all (j : Fin 4) (A : Form k) :
    flip23 (pderiv j A) = pderiv (switchIndex j) (flip23 A) :=
  (MvPolynomial.pderiv_rename switchIndex.injective j A).symm

theorem flip_pder {j:Fin 4} (h:j=0 ∨ j=1) (A:Form k) :
    flip23 (pderiv j A) = pderiv j (flip23 A) := by
  rw [flip_all]
  rcases h with rfl|rfl <;> rfl

theorem flip_row (m : Form k →+* K) (i : Fin 4) (A : Form k) :
    row (m.comp flip23) (switchIndex i) (flip23 A)=row m i A := by
  suffices (row (m.comp flip23) (switchIndex i)).comp flip23=row m i from
    DFunLike.congr_fun this A
  apply MvPolynomial.ringHom_ext
  · intro r;simp [row,flip_const]
  intro j
  rw [RingHom.comp_apply,flip_var]
  simp only [row,MvPolynomial.eval₂Hom_X',RingHom.comp_apply,twice_flip]
  by_cases he : j=i
  · rw [he,if_pos rfl,if_pos rfl]
  rw [if_neg (switchIndex.injective.ne he),if_neg he]
  rw [← flip_var,twice_flip]


theorem RowStable.flip {i : Fin 4} (h : RowStable m i A B) :
    RowStable (m.comp flip23) (switchIndex i) (flip23 A) (flip23 B) := by
  intro j hj
  obtain ⟨l,rfl⟩ := switchIndex.surjective j
  rw [←flip_all,←flip_all,flip_row,flip_row,flip_row,flip_row]
  exact h l (fun e => hj (congrArg switchIndex e))

theorem flip_degree (A : Form k) (i : Fin 4) :
    degreeOf (switchIndex i) (flip23 A) = degreeOf i A := by
  change degreeOf (switchIndex i) (MvPolynomial.rename switchIndex A)=_
  exact MvPolynomial.degreeOf_rename_of_injective switchIndex.injective i


end
section
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
variable {k : Type} [Field k] {A B D : Form k} {α : Type} {Γ : Finset k}
    {g : k → k[X]} {S T : k → k} {I : Finset α} {site value : α → k}
    {P₀ : k[X][X]} {U : (Frozen k)[X]}
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
theorem flip_applyTo (p : k[X]) (s t : k) (A:Form k) :
    applyTo p t s (flip23 A)=applyTo p s t A := by
  suffices (applyTo p t s).comp flip23=applyTo p s t from DFunLike.congr_fun this A
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [flip_const,applyTo]
  rw [RingHom.comp_apply,flip_var]
  fin_cases i <;> simp [applyTo,switchIndex,Equiv.swap_apply_def]

theorem Firm.flip_tensor (h : Firm Γ g S T I site value A B) :
    Firm Γ g T S I site value (flip23 A) (flip23 B) := by
  refine ⟨h.large,h.size,h.hits,h.sites,h.inj,h.degrees,?_,?_,?_,?_,?_,?_⟩
  · exact (map_ne_zero_iff _ flip_inj).mpr h.live
  · intro V h₁ h₂
    have h₃ := map_dvd flip23 h₁
    have h₄ := map_dvd flip23 h₂
    rw [twice_flip] at h₃ h₄
    have h₅ := (h.reduced h₃ h₄).map flip23
    rwa [twice_flip] at h₅
  · exact ⟨(flip_degree A 1).le.trans h.num.1,(flip_degree A 3).le.trans h.num.2.2,
      (flip_degree A 2).le.trans h.num.2.1⟩
  · exact ⟨(flip_degree B 1).le.trans h.den.1,(flip_degree B 3).le.trans h.den.2.2,
      (flip_degree B 2).le.trans h.den.2.1⟩
  · intro z hz
    rw [flip_applyTo,flip_applyTo]
    exact h.equation z hz
  intro z hz
  rw [flip_applyTo]
  exact h.reg z hz

def Mirrors (σ:Frozen k→+*Frozen k) : Prop :=
  (∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) ∧ (∀x,σ (σ x)=x) ∧
    ∀ P:Form k,(polar k P).map (mapRingHom σ)=polar k (flip23 P)

theorem flip23_lift (k : Type) [Field k] : ∃ σ : Frozen k →+* Frozen k, Mirrors σ := by
  let move : Salt k →+* Salt k := MvPolynomial.eval₂Hom mc ![mx 1,mx 0]
  have h : move.comp move = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [move]
    · fin_cases i <;>simp [move]
  have hi : Function.Injective move := Function.LeftInverse.injective
    (show Function.LeftInverse move move from fun f => DFunLike.congr_fun h f)
  let φ := algebraMap (Salt k) (Frozen k)
  have hi' : Function.Injective (φ.comp move) :=
    (IsFractionRing.injective (Salt k) (Frozen k)).comp hi
  let σ : Frozen k →+* Frozen k := IsFractionRing.lift hi'
  have hm (f : Salt k) : σ (φ f)=φ (move f) := IsFractionRing.lift_algebraMap hi' f
  have hx (x : k) : σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x := by
    change σ (φ (mc x)) = φ (mc x)
    rw [hm];simp [move]
  have h₀ : σ (φ (mx 0)) = φ (mx 1) := by rw [hm];simp [move]
  have h₁ : σ (φ (mx 1)) = φ (mx 0) := by rw [hm];simp [move]
  refine ⟨σ,hx,?_,?_⟩
  · have hv : σ.comp σ = RingHom.id _ := by
      apply IsFractionRing.ringHom_ext (A:=Salt k)
      intro f
      change σ (σ (φ f))=φ f
      rw [hm,hm,←RingHom.comp_apply move move,h,RingHom.id_apply]
    exact fun f=>DFunLike.congr_fun hv f
  have he : (mapRingHom (mapRingHom σ)).comp (polar k) = (polar k).comp flip23 := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [polar,flip_const,hx]
    unfold φ at h₀ h₁
    fin_cases i <;> simp [polar,flip_var,switchIndex,Equiv.swap_apply_def,h₀,h₁]
  exact fun F => DFunLike.congr_fun he F

theorem Mirrors.static {σ:Frozen k→+*Frozen k} (hσ:Mirrors σ)
    (hB:polar k B=C U*Tensor.fixedPlane k P₀) :
    polar k (flip23 B)=C (U.map σ)*Tensor.fixedPlane k P₀ := by
  rw [←hσ.2.2,hB,Polynomial.map_mul,map_C,Tensor.fixed_plane_map hσ.1]
  rfl

theorem Mirrors.involutive {σ:Frozen k→+*Frozen k} (hσ:Mirrors σ) (P:(Frozen k)[X][X]) :
    (P.map (mapRingHom σ)).map (mapRingHom σ)=P := by
  ext i j
  rw [coeff_map,coeff_map]
  change (((P.coeff i).map σ).map σ).coeff j=_
  rw [coeff_map,coeff_map,hσ.2.1]


def nudgeT (k:Type) [Field k] : Form k→+*Form k := flip23.comp ((Origin.nudge k).comp flip23)

def angularT (k:Type) [Field k] (A B:Form k) (e:ℕ) :=
  C ((polar k B).coeff e)*polar k (nudgeT k A)-
    C ((polar k (nudgeT k B)).coeff e)*polar k A

theorem Mirrors.back {σ:Frozen k→+*Frozen k} (hσ:Mirrors σ) (A B : Form k) (e:ℕ) :
    (Tensor.angular k (flip23 A) (flip23 B) e).map (mapRingHom σ)=angularT k A B e := by
  rw [Tensor.angular,angularT,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
    map_C,map_C,←coeff_map (mapRingHom σ),←coeff_map (mapRingHom σ),hσ.2.2,hσ.2.2,hσ.2.2,hσ.2.2,twice_flip,twice_flip]
  rfl

theorem nudgeT_lift (k:Type) [Field k] :
    ∃ σ:Frozen k→+*Frozen k,(∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) ∧
      ∀ P:Form k,(polar k P).map (mapRingHom σ)=polar k (nudgeT k P) := by
  obtain ⟨σ,hσ⟩ := flip23_lift k
  obtain ⟨τ,hτ,hh⟩ := Origin.nudge_lift k
  refine ⟨σ.comp (τ.comp σ),fun x=>?_,fun P=>?_⟩
  · simp only [RingHom.comp_apply,hσ.1,hτ]
  change _=polar k (flip23 (Origin.nudge k (flip23 P)))
  rw [←hσ.2.2,←hh,←hσ.2.2]
  ext i j
  simp only [coeff_map]
  change (((polar k P).coeff i).map (σ.comp (τ.comp σ))).coeff j=
    (((((polar k P).coeff i).map σ).map τ).map σ).coeff j
  simp only [coeff_map,RingHom.comp_apply]

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
open Polynomial Finset
open scoped Classical
variable {k K : Type} [Field k] [Field K] [Infinite k]
section
variable {F G J L V Q : (Polynomial K)} {a b : K}
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000
def chord (P R : (Polynomial K)) (u:K) := P+C u*(R-P)

private theorem split_chord (h : a≠b) (ha : V∣chord F J a) (hb : V∣chord F J b) :
    V∣F ∧ V∣J := by
  have hd : V∣J-F := by
    apply (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h))).dvd_mul_left.mp
    rw [show C (a-b)*(J-F)=chord F J a-chord F J b by rw [map_sub]; unfold chord; ring]
    exact dvd_sub ha hb
  have h₁ : V∣F := by
    simpa [chord] using dvd_sub ha (dvd_mul_of_dvd_right hd (C a))
  exact ⟨h₁,by simpa using dvd_add hd h₁⟩

theorem chord_coprime (ι:k→+*K) (hf:F≠0)
    (h : ∀u:k, ∃σ:K→+*K,F.map σ=chord F J (ι u) ∧ G.map σ=chord G L (ι u))
    (hn : F*L-J*G≠0)
    (hc : ∀V:(Polynomial K), V∣F → V∣G → V∣J → V∣L → IsUnit V) :
    IsCoprime F G := by
  choose σ hF hG using h
  apply IsRelPrime.isCoprime
  intro U hu hv
  have hu' : U≠0 := ne_zero_of_dvd_ne_zero hf hu
  have hd (u:k) : U.map (σ u)∣F*L-J*G := by
    have h₁ := Polynomial.map_dvd (σ u) hu
    have h₂ := Polynomial.map_dvd (σ u) hv
    rw [hF] at h₁
    rw [hG] at h₂
    rw [show F*L-J*G = chord F J (ι u)*(L-G) - (J-F)*chord G L (ι u) by unfold chord;ring]
    exact dvd_sub (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)
  obtain ⟨V,M,hM,hm⟩ := repeated_dvd hn _ hd
  obtain ⟨x,hx,y,hy,hxy⟩ := hM.nontrivial
  have h₁ (x:k) (hx:x∈M) : V∣chord F J (ι x) := by
    rw [←hF]; exact (hm x hx).1.trans (Polynomial.map_dvd _ hu)
  have h₂ (x:k) (hx:x∈M) : V∣chord G L (ι x) := by
    rw [←hG]; exact (hm x hx).1.trans (Polynomial.map_dvd _ hv)
  obtain ⟨hf,hj⟩ := split_chord (ι.injective.ne hxy) (h₁ x hx) (h₁ y hy)
  obtain ⟨hg,hl⟩ := split_chord (ι.injective.ne hxy) (h₂ x hx) (h₂ y hy)
  have hv' := hc V hf hg hj hl
  have hh : U.natDegree=0 := by
    rw [←natDegree_map (σ x),←(hm x hx).2]
    obtain ⟨r,_,hr⟩ := Polynomial.isUnit_iff.mp hv'
    rw [←hr,natDegree_C]
  rw [Polynomial.isUnit_iff_degree_eq_zero,degree_eq_natDegree hu',hh,Nat.cast_zero]

end
section
variable {F J D E V Q : (Polynomial K)} {a b j : K}
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000
def signal (F D : (Polynomial K)) (j:K) := C j*D-«X»*derivative F

theorem signal_delta (hD : C a*E=C b*D) (hF : C a*J-C b*F=«X»*Q) :
    C a*signal J E j-C b*signal F D j = -«X»*derivative («X»*Q) := by
  rw [←hF,map_sub,derivative_C_mul,derivative_C_mul]
  unfold signal
  linear_combination C j*hD

theorem signal_ne (hD : C a*E=C b*D) (hF : C a*J-C b*F=«X»*Q)
    (h₀ : F.eval 0≠0) (h₁ : D.eval 0=F.eval 0) (h₂ : Q.eval 0≠0) (hj : j+1≠0) :
    F*signal J E j-J*signal F D j≠0 := by
  have ht : C a*(F*signal J E j-J*signal F D j) =
      -«X»*(F*derivative («X»*Q)+Q*signal F D j) := by
    linear_combination F*(signal_delta (j:=j) hD hF) - signal F D j*hF
  intro he
  rw [he,mul_zero,eq_comm,mul_eq_zero] at ht
  have hz := congrArg (eval 0) (ht.resolve_left (neg_ne_zero.mpr X_ne_zero))
  simp [signal,derivative_mul,h₁] at hz
  apply mul_ne_zero (mul_ne_zero hj h₀) h₂
  convert hz using 1
  ring

theorem signal_coprime (ι:k→+*K)
    (h : ∀u:k, ∃σ:K→+*K,F.map σ=chord F J (ι u) ∧ D.map σ=chord D E (ι u) ∧ σ j=j)
    (hD : C a*E=C b*D) (hF : C a*J-C b*F=«X»*Q)
    (h₀ : F.eval 0≠0) (h₁ : D.eval 0=F.eval 0) (h₂ : Q.eval 0≠0) (hj : j+1≠0)
    (hq : IsCoprime Q (derivative Q)) :
    IsCoprime F (signal F D j) := by
  refine chord_coprime (J:=J) (L:=signal J E j) ι (fun hz=>h₀ (by rw [hz,eval_zero])) ?_
    (signal_ne hD hF h₀ h₁ h₂ hj) ?_
  · intro u
    obtain ⟨σ,hσ,hδ,hj⟩ := h u
    refine ⟨σ,hσ,?_⟩
    rw [signal,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,map_C,map_X,
      ←derivative_map,hj,hσ,hδ]
    simp only [chord,signal,map_add,map_sub,derivative_C_mul]
    ring
  intro V hf hg hj' hl
  have hc : IsCoprime V «X» := by
    apply IsRelPrime.isCoprime
    apply IsRelPrime.symm
    apply prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
    intro hx
    exact h₀ (by rw [←coeff_zero_eq_eval_zero]; exact X_dvd_iff.mp (hx.trans hf))
  have hv : V∣Q := by
    apply hc.dvd_of_dvd_mul_left
    rw [←hF]
    exact dvd_sub (dvd_mul_of_dvd_right hj' _) (dvd_mul_of_dvd_right hf _)
  have hw : V∣derivative («X»*Q) := by
    have hs := dvd_sub (dvd_mul_of_dvd_right hl (C a)) (dvd_mul_of_dvd_right hg (C b))
    rw [signal_delta hD hF,neg_mul,dvd_neg] at hs
    exact hc.dvd_of_dvd_mul_left hs
  rw [derivative_mul,derivative_X,one_mul] at hw
  exact hq.isRelPrime hv (hc.dvd_of_dvd_mul_left ((dvd_add_right hv).mp hw))

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Needle
section
open EulerFive (Size weight weight_add tip tip_weight)
open MvPolynomial Finset
open Aster71.Plane.QuadTaylor.Euler
open Aster71.Plane.QuadTaylor.Euler.Simple
open scoped Classical
variable {k ι : Type} [Field k]
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
section
structure Sheet (ι k : Type) [Field k] where
  labels : Finset ι
  x : ι → Fin 4 → k
  j : ℕ
  vary : Bool
  L : ℕ → Four k
  dims : ∀i, Size j 1 3 0 (L i)
  init : ∀z∈labels, x z 2 ≠ 0
  live : ∀z∈labels, ∀i : ℕ, 1 ≤ i → i≤132162 → eval (x z) (L i) ≠ 0

namespace Sheet
variable (t:Sheet ι k)
def den (q:ℕ) (a:ℕ→ℕ) : Four k :=
  «X» 2 ^ (2*q) * ∏ i ∈ Icc 1 132162, t.L i ^ a i

theorem den_mul (q r : ℕ) (a b:ℕ→ℕ) :
    t.den (q+r) (a+b) = t.den q a * t.den r b := by
  simp only [den,Pi.add_apply,mul_add,pow_add,Finset.prod_mul_distrib]
  ring

theorem den_size (q:ℕ) (a:ℕ→ℕ) :
    Size t.j (weight a) (2*q+3*weight a) 0 (t.den q a) := by
  have aux (s:Finset ℕ) : Size t.j (∑ i∈s,a i) (3*(∑ i∈s,a i)) 0 (∏ i∈s, t.L i ^ a i) := by
    induction s using Finset.induction_on with
    | empty => simp [Size]
    | @insert i s hi ih =>
      rw [prod_insert hi,sum_insert hi,mul_add]
      have e := (t.dims i).pow (a i)
      rw [one_mul] at e
      exact e.mul ih
  have h : Size t.j 0 1 0 («X» 2 : Four k) := by simp [Size,degreeOf_X]
  have e := h.pow (2*q)
  rw [zero_mul,one_mul] at e
  simpa only [Nat.zero_add,den,weight] using e.mul (aux (Icc 1 132162))

theorem den_live {z : ι} (hz:z∈t.labels) (q:ℕ) (a:ℕ→ℕ) :
    eval (t.x z) (t.den q a) ≠ 0 := by
  rw [den,map_mul,map_pow,eval_X,map_prod]
  refine mul_ne_zero (pow_ne_zero _ (t.init z hz)) (Finset.prod_ne_zero_iff.mpr ?_)
  intro i hi
  rw [map_pow]
  exact pow_ne_zero _ (t.live z hz i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)

def Can (q m:ℕ) (a:ℕ→ℕ) (F:ι→k) : Prop :=
  ∃ P:Four k, Size t.j (weight a) (2*q+3*weight a+m) m P ∧
    ∀z∈t.labels, eval (t.x z) P = eval (t.x z) (t.den q a) * F z

theorem const (q m:ℕ) (a:ℕ→ℕ) (x:k) : t.Can q m a (fun _=>x) := by
  refine ⟨C x*t.den q a, ((t.den_size q a).scale _).up le_rfl (by omega) (by omega), ?_⟩
  intro z hz
  rw [map_mul,eval_C,mul_comm]

theorem zero (q m:ℕ) (a:ℕ→ℕ) : t.Can q m a (fun _=>0) := t.const q m a 0

variable {t} {F G:ι→k} {q r m n:ℕ} {a b:ℕ→ℕ}

theorem Can.like (h:t.Can q m a F) (he:∀z∈t.labels,G z=F z) : t.Can q m a G := by
  obtain ⟨P,hP,hv⟩ := h
  exact ⟨P,hP,fun z hz => by rw [he z hz,hv z hz]⟩

theorem Can.mul (h:t.Can q m a F) (g:t.Can r n b G) :
    t.Can (q+r) (m+n) (a+b) (fun z => F z*G z) := by
  obtain ⟨P,hP,hv⟩ := h
  obtain ⟨Q,hQ,hw⟩ := g
  refine ⟨P*Q,(hP.mul hQ).up (weight_add a b).ge ?_ le_rfl,?_⟩
  · rw [weight_add];omega
  intro z hz
  rw [map_mul,den_mul,map_mul,hv z hz,hw z hz]
  ring

theorem Can.raise (h:t.Can q m a F) (hq:q≤r) (hm:m≤n) (ha:a≤b) : t.Can r n b F := by
  have he := h.mul (t.const (r-q) (n-m) (b-a) 1)
  have e:a+(b-a)=b := by funext i;exact Nat.add_sub_of_le (ha i)
  simpa only [Nat.add_sub_of_le hq,Nat.add_sub_of_le hm,e,mul_one] using he

theorem Can.scale (h:t.Can q m a F) (x:k) : t.Can q m a (fun z => F z*x) := by
  obtain ⟨P,hP,hv⟩ := h
  refine ⟨C x*P,hP.scale _,?_⟩
  intro z hz
  rw [map_mul,eval_C,hv z hz];ring

theorem Can.add (h:t.Can q m a F) (g:t.Can q m a G) : t.Can q m a (fun z => F z+G z) := by
  obtain ⟨P,hP,hv⟩ := h
  obtain ⟨Q,hQ,hw⟩ := g
  exact ⟨P+Q,hP.add hQ,fun z hz => by rw [map_add,hv z hz,hw z hz,mul_add]⟩

theorem can_sum {α:Type} {s:Finset α} {F:α→ι→k}
    (h:∀i∈s,t.Can q m a (F i)) : t.Can q m a (fun z => ∑ i∈s,F i z) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using t.zero q m a
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Sheet

end
section
namespace Sheet
variable (t:Sheet ι k)
def fuel (cut q n:ℕ) : ℕ→ℕ :=
  if t.vary then fun i => if i ≤ cut then n/i else 0 else fun i => if i=1 then q else 0

def pos (n:ℕ) := if t.vary then n else 1

def divAt (n:ℕ) : Four k := «X» 2 ^ 2 * t.L (t.pos n)

theorem pos_ok {n:ℕ} (hn:1 ≤ n) (hn':n ≤ 132162) : 1 ≤ t.pos n ∧ t.pos n ≤ 132162 := by
  unfold pos; split <;> omega

theorem divAt_live {n:ℕ} {z:ι} (hz:z∈t.labels) (hn:1 ≤ n) (hn':n ≤ 132162) :
    eval (t.x z) (t.divAt n) ≠ 0 := by
  rw [divAt,map_mul,map_pow,eval_X]
  have hp := t.pos_ok hn hn'
  exact mul_ne_zero (pow_ne_zero _ (t.init z hz)) (t.live z hz _ hp.1 hp.2)

theorem den_tip {n:ℕ} (hn:1 ≤ n) (hn':n ≤ 132162) : t.den 1 (tip (t.pos n))=t.divAt n := by
  have hp := t.pos_ok hn hn'
  unfold den divAt
  rw [Finset.prod_eq_single_of_mem (t.pos n) (mem_Icc.mpr hp)]
  · simp [tip]
  intro i _ hi
  simp [tip,hi]

theorem fuel_mono {c d q r m n:ℕ} (hc:c ≤ d) (hq:q ≤ r) (hm:m ≤ n) :
    t.fuel c q m  ≤  t.fuel d r n := by
  intro i
  unfold fuel
  split <;> dsimp only
  · split <;> split
    · exact Nat.div_le_div_right hm
    all_goals first | exact Nat.zero_le _ | omega
  split <;> omega

theorem fuel_combine (c q r m n:ℕ) :
    t.fuel c q m + t.fuel c r n  ≤  t.fuel c (q+r) (m+n) := by
  intro i
  rw [Pi.add_apply]
  unfold fuel
  split <;> dsimp only
  · split
    · by_cases hi:i=0
      · simp [hi]
      apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hi)).mpr
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self m i) (Nat.div_mul_le_self n i)
    omega
  split <;> omega

theorem fuel_next {q m n:ℕ} (hn:1 ≤ n) (hm:m ≤ n) :
    t.fuel (n-1) q m + tip (t.pos n)  ≤  t.fuel n (q+1) n := by
  intro i
  rw [Pi.add_apply]
  unfold fuel pos tip
  split <;> dsimp only
  · by_cases hi:i=n
    · subst i
      rw [if_neg (by omega : ¬ n ≤ n-1), if_pos rfl, if_pos le_rfl, Nat.div_self (by omega)]
    rw [if_neg hi,add_zero]
    split <;> split
    · exact Nat.div_le_div_right hm
    all_goals omega
  split <;> omega

variable {t} {n q m v : ℕ} {F : ι→k} {P : Four k}

theorem Can.tap (h:t.Can q m (t.fuel (n-1) q m) F) (hm:m ≤ n)
    (hn:1 ≤ n) (hn':n ≤ 132162) (hP:Size t.j 1 v 0 P) (hv:v+m ≤ 5+n) :
    t.Can (q+1) n (t.fuel n (q+1) n)
      (fun z => eval (t.x z) P * F z / eval (t.x z) (t.divAt n)) := by
  refine Can.raise (a:=t.fuel (n-1) q m + tip (t.pos n)) ?_ le_rfl le_rfl (t.fuel_next hn hm)
  obtain ⟨Q,hQ,hval⟩ := h
  have hp := t.pos_ok hn hn'
  refine ⟨Q*P,?_,?_⟩
  · rw [weight_add,tip_weight hp.1 hp.2]
    exact (hQ.mul hP).up le_rfl (by omega) (by omega)
  intro z hz
  rw [map_mul,hval z hz,den_mul,den_tip _ hn hn',map_mul,
    mul_assoc _ (eval (t.x z) (t.divAt n)) _,mul_div_cancel₀ _ (t.divAt_live hz hn hn')]
  ring
end Sheet

end
section
namespace Sheet

structure Series (t:Sheet ι k) (c r a:ℕ) (F:ι→Polynomial k) : Prop where
  ok : a ≤ r
  low : ∀n<r, ∀z∈t.labels, (F z).coeff n = 0
  fits : ∀n<r+c,t.Can (2*n-r-a) (n-a) (t.fuel c (2*n-r-a) (n-a)) (fun z => (F z).coeff n)

variable {t:Sheet ι k} {a b c r s:ℕ} {F G : ι→Polynomial k}

theorem Series.theta (h : t.Series c r a F) :
    t.Series c r a (fun z => Aster71.Plane.QuadTaylor.Euler.theta (F z)) := by
  refine ⟨h.ok,?_,?_⟩
  · intro n hn z hz
    rw [theta_coeff,h.low _ hn z hz,zero_mul]
  intro n hn
  simpa only [theta_coeff] using (h.fits n hn).scale (n:k)

theorem Series.prod (h : t.Series c r a F) (g : t.Series c s b G) :
    t.Series c (r+s) (a+b) (fun z => F z * G z) := by
  refine ⟨Nat.add_le_add h.ok g.ok,?_,?_⟩
  · intro n hn z hz
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun u hu => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
    by_cases h₀ : u.1 < r
    · rw [h.low _ h₀ _ hz,zero_mul]
    rw [g.low _ (by omega : u.2< s) _ hz,mul_zero]
  intro n hn
  simp only [Polynomial.coeff_mul]
  refine can_sum (F:=fun (u : ℕ × ℕ) z => (F z).coeff u.1 * (G z).coeff u.2) ?_
  intro u hu
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
  by_cases h₀ : u.1 < r
  · exact (t.zero ..).like fun z hz => by rw [h.low _ h₀ _ hz,zero_mul]
  by_cases h₁ : u.2 < s
  · exact (t.zero ..).like fun z hz => by rw [g.low _ h₁ _ hz,mul_zero]
  have hr := h.ok
  have hs := g.ok
  have hp := (h.fits u.1 (by omega)).mul (g.fits u.2 (by omega))
  exact hp.raise (by omega) (by omega)
    ((t.fuel_combine c _ _ _ _).trans (t.fuel_mono le_rfl (by omega) (by omega)))

theorem X_series (t : Sheet ι k) (c : ℕ) : t.Series c 1 1 (fun _ => Polynomial.X) := by
  refine ⟨le_rfl,?_,?_⟩
  · intro n hn z hz
    rw [Nat.eq_zero_of_le_zero (by omega : n ≤ 0)]
    simp
  intro n hn
  exact t.const _ _ _ ((Polynomial.X:Polynomial k).coeff n)

theorem Series.pow (h : t.Series c 1 a F) (m : ℕ) :
    t.Series c m (m*a) (fun z => F z ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero,zero_mul]
    exact ⟨le_rfl,fun n hn => False.elim (Nat.not_lt_zero _ hn), fun n _ =>
      t.const _ _ _ ((1:Polynomial k).coeff n)⟩
  | succ j ih => simpa only [pow_succ,Nat.succ_mul] using ih.prod h

theorem Series.term (h : t.Series c 1 0 F) (u v w : ℕ) :
    t.Series c (u+v+w) u (fun z => product u v w (F z)) := by
  simpa only [mul_one,mul_zero,add_zero,product,euler,Aster71.Plane.QuadTaylor.Euler.theta] using
    (((X_series t c).pow u |>.prod (h.pow v)).prod (h.theta.pow w))
end Sheet


end
end
section
open Generic (layer shift contribution window)
local notation "px" => Polynomial.X
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem eval_layer {P:Four k} (h:degreeOf 1 P ≤ 6) (s t v:k) (b:ℕ) :
    eval ![s,t,v] (layer P 0 b) =
      ∑ y∈range 7, if b ≤ y then
        (y.choose b:k)*eval ![s,t] (Aster71.Plane.QuadTaylor.Euler.Simple.pick P 0 y)*v^(y-b) else 0 := by
  let L := range (degreeOf 0 P+1) ×ˢ range 7
  have hs : bounds P ⊆ L := by
    intro u hu
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (monomial_le_degreeOf 0 hm)),
      mem_range.mpr (Nat.lt_succ_of_le ((monomial_le_degreeOf 1 hm).trans h))⟩
  unfold layer
  rw [Finset.sum_subset hs (by
    intro u hu hn
    simp [EulerFive.pick_out hn])]
  rw [show L=_ from rfl,Finset.sum_product,Finset.sum_eq_single_of_mem 0
    (mem_range.mpr (Nat.zero_lt_succ _))]
  · simp only [eq_self,true_and,map_sum,apply_ite (eval ![s,t,v]),map_zero,map_mul,
      eval_C,incl_eval,map_pow,eval_X]
    rfl
  intro i _ hi
  simp [hi]

end
section
open Generic (layer window shift)
open EulerFive (lift3 size_layer eval_lift)
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
namespace Sheet
variable {t:Sheet ι k} {n:ℕ} {f:ι→Polynomial k}
def x3 (t:Sheet ι k) (z:ι) : Fin 3→k := ![t.x z 0,t.x z 1,t.x z 2]

theorem charges {P:Four k} {d:ℕ} (hP:Aster71.Plane.QuadTaylor.Euler.Simple.narrow P) (hy:degreeOf 1 P ≤ d)
    (hs:t.Series (n-1) 1 0 f) (hn:1 ≤ n) (hn':n ≤ 132162)
    {c:ℕ} {L:Finset (ℕ×ℕ)} (hc: (c=0 ∧ d ≤ 6) ∨ (c=1 ∧ d ≤ 5))
    (hu:∀u∈L,u.1≠0 ∨ u.2+c≠1) :
    t.Can (2*n-1) n (t.fuel n (2*n-1) n) (fun z =>
      ∑ u∈L, Generic.term P 0 c n (f z) (t.x3 z) u / eval (t.x z) (t.divAt n)) := by
  apply can_sum (F:=fun (u:ℕ×ℕ) z =>
    Generic.term P 0 c n (f z) (t.x3 z) u / eval (t.x z) (t.divAt n))
  intro u hv
  have hx := hu u hv
  by_cases h0:u.1+u.2+c=0
  · apply (t.zero ..).like
    intro z _
    simp [Generic.term,product,show u.1=0 by omega,show u.2=0 by omega,
      show c=0 by omega,Polynomial.coeff_one,Nat.ne_of_gt hn]
  by_cases ht:u.1+u.2+c=1
  · have h1 : u.1=1 := by omega
    have hv : Size t.j 1 (d-u.2) 0 (lift3 (layer P u.1 u.2)) := size_layer hP hy _ _
    have hh := (t.const (2*n-2) (n-u.1) (t.fuel (n-1) (2*n-2) (n-u.1))
      (((Polynomial.X:Polynomial k)^u.1).coeff n))
    have ha := hh.tap (Nat.sub_le n u.1) hn hn' hv (by omega)
    rw [show 2*n-2+1=2*n-1 by omega] at ha
    apply ha.like
    intro z hz
    have he : t.x z = ![t.x z 0,t.x z 1,t.x z 2,t.x z 3] := by
      ext i;fin_cases i <;> rfl
    simp only [Generic.term,add_zero,x3,product,show u.2=0 by omega,show c=0 by omega,pow_zero,mul_one]
    conv_rhs => lhs;lhs;rw [he,eval_lift]
  have hh := (hs.term u.1 u.2 c).fits n (by omega)
  have hr := hh.raise (show _ ≤ 2*n-2 by omega) le_rfl
    (t.fuel_mono le_rfl (show _ ≤ 2*n-2 by omega) le_rfl)
  have ha := hr.tap (Nat.sub_le n u.1) hn hn' (size_layer hP hy u.1 u.2) (by omega)
  rw [show 2*n-2+1=2*n-1 by omega] at ha
  apply ha.like
  intro z hz
  have he : t.x z = ![t.x z 0,t.x z 1,t.x z 2,t.x z 3] := by
    ext i;fin_cases i <;> rfl
  simp only [Generic.term,add_zero,x3]
  conv_rhs => lhs;lhs;rw [he,eval_lift]

theorem solve (t:Sheet ι k) (f:ι→Polynomial k) (D N:Four k)
    (hD:Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hN:Aster71.Plane.QuadTaylor.Euler.Simple.narrow N) (hyD:degreeOf 1 D ≤ 5) (hyN:degreeOf 1 N ≤ 6)
    (hz:∀z∈t.labels,(f z).coeff 0=0)
    (hv:∀z∈t.labels, (f z).coeff t.j=t.x z 3)
    (σ:ℕ→k) (hj:∀i:ℕ,1 ≤ i → i ≤ 132162 → i≠t.j → σ i≠0)
    (he:∀z∈t.labels,∀ n:ℕ,1 ≤ n → n ≤ 132162 → n≠t.j →
      σ n*eval (t.x z) (t.divAt n) * (f z).coeff n =
      (∑ u∈(window N).erase (0,1), Generic.term N 0 0 n (f z) (t.x3 z) u) -
      ∑ u∈(window D).erase (0,0), Generic.term D 0 1 n (f z) (t.x3 z) u)
    (n:ℕ) (hn:n ≤ 132162) :
    t.Can (2*n-1) n (t.fuel n (2*n-1) n) (fun z => (f z).coeff n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz' : n=0
    · subst n
      exact (t.zero ..).like hz
    have hp := Nat.pos_of_ne_zero hz'
    by_cases hj' : n=t.j
    · subst n
      refine ⟨t.den (2*t.j-1) (t.fuel t.j (2*t.j-1) t.j) * «X» 3,?_,?_⟩
      · have hx : Size t.j 0 0 t.j («X» 3 : Four k) := by simp [Size,degreeOf_X]
        exact ((t.den_size _ _).mul hx).up (by omega) (by omega) (by omega)
      intro z h
      rw [map_mul,eval_X,←hv z h]
    have hs : t.Series (n-1) 1 0 f := by
      refine ⟨Nat.zero_le _,?_,?_⟩
      · intro i hi
        rw [show i=0 by omega]
        exact hz
      intro i hi
      simp only [Nat.sub_zero]
      exact (ih i (by omega) (by omega)).raise le_rfl le_rfl (t.fuel_mono (by omega) le_rfl le_rfl)
    have h1 := charges hN hyN hs hp hn (c:=0) (L:=(window N).erase (0,1))
      (Or.inl ⟨rfl,le_rfl⟩) (by
        intro u hu
        have hx := (mem_erase.mp hu).1
        by_contra! heq
        exact hx (Prod.ext (by dsimp;omega) (by dsimp;omega)))
    have h2 := charges hD hyD hs hp hn (c:=1) (L:=(window D).erase (0,0))
      (Or.inr ⟨rfl,le_rfl⟩) (by
        intro u hu
        have hx := (mem_erase.mp hu).1
        by_contra! hq
        exact hx (Prod.ext (by dsimp;omega) (by dsimp;omega)))
    apply ((h1.add (h2.scale (-1))).scale (σ n)⁻¹).like
    intro z h
    rw [←Finset.sum_div,←Finset.sum_div,mul_neg_one,←sub_eq_add_neg,
      ←sub_div,←he z h n hp hn hj']
    have hm := t.divAt_live h hp hn
    have hne := hj n hp hn hj'
    field_simp
end Sheet

end
section
open Generic (layer shift)
section
open Arc Generic.Budget
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
namespace Sheet
variable (t:Sheet ι k)

def profile : Rect := if t.vary then ![7,7,22,1] else ![1,1,6,1]

theorem profile_pos : ∀i,0<t.profile i := by
  intro i
  unfold profile
  split <;> fin_cases i <;> decide

def ψ (z:ι) : Wide k →ₐ[k] k :=
  { toRingHom := eval (t.x z), commutes' := fun _ => eval_C _ }

theorem fuel_le (n:ℕ) : weight (t.fuel n (2*n-1) n)  ≤  if t.vary then 13*n else 2*n := by
  unfold fuel
  split
  · exact Arc.sum_le _ n (by
      intro j hj hk
      split
      · exact Nat.div_mul_le_self n j
      simp)
  simp only [weight]
  rw [Finset.sum_eq_single_of_mem 1 (by simp)]
  · simp
  intro i _ hi
  simp [hi]

theorem room_fit {J:ℕ} (hj:1 ≤ J) (htu:J ≤ t.j)
    {P:Four k} {n:ℕ} (h:Size t.j (weight (t.fuel n (2*n-1) n))
      (2*(2*n-1)+3*weight (t.fuel n (2*n-1) n)+n+1) n P) :
    P∈(fast (stride k t.profile t.profile_pos J hj)).W (n+1) := by
  apply Arc.mem_room.mpr
  intro i
  obtain ⟨h0,h1,h2,h3⟩ := h
  have hh := t.fuel_le n
  have he : degreeOf 3 P ≤ 2*(n+1)/J := by
    apply (Nat.le_div_iff_mul_le hj).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ htu).trans (h3.trans (by omega))
  unfold profile sizes
  by_cases hv:t.vary=true <;> fin_cases i <;>
    simp only [hv, if_true, Bool.false_eq_true, if_false] at hh ⊢ <;>
    norm_num at * <;> omega

theorem packet {J:ℕ} (hj:1 ≤ J) (htu:J ≤ t.j)
    (δ : ι→Polynomial k) (hv:∀ z∈t.labels,t.x z 2=(δ z).coeff 0)
    (h : ∀ i ≤ 132162, t.Can (2*i-1) i (t.fuel i (2*i-1) i)
      (fun z => (Aster71.Plane.Cubic.Grid.Generic.shift (δ z)).coeff i)) :
    Covers (fast (stride k t.profile t.profile_pos J hj)) t.labels t.ψ δ := by
  intro n hn
  let q := 2*n-1
  let a := t.fuel n q n
  let W := (fast (stride k t.profile t.profile_pos J hj)).W (n+1)
  have fit (l:ℕ) (hl:l ≤ n) : ∃ P:Four k, P∈W ∧ ∀ z∈t.labels,
      eval (t.x z) P=eval (t.x z) (t.den q a)*(δ z).coeff l := by
    by_cases h0:l=0
    · subst l
      have hx : Size t.j 0 1 0 («X» 2 : Four k) := by simp [Size,degreeOf_X]
      refine ⟨t.den q a*«X» 2, t.room_fit hj htu ?_,?_⟩
      · exact ((t.den_size q a).mul hx).up (by unfold a q;omega)
          (by unfold a q;omega) (by omega)
      intro z h
      rw [map_mul,eval_X,hv z h]
    obtain ⟨P,hP,hvP⟩ := (h l (by omega)).raise (show 2*l-1 ≤ q by unfold q;omega) hl
      (t.fuel_mono hl (show 2*l-1≤q by unfold q;omega) hl)
    refine ⟨P,t.room_fit hj htu (hP.up le_rfl (Nat.le_succ _) le_rfl),?_⟩
    intro z hz'
    simpa only [Aster71.Plane.Cubic.Grid.Generic.shift,Polynomial.coeff_sub,Polynomial.coeff_C_of_ne_zero h0,
      sub_zero] using hvP z hz'
  choose! P hP hval using fit
  refine ⟨t.den q a,P,t.room_fit hj htu ?_,hP,
    fun z hz' => ⟨t.den_live hz' _ _, fun l hl => hval l hl z hz'⟩⟩
  exact (t.den_size q a).up le_rfl (by unfold a q;omega) (by omega)
end Sheet

end
section
open Arc (sizes Rect mix amplify)
variable {α : Type} {Γ : Finset ι} {δ : ι → Polynomial k} {I : Finset α} {site value : α → k}
open EulerFive (fourth linearized)
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem count (h : Chart Γ δ I site value) (S T : ι → k)
    (D N : Four k) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D  ≤  5) (hN : degreeOf 1 N  ≤  6)
    (h0 : ∀z∈Γ, (δ z).coeff 0 ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (j J:ℕ) (hj:1 ≤ J) (hj':J ≤ 132162) (hc:J ≤ j)
    (w:ι→k) (hw:∀z∈Γ,(Aster71.Plane.Cubic.Grid.Generic.shift (δ z)).coeff j=w z)
    (b:Bool) (L:ℕ→Four k) (hL:∀i,Size j 1 3 0 (L i))
    (hl:∀z∈Γ,∀i:ℕ,1 ≤ i → i ≤ 132162 → eval ![S z,T z,(δ z).coeff 0,w z] (L i)≠0)
    (σ:ℕ→k) (hs:∀i:ℕ,1 ≤ i → i ≤ 132162 → i≠j → σ i≠0)
    (hr:∀z∈Γ,∀n:ℕ,
      (n:k)*eval ![S z,T z,(δ z).coeff 0] (layer D 0 0) -
        eval ![S z,T z,(δ z).coeff 0] (layer N 0 1) =
      σ n*((δ z).coeff 0 ^ 2*eval ![S z,T z,(δ z).coeff 0,w z] (L (if b then n else 1))))
    (F G:Four k) (r t:Rect) (hf:F≠0) (hg:G≠0)
    (hp:IsRelPrime F G) (hF:sizes F ≤ r) (hG:sizes G ≤ t)
    (hv:∀z∈Γ,eval ![S z,T z,(δ z).coeff 0,w z] F=0 ∧ eval ![S z,T z,(δ z).coeff 0,w z] G=0) :
    Γ.card*J^2  ≤  2*(2*194310)^2*mix (amplify (if b then ![7,7,22,1] else ![1,1,6,1]) J) r t := by
  let u : Sheet ι k := ⟨Γ,fun z => ![S z,T z,(δ z).coeff 0,w z],j,b,L,hL,h0,hl⟩
  have hh : ∀i ≤ 132162, u.Can (2*i-1) i (u.fuel i (2*i-1) i)
      (fun z => (Aster71.Plane.Cubic.Grid.Generic.shift (δ z)).coeff i) := by
    apply u.solve (fun z=>Aster71.Plane.Cubic.Grid.Generic.shift (δ z)) D N hd hn hD hN (fun z _ => Generic.shift_zero _) hw σ hs
    intro z hz n h1 h2 h3
    have ht := linearized (he z hz) n h2
    rw [hr z hz n] at ht
    rw [Sheet.divAt,map_mul, map_pow,eval_X]
    exact ht
  have hpack := u.packet hj hc δ (fun z _ => rfl) hh
  exact Arc.project_j u.profile u.profile_pos J hj hj' r t hf hg hp hF hG
    h.hN h.hA h.overlap h.hs h.hz h.hd h.hi hpack (fun z hz => (hv z hz).1) (fun z hz => (hv z hz).2)

theorem count_no (h : Chart Γ δ I site value) (S T : ι → k)
    (D N : Four k) (hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D) (hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N)
    (hD : degreeOf 1 D  ≤  5) (hN : degreeOf 1 N  ≤  6)
    (h0 : ∀z∈Γ, (δ z).coeff 0 ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (b:Bool) (L:ℕ→Four k) (hL:∀i,Size 132163 1 3 0 (L i))
    (hl:∀z∈Γ,∀i:ℕ,1 ≤ i → i ≤ 132162 → eval ![S z,T z,(δ z).coeff 0,0] (L i)≠0)
    (σ:ℕ→k) (hs:∀i:ℕ,1 ≤ i → i ≤ 132162 → i≠132163 → σ i≠0)
    (hr:∀z∈Γ,∀n:ℕ,
      (n:k)*eval ![S z,T z,(δ z).coeff 0] (layer D 0 0) -
        eval ![S z,T z,(δ z).coeff 0] (layer N 0 1) =
      σ n*((δ z).coeff 0 ^ 2*eval ![S z,T z,(δ z).coeff 0,0] (L (if b then n else 1))))
    (F:Four k) (d:ℕ) (hf:F≠0) (hF:Size 1 1 d 0 F)
    (hv:∀z∈Γ,eval ![S z,T z,(δ z).coeff 0,0] F=0) :
    Γ.card  ≤  2*(2*194310)^2*mix (amplify (if b then ![7,7,22,1] else ![1,1,6,1]) 1)
      ![1,1,d,0] ![0,0,0,1] := by
  have hw : ∀z∈Γ,(Aster71.Plane.Cubic.Grid.Generic.shift (δ z)).coeff 132163=0 := by
    intro z hz
    have hd := h.hd z hz
    rw [Aster71.Plane.Cubic.Grid.Generic.shift,Polynomial.coeff_sub,Polynomial.coeff_C_of_ne_zero (by decide : 132163≠0),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
  have hs₃ : sizes («X» 3:Four k) ≤ ![0,0,0,1] := by
    intro i
    fin_cases i <;> simp [sizes,degreeOf_X]
  have hc := count h S T D N hd hn hD hN h0 he 132163 1 (by decide) (by decide)
    (by decide) (fun _=>0) hw b L hL hl σ hs hr F («X» 3) _ _ hf (X_ne_zero _) (fourth hF hf)
    hF.rect hs₃ (fun z hz=>⟨hv z hz,by simp⟩)
  rwa [one_pow,mul_one] at hc

end
end
end
section
open MvPolynomial Finset QuadTaylor.Euler QuadTaylor.Euler.Simple EulerFive
open scoped Classical
variable {k ι α : Type} [Field k] [CharP k 2130706433]
  {Γ : Finset ι} {δ : ι → Polynomial k} {I : Finset α} {site value : α → k}
open Generic (shift layer)
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
structure Slice (D N F M : Four k) (L : ℕ→Four k) : Prop where
  hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D
  hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N
  hD : degreeOf 1 D ≤ 5
  hN : degreeOf 1 N ≤ 6
  hF : Size 1 1 3 0 F
  hM : ∀ j, Size j 1 3 0 M
  hL : ∀ i j, Size j 1 3 0 (L i)
  dL : ∀ i j, L i = L j + C ((i:k)-(j:k)) * M
  hr : ∀ (s t w : k) (g : Polynomial k), g.coeff 0 ≠ 0 →
    Polynomial.X^132187 ∣ applyTo g s t D * theta g - applyTo g s t N →
    eval ![s,t,g.coeff 0,w] F = 0 ∧
    ∀ i : ℕ, (i:k)*eval ![s,t,g.coeff 0] (layer D 0 0) -
      eval ![s,t,g.coeff 0] (layer N 0 1) =
      g.coeff 0 ^ 2 * eval ![s,t,g.coeff 0,w] (L i)
  sep : ∀ i : ℕ, 1 ≤ i → i ≤ 132162 →
    L i ≠ 0 ∧ ∀ R : Four k, R ∣ F → R ∣ L i → degreeOf 2 R = 0

variable {D N F M : Four k} {L : ℕ→Four k}

theorem unw {U : Four k} (h : Size 1 1 3 0 U) (s t v w : k) :
    eval ![s,t,v,w] U = eval ![s,t,v,0] U := by
  refine MvPolynomial.hom_congr_vars ?_ (fun i hi _ => ?_) rfl
  · ext z; simp
  have he : i≠3 := by
    rintro rfl
    exact mem_vars_iff_degreeOf_ne_zero.mp hi (by simpa using h.2.2.2)
  rw [eval_X,eval_X]
  fin_cases i <;> simp_all

theorem Slice.free (a : Slice D N F M L) (h : Chart Γ δ I site value) (S T : ι → k)
    (h0 : ∀z∈Γ, (δ z).coeff 0 ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (hp : F ≠ 0)
    (hf : ∀z∈Γ,∀i:ℕ,1 ≤ i → i ≤ 132162 →
      eval ![S z,T z,(δ z).coeff 0,0] (L i)≠0) :
    Γ.card ≤ 2*(2*194310)^2*455 := by
  have e (z : ι) (hz:z∈Γ) := a.hr (S z) (T z) 0 (δ z) (h0 z hz) (he z hz)
  exact count_no h S T D N a.hd a.hn a.hD a.hN h0 he true L
    (fun i=>a.hL i 132163) hf (fun _=>1) (fun _ _ _ _=>one_ne_zero)
    (fun z hz n=>by simpa using (e z hz).2 n)
    F 3 hp a.hF (fun z hz=>(e z hz).1)

theorem Slice.fixed (a : Slice D N F M L) (h : Chart Γ δ I site value) (S T : ι → k)
    (h0 : ∀z∈Γ, (δ z).coeff 0 ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (hp : F ≠ 0) (hy : ∀z∈Γ,eval ![S z,T z,0,0] F ≠ 0)
    (hx : ∀z∈Γ,eval ![S z,T z,(δ z).coeff 0,0] (L 1)≠0)
    (j:ℕ) (hj:1 ≤ j) (hj':j ≤ 132162)
    (hf:∀z∈Γ,eval ![S z,T z,(δ z).coeff 0,0] (L j)=0) :
    Γ.card*j ≤ 2*(2*194310)^2*24 := by
  let w := fun z => (Aster71.Plane.Cubic.Grid.Generic.shift (δ z)).coeff j
  have e (z : ι) (hz:z∈Γ) := a.hr (S z) (T z) (w z) (δ z) (h0 z hz) (he z hz)
  have hval (z:ι) (hz:z∈Γ) : eval ![S z,T z,(δ z).coeff 0,w z] (L j)=0 := by
    rw [unw (a.hL j 1),hf z hz]
  have hv (z:ι) (hz:z∈Γ) : eval ![S z,T z,(δ z).coeff 0,w z] M≠0 := by
    rw [unw (a.hM 1)]
    intro hh
    apply hx z hz
    rw [a.dL 1 j,map_add,hf z hz,map_mul,hh,mul_zero,zero_add]
  have hs (i:ℕ) (_:1 ≤ i) (h2:i ≤ 132162) (hne:i≠j) : (i:k)-(j:k)≠0 := by
    exact sub_ne_zero.mpr (fun h=>hne (CharP.natCast_injOn_Iio k 2130706433
      (show i<2130706433 by omega) (show j<2130706433 by omega) h))
  obtain ⟨hl,hs'⟩ := a.sep j hj hj'
  obtain ⟨U,V,hu,hv',huv,hU,hV,hpair⟩ := Aster71.Plane.Cubic.Grid.EulerFive.peel hp hl a.hF.rect (a.hL j 1).rect hs'
  have hh := count h S T D N a.hd a.hn a.hD a.hN h0 he j j hj hj' le_rfl w
    (fun _ _=>rfl) false (fun _=>M) (fun _=>a.hM j)
    (fun z hz _ _ _=>hv z hz) (fun n=>(n:k)-(j:k)) hs
    (fun z hz n=>by
      rw [(e z hz).2 n,a.dL n j,map_add,hval z hz,map_mul,eval_C,zero_add]
      ring)
    U V _ _ hu hv' huv hU hV
    (fun z hz=>hpair (S z) (T z) _ (w z) (by rw [unw a.hF]; exact hy z hz)
      (e z hz).1 (hval z hz))
  have mx : Arc.mix (Arc.amplify ![1,1,6,1] j) ![1,1,3,0] ![1,1,3,0]=24*j := by
    simp [Arc.mix,Arc.amplify]
    ring
  apply Nat.le_of_mul_le_mul_right _ (show 0<j from hj)
  rw [mul_assoc,←sq,mul_assoc (2*(2*194310)^2),←mx]
  exact hh

end
section
variable {D N F M : Four k} {L : ℕ→Four k}
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
theorem Slice.bound (a : Slice D N F M L) (h : Chart Γ δ I site value) (S T : ι → k)
    (h0 : ∀z∈Γ, (δ z).coeff 0 ≠ 0)
    (he : ∀z∈Γ,Polynomial.X^132187 ∣
      applyTo (δ z) (S z) (T z) D * theta (δ z) - applyTo (δ z) (S z) (T z) N)
    (hp : F ≠ 0) (hy : ∀z∈Γ,eval ![S z,T z,0,0] F ≠ 0)
    (hx : ∀z∈Γ,eval ![S z,T z,(δ z).coeff 0,0] (L 1)≠0) :
    Γ.card ≤ 2*(2*194310)^2*767 := by
  let m (z:ι) (j:ℕ) := eval ![S z,T z,(δ z).coeff 0,0] (L j)
  let free := Γ.filter fun z => ∀j:ℕ,1 ≤ j → j ≤ 132162 → m z j≠0
  let fixed (j:ℕ) := Γ.filter fun z => m z j=0
  have hfree : free.card  ≤  2*(2*194310)^2*455 := by
    have hs : free ⊆ Γ := filter_subset _ _
    exact a.free (subchart h hs) S T (fun z hz=>h0 z (hs hz)) (fun z hz=>he z (hs hz)) hp (fun _ hz=>(mem_filter.mp hz).2)
  have hfix (j:ℕ) (hj:1 ≤ j) (hj':j ≤ 132162) :
      (fixed j).card*j  ≤  2*(2*194310)^2*24 := by
    have hs : fixed j ⊆ Γ := filter_subset _ _
    exact a.fixed (subchart h hs) S T (fun z hz=>h0 z (hs hz)) (fun z hz=>he z (hs hz)) hp
      (fun z hz=>hy z (hs hz)) (fun z hz=>hx z (hs hz)) j hj hj'
      (fun _ hz=>(mem_filter.mp hz).2)
  have hsum := Arc.sum_le (fun j=>(fixed j).card) _ hfix
  have hu : Γ ⊆ free ∪ (Icc 1 132162).biUnion fixed := by
    intro z hz
    by_cases hr : ∀j:ℕ,1 ≤ j → j ≤ 132162 → m z j≠0
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hr⟩)
    push Not at hr
    obtain ⟨j,hj,hj',hval⟩ := hr
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨j,mem_Icc.mpr ⟨hj,hj'⟩,mem_filter.mpr ⟨hz,hval⟩⟩)
  exact (card_le_card hu).trans ((card_union_le ..).trans
    ((Nat.add_le_add hfree (card_biUnion_le.trans hsum)).trans (by decide)))


end
end
section
open Polynomial Finset Cramer QuadTaylor.Euler.Simple EulerFive
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mx" => MvPolynomial.X
section
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {U V : (PairPoly k)[X]}
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000
def liftY : (PairPoly k)[X] →+* Four k := eval₂RingHom tag (mx 2)

@[simp] theorem lift_C (a : PairPoly k) : liftY (C a) = tag a := eval₂_C ..
@[simp] theorem lift_X : liftY («X» : (PairPoly k)[X]) = mx 2 := eval₂_X ..

def res (U V : (PairPoly k)[X]) :=
  if U.natDegree=0 then U.coeff 0 else resultant U V U.natDegree V.natDegree

def light (U : (PairPoly k)[X]) := U.natDegree ≤ 3 ∧ ∀ j i, degreeOf i (U.coeff j) ≤ 1

theorem res_nonzero (hU : U≠0) (hc : IsCoprime (U.map (algebraMap (Salt k) (Frozen k)))
    (V.map (algebraMap (Salt k) (Frozen k)))) : res U V ≠ 0 := by
  unfold res
  split
  · next h =>
    intro hz
    exact hU ((eq_C_of_natDegree_eq_zero h).trans (by rw [hz,map_zero]))
  have h := resultant_ne_zero _ _ hc
  have hi := IsFractionRing.injective (Salt k) (Frozen k)
  rw [natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi,resultant_map_map] at h
  exact fun he => h (by rw [he,map_zero])

theorem res_light (hu : light U) (hv : light V) (i:Fin 2) :
    degreeOf i (res U V) ≤ 6 := by
  unfold res
  split
  · exact (hu.2 0 i).trans (by decide)
  rw [resultant,Matrix.det_apply']
  refine (MvPolynomial.degreeOf_sum_le ..).trans (Finset.sup_le fun σ _=>?_ )
  have hsign : degreeOf i ((↑(Equiv.Perm.sign σ) : ℤ) : PairPoly k) = 0 := by
    rw [← map_intCast (MvPolynomial.C : k →+* PairPoly k)]
    exact MvPolynomial.degreeOf_C ..
  refine (MvPolynomial.degreeOf_mul_le ..).trans ?_
  rw [hsign,zero_add]
  refine (MvPolynomial.degreeOf_prod_le ..).trans (le_trans
    (Finset.sum_le_sum (g:=fun _=>1) (fun j _=>?_)) ?_)
  · simp only [sylvester,Matrix.of_apply]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left]
      split
      · exact hv.2 _ _
      · simp
    | right j =>
      rw [Fin.addCases_right]
      split
      · exact hu.2 _ _
      · simp
  simpa using Nat.add_le_add hu.1 hv.1

theorem res_cert : ∃ A B : Four k, liftY U*A+liftY V*B = tag (res U V) := by
  unfold res
  split
  · next h =>
    exact ⟨1,0,by rw [mul_one,mul_zero,add_zero,← lift_C,← eq_C_of_natDegree_eq_zero h]⟩
  next h =>
    obtain ⟨p,q,_,_,hp⟩ := exists_mul_add_mul_eq_C_resultant U V le_rfl le_rfl (Or.inl h)
    exact ⟨liftY p,liftY q,by rw [← map_mul,← map_mul,← map_add,hp,lift_C]⟩

theorem res_div (h : res U V≠0) (R:Four k) (h₁ : R∣liftY U) (h₂ : R∣liftY V) :
    degreeOf 2 R=0 := by
  obtain ⟨A,B,h'⟩ := res_cert (U:=U) (V:=V)
  have hd : R ∣ tag (res U V) := h' ▸ dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)
  exact Nat.eq_zero_of_le_zero ((degree_le hd ((map_ne_zero_iff _ tag_inj).mpr h) 2).trans
    (tag_no _).le)

theorem res_eval {s t v w:k} (h : ev ![s,t] (res U V)≠0)
    (hu : ev ![s,t,v,w] (liftY U)=0) : ev ![s,t,v,w] (liftY V)≠0 := by
  obtain ⟨A,B,h'⟩ := res_cert (U:=U) (V:=V)
  intro hv
  apply h
  rw [←tag_eval _ _ _ v w,←h',map_add,map_mul,map_mul,hu,hv,zero_mul,zero_mul,zero_add]

end
section
local notation "mc" => MvPolynomial.C
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {a b c d : PairPoly k}
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000
def clip (a b c d : PairPoly k) := C a+C b*«X»+C c*«X»^2+C d*«X»^3

theorem clip_eval (a b c d : PairPoly k) (s t v w:k) :
    ev ![s,t,v,w] (liftY (clip a b c d)) =
    ev ![s,t] a+ev ![s,t] b*v+ev ![s,t] c*v^2+ev ![s,t] d*v^3 := by
  simp [clip,tag_eval]

theorem clip_coeff (a b c d : PairPoly k) (j:ℕ) :
    (clip a b c d).coeff j = (if j=0 then a else 0)+(if j=1 then b else 0)+
      (if j=2 then c else 0)+(if j=3 then d else 0) := by
  simp only [clip,coeff_add,coeff_C,coeff_C_mul_X_pow,coeff_C_mul,coeff_X]
  split <;> simp [eq_comm]

theorem clip_ne (ha : a≠0) (b c d : PairPoly k) : clip a b c d ≠0 := by
  intro h
  have ht := congrArg (fun U : (PairPoly k)[X] => U.coeff 0) h
  simp [clip_coeff,ha] at ht

theorem lift_clip_ne (ha : a≠0) (b c d : PairPoly k) : liftY (clip a b c d) ≠0 := by
  intro hh
  have hv := congrArg (MvPolynomial.eval₂Hom (MvPolynomial.C : k →+* PairPoly k)
    ![mx 0,mx 1,0,0]) hh
  have he : (MvPolynomial.eval₂Hom (MvPolynomial.C : k →+* PairPoly k)
      ![mx 0,mx 1,0,0]).comp tag = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun r=>?_) (fun i=>?_)
    · simp [tag]
    · fin_cases i <;> simp [tag]
  simp [clip] at hv
  exact ha ((DFunLike.congr_fun he a).symm.trans hv)

theorem clip_size (ha : ∀i,degreeOf i a ≤ 1) (hb : ∀i,degreeOf i b ≤ 1)
    (hc : ∀i,degreeOf i c ≤ 1) (hd : ∀i,degreeOf i d ≤ 1) (j : ℕ) :
    Size j 1 3 0 (liftY (clip a b c d)) := by
  simp only [clip,map_add,map_mul,map_pow,lift_C,lift_X]
  exact ((((tag_size ha j).up le_rfl (by decide : 0≤3) le_rfl).add
    (((tag_size hb j).mul (x_size j)).up le_rfl (by decide) le_rfl)).add
    (((tag_size hc j).mul ((x_size j).pow 2)).up le_rfl (by decide) le_rfl)).add
    ((tag_size hd j).mul ((x_size j).pow 3))

theorem clip_light (ha : ∀i,degreeOf i a ≤ 1) (hb : ∀i,degreeOf i b ≤ 1)
    (hc : ∀i,degreeOf i c ≤ 1) (hd : ∀i,degreeOf i d ≤ 1) :
    light (clip a b c d) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr (fun j hj =>?_ ),fun j i =>?_⟩
  · simp [clip_coeff,show j≠0 by omega,show j≠1 by omega,show j≠2 by omega,show j≠3 by omega]
  simp only [clip_coeff]
  split_ifs <;> first | omega | simp [ha,hb,hc,hd]

def beamL (a b c d e f g : PairPoly k) (i:ℕ) :=
  clip (mc ((i:k)-3)*a) (mc (i:k)*e-mc (4:k)*b)
    (mc (i:k)*f-mc (5:k)*c) (mc (i:k)*g-mc (6:k)*d)

theorem beam_diff (a b c d e f g : PairPoly k) (i j:ℕ) :
    liftY (beamL a b c d e f g i) = liftY (beamL a b c d e f g j) +
      mc ((i:k)-(j:k))*liftY (clip a e f g) := by
  have hh (x:k) : tag (mc x) = (mc x:Four k) := by simp [tag]
  simp only [beamL,clip,map_add,map_mul,map_pow,lift_C,lift_X,map_sub,hh]
  ring

theorem beam_labels {a b : PairPoly k} (ha : ∀i,degreeOf i a ≤ 1) (hb : ∀i,degreeOf i b ≤ 1)
    (x y:k) (j:Fin 2) : degreeOf j (mc x*a-mc y*b) ≤ 1 :=
  (MvPolynomial.degreeOf_sub_le ..).trans (max_le
    ((MvPolynomial.degreeOf_C_mul_le ..).trans (ha j))
    ((MvPolynomial.degreeOf_C_mul_le ..).trans (hb j)))

end
end
section
open Polynomial Finset Cramer QuadTaylor.Euler QuadTaylor.Euler.Simple EulerFive
open MvPolynomial (degreeOf)
open scoped Classical
section
local notation "mx" => MvPolynomial.X
local notation "mc" => MvPolynomial.C
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {a b c d e f g : PairPoly k} {D N : Four k}
open Generic (layer)
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
def chip (q : Bool) (a b c d : PairPoly k) :=
  if q then clip b c d 0 else clip a b c d

structure Beam (D N : Four k) (q : Bool) (a b c d e f g : PairPoly k) : Prop where
  hd : Aster71.Plane.QuadTaylor.Euler.Simple.narrow D
  hn : Aster71.Plane.QuadTaylor.Euler.Simple.narrow N
  hD : degreeOf 1 D ≤ 5
  hN : degreeOf 1 N ≤ 6
  hD0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick D 0 j = (if j=2 then a else 0)+(if j=3 then e else 0)+
    (if j=4 then f else 0)+(if j=5 then g else 0)
  hN0 : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick N 0 j = (if j=3 then a else 0)+(if j=4 then b else 0)+
    (if j=5 then c else 0)+(if j=6 then d else 0)
  low : q=true → a=0
  high : (if q then b else a)≠0
  cop : ∀ i : ℕ, 1 ≤ i → i ≤ 132162 →
    IsCoprime ((chip q a b c d).map (algebraMap (Salt k) (Frozen k)))
      ((beamL a b c d e f g i).map (algebraMap (Salt k) (Frozen k)))

variable {q : Bool}
theorem Beam.edge (h:Beam D N q a b c d e f g) (s t w:k) (y:k[X]) (hz:y.coeff 0≠0)
    (he : «X»^132187 ∣ applyTo y s t D * theta y - applyTo y s t N) :
    ev ![s,t,y.coeff 0,w] (liftY (chip q a b c d))=0 ∧
    ∀ i : ℕ,(i:k)*ev ![s,t,y.coeff 0] (layer D 0 0)-ev ![s,t,y.coeff 0] (layer N 0 1) =
      y.coeff 0 ^ 2 * ev ![s,t,y.coeff 0,w] (liftY (beamL a b c d e f g i)) := by
  constructor
  · have hh := root_zero he
    rw [eval_layer h.hN] at hh
    norm_num [Finset.sum_range_succ,h.hN0,Nat.choose] at hh
    unfold chip
    split
    · next hq =>
      rw [h.low hq,map_zero,zero_mul,zero_add] at hh
      rw [clip_eval,map_zero (ev ![s,t]),zero_mul,add_zero]
      apply (mul_eq_zero.mp (show (y.coeff 0)^4 * _ = 0 from ?_)).resolve_left (pow_ne_zero _ hz)
      convert hh using 1
      ring
    rw [clip_eval]
    apply (mul_eq_zero.mp (show (y.coeff 0)^3 * _ = 0 from ?_)).resolve_left (pow_ne_zero _ hz)
    convert hh using 1
    ring
  intro i
  rw [eval_layer (h.hD.trans (by decide)),eval_layer h.hN,beamL,clip_eval]
  norm_num [Finset.sum_range_succ,h.hN0,h.hD0,Nat.choose]
  ring

theorem Beam.labels (h:Beam D N q a b c d e f g) :
    (∀i,degreeOf i a ≤ 1) ∧ (∀i,degreeOf i b ≤ 1) ∧ (∀i,degreeOf i c ≤ 1) ∧
    (∀i,degreeOf i d ≤ 1) ∧ (∀i,degreeOf i e ≤ 1) ∧ (∀i,degreeOf i f ≤ 1) ∧
    (∀i,degreeOf i g ≤ 1) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [h.hN0] using pick_bound h.hn 0 3
  · simpa [h.hN0] using pick_bound h.hn 0 4
  · simpa [h.hN0] using pick_bound h.hn 0 5
  · simpa [h.hN0] using pick_bound h.hn 0 6
  · simpa [h.hD0] using pick_bound h.hd 0 3
  · simpa [h.hD0] using pick_bound h.hd 0 4
  · simpa [h.hD0] using pick_bound h.hd 0 5

theorem Beam.live (h:Beam D N q a b c d e f g) :
    chip q a b c d ≠ 0 ∧ liftY (chip q a b c d)≠0 := by
  have ht := h.high
  cases q <;> simp only [chip,Bool.false_eq_true,if_false,if_true] at ht ⊢ <;>
    exact ⟨clip_ne ht _ _ _,lift_clip_ne ht _ _ _⟩

theorem Beam.lights (h:Beam D N q a b c d e f g) :
    light (chip q a b c d) ∧ ∀ j, light (beamL a b c d e f g j) := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := h.labels
  refine ⟨?_,fun j=>?_⟩
  · unfold chip
    split
    · exact clip_light hb hc hd (by simp)
    exact clip_light ha hb hc hd
  exact clip_light (fun i=>(MvPolynomial.degreeOf_C_mul_le ..).trans (ha i))
    (beam_labels he hb _ _) (beam_labels hf hc _ _) (beam_labels hg hd _ _)

theorem Beam.sizes (h:Beam D N q a b c d e f g) :
    Size 1 1 3 0 (liftY (chip q a b c d)) ∧ (∀ j,Size j 1 3 0 (liftY (clip a e f g))) ∧
    ∀ i j,Size j 1 3 0 (liftY (beamL a b c d e f g i)) := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := h.labels
  refine ⟨?_,clip_size ha he hf hg,fun i j=>?_⟩
  · unfold chip
    split
    · exact clip_size hb hc hd (by simp) _
    exact clip_size ha hb hc hd _
  exact clip_size (fun l=>(MvPolynomial.degreeOf_C_mul_le ..).trans (ha l))
    (beam_labels he hb _ _) (beam_labels hf hc _ _) (beam_labels hg hd _ _) _

end
section
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] {a b c d e f l : PairPoly k} {D N : Four k} {q : Bool}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
theorem Beam.slice (h:Beam D N q a b c d e f l)
    (hz : degreeOf 2 (liftY (chip q a b c d)) ≠ 0) :
    Slice D N (liftY (chip q a b c d)) (liftY (clip a e f l))
      (fun i=>liftY (beamL a b c d e f l i)) := by
  obtain ⟨hf,hm,hl⟩ := h.sizes
  refine ⟨h.hd,h.hn,h.hD,h.hN,hf,hm,hl,beam_diff a b c d e f l,h.edge,?_⟩
  intro i hi hj
  have hh := res_div (res_nonzero h.live.1 (h.cop i hi hj))
  exact ⟨fun h0=>hz (hh _ (dvd_refl _) (h0 ▸ dvd_zero _)),hh⟩

theorem Beam.head (h:Beam D N q a b c d e f l) (s t w:k) :
    ev ![s,t,0,w] (liftY (chip q a b c d)) = ev ![s,t] (if q then b else a) := by
  cases q <;> simp [chip,clip_eval]

end
end
end Aster71.Plane.Cubic.Grid.Needle
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin Cubic.Grid.Needle Pent
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mx" => MvPolynomial.X
local notation "ev" => MvPolynomial.eval
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
    {A B D : Form k} {ξ r:k} {α : Type} {Γ Δ : Finset k} {g : k → k[X]}
    {S T : k → k} {I : Finset α} {site value : α → k}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
theorem Firm.miss_beam (h : Firm Γ g S T I site value A B)
    (hA : degreeOf 1 A ≤ 6) (hB : degreeOf 1 B ≤ 6)
    (hD : drift ξ r B=mx 0*D)
    {q : Bool} {a b c d e f l : PairPoly k}
    (u : Beam D (drift ξ r A) q a b c d e f l) :
    (Γ.filter fun z=>(g z).eval ξ ≠ r).card ≤ 2*(2*194310)^2*851 := by
  let P := if q then b else a
  let R := res (chip q a b c d) (beamL a b c d e f l 1)
  have hp : P≠0 := u.high
  have hr : R≠0 := res_nonzero u.live.1 (u.cop 1 le_rfl (by decide))
  have hP : ∀i, degreeOf i P ≤ 1 := by
    unfold P
    split
    · exact u.labels.2.1
    exact u.labels.1
  let M := Γ.filter fun z => (g z).eval ξ ≠ r
  have hm : M⊆Γ := filter_subset ..
  let keep := fun z => ev ![S z,T z] P ≠ 0
  let good := fun z => ev ![S z,T z] R ≠ 0
  let U := M.filter keep
  let V := U.filter good
  have hu : U⊆M := filter_subset ..
  have hv : V⊆U := filter_subset ..
  have hm' := Subset.trans hu hm
  have hm'' := Subset.trans hv hm'
  have he₁ := label_width h (by decide : 1 ≤ 6) hA hB (Δ:=M.filter fun z=>¬keep z)
    (Subset.trans (filter_subset ..) hm) hp hP (fun _ hz=>not_not.mp (mem_filter.mp hz).2)
  have he₂ := label_width h (by decide : 1 ≤ 6) hA hB (Δ:=U.filter fun z=>¬good z)
    (Subset.trans (filter_subset ..) hm') hr (res_light u.lights.1 (u.lights.2 1))
    (fun _ hz=>not_not.mp (mem_filter.mp hz).2)
  have hf : V.card ≤ 2*(2*194310)^2*767 := by
    by_cases hg : V.Nonempty
    · obtain ⟨z₀,hz₀⟩ := hg
      let δ := fun z=>taylor ξ (g z)-C r
      have ht (z:k) (hz:z∈V) : (δ z).coeff 0 ≠ 0 := by
        rw [show δ z=taylor ξ (g z)-C r from rfl,coeff_sub,taylor_coeff_zero,coeff_C_zero]
        exact sub_ne_zero.mpr (mem_filter.mp (hu (hv hz))).2
      have hy (z:k) (hz:z∈V) : ev ![S z,T z,0,0] (liftY (chip q a b c d)) ≠ 0 := by
        rw [u.head]
        exact (mem_filter.mp (hv hz)).2
      have he (z:k) (hz:z∈V) := (u.edge (S z) (T z) 0 (δ z) (ht z hz)
        (vertical h hD z (hm'' hz))).1
      have hd : degreeOf 2 (liftY (chip q a b c d)) ≠ 0 := by
        intro hz
        apply hy z₀ hz₀
        rw [←Cubic.Grid.EulerFive.no_y hz _ _ ((δ z₀).coeff 0),he z₀ hz₀]
      exact (u.slice hd).bound (graph_chart h ξ r hm'') S T ht
        (fun z hz=>vertical h hD z (hm'' hz)) u.live.2 hy
        (fun z hz=>res_eval (show ev ![S z,T z] R ≠ 0 from (mem_filter.mp hz).2) (he z hz))
    simp [Finset.not_nonempty_iff_eq_empty.mp hg]
  have hu' : U.card + (M.filter fun z=>¬keep z).card = M.card :=
    card_filter_add_card_filter_not keep
  have hv' : V.card + (U.filter fun z=>¬good z).card = U.card :=
    card_filter_add_card_filter_not good
  change M.card ≤ _
  omega

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
open Polynomial Finset Koala29.Contact.Syl
open QuadTaylor.Singular.Fine.Arrow.Origin
open scoped Classical
variable {k : Type} [Field k] {A B : MvPolynomial (Fin 4) k}
    {F D Q : (Frozen k)[X]} {ξ r : k} {a b : Frozen k} {i w : ℕ}
    {σ τ : Frozen k →+* Frozen k}
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
def Slot (ξ r : k) (A : MvPolynomial (Fin 4) k) (i w : ℕ) (F : (Frozen k)[X]) :=
  ∀ n, F.coeff n = ((moved (Aster71.Plane.Cramer.incl k ξ) (Aster71.Plane.Cramer.incl k r) (polar k A)).coeff (n+w)).coeff i

def Forward (σ : Frozen k →+* Frozen k) :=
  (∀x,σ (Aster71.Plane.Cramer.incl k x)=Aster71.Plane.Cramer.incl k x) ∧
    ∀P : MvPolynomial (Fin 4) k, (polar k P).map (mapRingHom σ) = polar k (nudge k P)

theorem Slot.slide (hh : Slot ξ r A i w F) (ha : MvPolynomial.degreeOf 2 A ≤ 1)
    {u:k} (hσ : Forward σ) (hτ : Slides τ (-u)) :
    F.map τ = chord F (F.map σ) (Aster71.Plane.Cramer.incl k u) := by
  ext n
  simp only [chord,coeff_add,coeff_C_mul,coeff_sub,coeff_map,hh n]
  let «Y» := moved (Aster71.Plane.Cramer.incl k ξ) (Aster71.Plane.Cramer.incl k r) (polar k A)
  have ht : «Y».map (mapRingHom τ) = «Y» + C (C (Aster71.Plane.Cramer.incl k u))*(«Y».map (mapRingHom σ)-«Y») := by
    unfold «Y»
    rw [←Directions.moved_map τ (hτ.1 _) (hτ.1 _),←Directions.moved_map σ (hσ.1 _) (hσ.1 _),
      hτ.2,hσ.2,slide_affine _ _ ha,drift,map_neg,map_neg,map_neg,
      map_sub,map_mul,map_neg,moved_cast,taylor_C,map_sub]
    ring
  have hx := congrArg (fun P : (Frozen k)[X][X] => (P.coeff (n+w)).coeff i) ht
  simp only [coeff_add,coeff_C_mul,coeff_sub,coeff_map] at hx
  change ((«Y».coeff (n+w)).map τ).coeff i = («Y».coeff (n+w)).coeff i + Aster71.Plane.Cramer.incl k u *
    (((«Y».coeff (n+w)).map σ).coeff i-(«Y».coeff (n+w)).coeff i) at hx
  rw [coeff_map,coeff_map] at hx
  exact hx

theorem slot_coprime [Infinite k] [CharP k 2130706433]
    (hσ : Forward σ) (hf : Slot ξ r A 0 (w+1) F) (hd : Slot ξ r B 1 w D)
    (ha : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hD : C a*D.map σ=C b*D) (hF : C a*F.map σ-C b*F=«X»*Q)
    (h₀ : F.eval 0≠0) (h₁ : D.eval 0=F.eval 0) (h₂ : Q.eval 0≠0)
    (hq : IsCoprime Q (derivative Q))
    (j : ℕ) (hj : j ≤ 132162) :
    IsCoprime F (signal F D (j:Frozen k)) := by
  refine signal_coprime (Aster71.Plane.Cramer.incl k) ?_ hD hF h₀ h₁ h₂ ?_ hq
  · intro u
    obtain ⟨τ,hτ,hτ'⟩ := slide_lift (-u)
    exact ⟨τ,hf.slide ha hσ ⟨hτ,hτ'⟩,hd.slide hb hσ ⟨hτ,hτ'⟩,_root_.map_natCast _ _⟩
  · rw [←Nat.cast_succ]
    intro hz
    have := Nat.le_of_dvd (Nat.succ_pos j) ((CharP.cast_eq_zero_iff _ 2130706433 _).mp hz)
    omega

end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Needle
open Polynomial Finset Cramer Cramer.Tensor QuadTaylor.Euler.Simple
open scoped Classical
variable {k : Type} [Field k] {a b c d e f l : PairPoly k} {q : Bool}
local notation "φ" => algebraMap (Salt k) (Frozen k)
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
theorem clip_map (a b c d:PairPoly k) :
    (clip a b c d).map φ =
      C (φ a)+C (φ b)*«X»+C (φ c)*«X»^2+C (φ d)*«X»^3 := by
  simp [clip,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow]

theorem tune (ha : q=true → a=0) (j:ℕ) :
    let F := (chip q a b c d).map φ
    let D := (chip q a e f l).map φ
    (beamL a b c d e f l j).map φ =
      «X»^(if q then 1 else 0) *
        (signal F D (j:Frozen k) + (-C (if q then 4 else 3))*F) := by
  cases q
  · simp only [chip,Bool.false_eq_true,if_false,beamL,clip_map,map_sub,map_mul,signal,
      derivative_add,derivative_C,derivative_C_mul,derivative_X,derivative_X_pow]
    norm_num [map_ofNat]
    ring
  · rw [ha rfl]
    simp only [chip,if_true,beamL,clip_map,map_sub,map_mul,map_zero,signal,
      derivative_add,derivative_C,derivative_C_mul,derivative_X,derivative_X_pow]
    norm_num [map_ofNat]
    ring

theorem tune_coprime (ha : q=true → a=0) (j:ℕ)
    (h₀ : ((chip q a b c d).map φ).eval 0≠0)
    (hc : IsCoprime ((chip q a b c d).map φ)
      (signal ((chip q a b c d).map φ) ((chip q a e f l).map φ) (j:Frozen k))) :
    IsCoprime ((chip q a b c d).map φ) ((beamL a b c d e f l j).map φ) := by
  rw [tune ha j]
  refine IsCoprime.mul_right (IsCoprime.pow_right ?_) (hc.add_mul_right_right _)
  apply IsRelPrime.isCoprime
  apply IsRelPrime.symm
  apply prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
  intro hx
  exact h₀ (by rw [←coeff_zero_eq_eval_zero]; exact X_dvd_iff.mp hx)

end Aster71.Plane.Cubic.Grid.Needle
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple Origin Cubic.Grid.Needle Pent
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mx" => MvPolynomial.X
local notation "mc" => MvPolynomial.C
variable {k : Type} [Field k] {A B D : Form k} {ξ r:k} {α : Type} {Γ Δ : Finset k}
    {g : k → k[X]} {S T : k → k} {I : Finset α} {site value : α → k}
    {w : ℕ} {a b c d e f l : PairPoly k} {F M : (Frozen k)[X]}
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
private theorem chip_read {i v:ℕ} {q:Bool}
    (hs : Tensor.Slot ξ r A i (v + if q then 1 else 0) F)
    (hp : ∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) i j =
      (if j=v then a else 0)+(if j=v+1 then b else 0)+
      (if j=v+2 then c else 0)+(if j=v+3 then d else 0)) :
    F = (chip q a b c d).map (algebraMap (Salt k) (Frozen k)) := by
  ext n
  rw [hs n,drift_pick,hp,coeff_map]
  congr 1
  cases q <;> simp only [chip,Bool.false_eq_true,if_true,if_false,clip_coeff]
  · simp [add_comm n]
  · simp [show n+(v+1)≠v by omega,show n+(v+1)=v+1 ↔ n=0 by omega,
      show n+(v+1)=v+2 ↔ n=1 by omega,show n+(v+1)=v+3 ↔ n=2 by omega]

theorem signal_rows (hA : degreeOf 1 A ≤ 6) (hB : degreeOf 1 B ≤ 5)
    (ht : mc («X»-C ξ)^(w+2) ∣ tube ξ r (law A B)) (hw : 2≤w) :
    let a := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 3
    let b := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 4
    let c := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 5
    let d := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 6
    let e := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) 1 3
    let f := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) 1 4
    let l := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) 1 5
    (3≤w → a=0) ∧
    (∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 j=(if j=3 then a else 0)+(if j=4 then b else 0)+
      (if j=5 then c else 0)+(if j=6 then d else 0)) ∧
    (∀j,Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) 1 j=(if j=2 then a else 0)+(if j=3 then e else 0)+
      (if j=4 then f else 0)+(if j=5 then l else 0)) := by
  obtain ⟨ha,hb,he⟩ := origin_coeffs ht
  have hn : degreeOf 1 (drift ξ r A) ≤ 6 := (drift_degree ..).trans hA
  have hv : degreeOf 1 (drift ξ r B) ≤ 5 := (drift_degree ..).trans hB
  refine ⟨fun h=>ha 3 (by omega),?_,?_⟩
  · intro i
    by_cases hm : i<3
    · rw [ha _ (by omega)]
      simp [show i≠3 by omega,show i≠4 by omega,show i≠5 by omega,show i≠6 by omega]
    by_cases hi : 6 < i
    · rw [pick_above 0 i (by omega)]
      simp [show i≠3 by omega,show i≠4 by omega,show i≠5 by omega,show i≠6 by omega]
    have : i ≤ 6 := by omega
    have : 3 ≤ i := by omega
    interval_cases i <;> simp
  · intro i
    by_cases hi : 5 < i
    · rw [pick_above 1 i (by omega)]
      simp [show i≠2 by omega,show i≠3 by omega,show i≠4 by omega,show i≠5 by omega]
    by_cases hl : i<2
    · rw [he i (by omega),ha _ (by omega)]
      simp [show i≠2 by omega,show i≠3 by omega,show i≠4 by omega,show i≠5 by omega]
    have : i ≤ 5 := by omega
    have : 2 ≤ i := by omega
    interval_cases i <;> simp [he 2 (by omega)]

theorem Firm.miss_signal [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hA : degreeOf 1 A ≤ 6) (hB : degreeOf 1 B ≤ 5)
    (ht : mc («X»-C ξ)^(w+2) ∣ tube ξ r (law A B)) (hw : 2≤w) (hw' : w≤3)
    (hz : ∀ j,Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) 0 j=0)
    (hf : Tensor.Slot ξ r A 0 (w+1) F) (hm : Tensor.Slot ξ r B 1 w M)
    (ht₀ : F.eval 0≠0)
    (hc : ∀ j:ℕ,j≤132162 → IsCoprime F (Tensor.signal F M (j:Frozen k))) :
    (Γ.filter fun z=>(g z).eval ξ ≠ r).card ≤ 2*(2*194310)^2*851 := by
  let a := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 3
  let b := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 4
  let c := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 5
  let d := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 6
  let e := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) 1 3
  let f := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) 1 4
  let l := Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r B) 1 5
  let q := decide (3≤w)
  obtain ⟨ha,hn,hb⟩ := signal_rows hA hB ht hw
  have hwq : w=2+(if q then 1 else 0) := by unfold q;split <;> rename_i hv <;> simp only [decide_eq_true_eq] at hv <;> omega
  have hwq' : w+1=3+(if q then 1 else 0) := by omega
  have h₀ := chip_read (q:=q) (v:=3) (i:=0) (hwq' ▸ hf) hn
  have h₁ := chip_read (q:=q) (v:=2) (i:=1) (hwq ▸ hm) hb
  have hq : q=true → a=0 := fun hh=>ha (of_decide_eq_true hh)
  rw [h₀] at ht₀ hc
  rw [h₁] at hc
  obtain ⟨D,hD,hd,hdeg,hp⟩ := Cubic.Fuss.remove_t (narrow_drift ξ r h.den.2) hz
  apply h.miss_beam hA (by omega) hD (q:=q) (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (f:=f) (l:=l)
  refine ⟨hd,narrow_drift ξ r h.num.2,(hdeg 1).trans ((drift_degree ..).trans hB),
    (drift_degree ..).trans hA,fun i=>(hp 0 i).trans (hb i),hn,hq,?_,
    fun j _ hj=>tune_coprime hq j ht₀ (hc j hj)⟩
  intro hzero
  apply ht₀
  split at hzero
  · next hq' => simp [chip,hq',clip,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      show Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 4=0 from hzero]
  · next hq' => simp [chip,hq',clip,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      show Aster71.Plane.QuadTaylor.Euler.Simple.pick (drift ξ r A) 0 3=0 from hzero]

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
open Polynomial Finset Koala29.Contact.Syl
open QuadTaylor.Singular.Fine.Arrow.Origin
open scoped Classical
section
variable {k K : Type} [Field k] [Field K] {A B : MvPolynomial (Fin 4) k}
    {F M U V Q : (Frozen k)[X]} {ξ r : k} {a b : Frozen k} {i w : ℕ}
    {σ : Frozen k →+* Frozen k} {P : (Frozen k)[X][X]}
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
private theorem zero_product (f g : (Polynomial K)) : (f*g).coeff 0=f.coeff 0*g.coeff 0 := by
  rw [coeff_zero_eq_eval_zero,eval_mul,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]

private theorem first_product (f g : (Polynomial K)) :
    (f*g).coeff 1=f.coeff 0*g.coeff 1+f.coeff 1*g.coeff 0 := by
  rw [coeff_mul,show antidiagonal 1=({(0,1),(1,0)}:Finset (ℕ×ℕ)) by decide]
  simp

private theorem first_simple {R : (Polynomial K)} {a : K}
    (hr : R≠0) (h : R.rootMultiplicity a=1) :
    R.eval a=0 ∧ (taylor a R).coeff 1≠0 := by
  have h₁ := pow_rootMultiplicity_dvd R a
  rw [h,pow_one] at h₁
  have ht : R.eval a=0 := dvd_iff_isRoot.mp h₁
  refine ⟨ht,fun hx => ?_⟩
  have hh : «X»^2 ∣ taylor a R := by
    refine X_pow_dvd_iff.mpr (fun i hi => ?_)
    interval_cases i
    · rwa [taylor_coeff_zero]
    exact hx
  rw [xd_taylor,←le_rootMultiplicity_iff hr,h] at hh
  omega

def initial (ξ r:k) (P : (Frozen k)[X][X]) :=
  fiber (moved (Aster71.Plane.Cramer.incl k ξ) (Aster71.Plane.Cramer.incl k r) P)

def swing (σ : Frozen k →+* Frozen k) (U : (Frozen k)[X]) (P : (Frozen k)[X][X]) :=
  C U*P.map (mapRingHom σ)-C (U.map σ)*P

theorem slot_numerator (hh : initial ξ r (polar k A)=«X»^w*F) : Slot ξ r A 0 w F := by
  intro n
  unfold initial at hh
  rw [←fiber_coeff,hh,coeff_X_pow_mul]

theorem slot_denominator (hB : polar k B=C V*P) (hv : V≠0)
    (h : V.rootMultiplicity (Aster71.Plane.Cramer.incl k ξ)=1)
    (hh : initial ξ r P=«X»^w*M) (hn : M.eval 0≠0) :
    (∀ j,((moved (Aster71.Plane.Cramer.incl k ξ) (Aster71.Plane.Cramer.incl k r) (polar k B)).coeff j).coeff 0=0) ∧
    ∃ D : (Frozen k)[X], Slot ξ r B 1 w D ∧ D.eval 0≠0 := by
  obtain ⟨he,hl⟩ := first_simple hv h
  refine ⟨fun j=>?_,C ((taylor (Aster71.Plane.Cramer.incl k ξ) V).coeff 1)*M,fun n=>?_,?_⟩
  · rw [hB,map_mul,moved_cast,coeff_C_mul,coeff_zero_eq_eval_zero,eval_mul,←coeff_zero_eq_eval_zero,
      taylor_coeff_zero,he,zero_mul]
  · have hs := congrArg (fun R : (Frozen k)[X]=>R.coeff (n+w)) hh
    simp only [initial,fiber_coeff,coeff_X_pow_mul] at hs
    rw [hB,map_mul,moved_cast,coeff_C_mul,coeff_C_mul,first_product,taylor_coeff_zero,he,
      zero_mul,zero_add,hs]
  rw [eval_mul,eval_C]
  exact mul_ne_zero hl hn

theorem slot_swing (hσ : Forward σ) (hf : Slot ξ r A 0 (w+1) F)
    (hh : initial ξ r (swing σ U (polar k A))=«X»^(w+2)*Q) :
    C (U.eval (Aster71.Plane.Cramer.incl k ξ))*F.map σ-C ((U.map σ).eval (Aster71.Plane.Cramer.incl k ξ))*F = «X»*Q := by
  ext n
  have hx := congrArg (fun R : (Frozen k)[X]=>R.coeff (n+(w+1))) hh
  rw [show «X»^(w+2)*Q=«X»^(w+1)*(«X»*Q) by ring] at hx
  simp only [initial,swing,map_sub,map_mul,moved_cast,Directions.moved_map σ (hσ.1 _) (hσ.1 _),
    fiber_coeff,coeff_sub,coeff_C_mul,zero_product,coeff_X_pow_mul,coeff_map] at hx
  rw [coeff_sub,coeff_C_mul,coeff_C_mul,coeff_map,hf n]
  simpa [←taylor_coeff_zero] using hx

theorem slot_collinear (hσ : Forward σ) (hd : Slot ξ r B 1 w M)
    (hz : ∀ j,((moved (Aster71.Plane.Cramer.incl k ξ) (Aster71.Plane.Cramer.incl k r) (polar k B)).coeff j).coeff 0=0)
    (he : swing σ U (polar k B)=0) :
    C (U.eval (Aster71.Plane.Cramer.incl k ξ))*M.map σ=C ((U.map σ).eval (Aster71.Plane.Cramer.incl k ξ))*M := by
  ext n
  have hx := congrArg (fun R : (Frozen k)[X][X] =>
    ((moved (Aster71.Plane.Cramer.incl k ξ) (Aster71.Plane.Cramer.incl k r) R).coeff (n+w)).coeff 1) (sub_eq_zero.mp he)
  simp only [map_mul,moved_cast,Directions.moved_map σ (hσ.1 _) (hσ.1 _),
    coeff_C_mul,first_product,taylor_coeff_zero,coeff_map,hz] at hx
  rw [coeff_C_mul,coeff_C_mul,coeff_map,hd n]
  simpa [hz] using hx

end
section
variable {k K : Type} [Field k] [Field K]
set_option maxHeartbeats 1700000
set_option maxRecDepth 19000
def NeedleSite (P «Z» : (Polynomial K)[X]) (V : (Polynomial K)) (a b : K) (u : ℕ) :=
  ∃ w : ℕ, 2≤w ∧ w≤3 ∧ u=w+2 ∧ V.rootMultiplicity a=1 ∧
    ∃ D Q : (Polynomial K), fiber (moved a b P)=«X»^w*D ∧ D.eval 0≠0 ∧
      fiber (moved a b «Z»)=«X»^(w+2)*Q ∧ Q.eval 0≠0 ∧ IsCoprime Q Q.derivative

theorem no_swing {P₀ : k[X][X]} {U : (Frozen k)[X]} {F : k[X]}
    {σ : Frozen k →+* Frozen k} (hσ : Forward σ) :
    swing σ U (C (F.map (Aster71.Plane.Cramer.incl k)*U)*fixedPlane k P₀)=0 := by
  have hv : (mapRingHom σ) (F.map (Aster71.Plane.Cramer.incl k)*U)=F.map (Aster71.Plane.Cramer.incl k)*U.map σ := by
    change (F.map (Aster71.Plane.Cramer.incl k)*U).map σ=_
    rw [Polynomial.map_mul,fixed_map hσ.1]
  rw [swing,Polynomial.map_mul,map_C,hv,fixed_plane_map hσ.1,map_mul,map_mul]
  ring

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Koala29.Contact.Syl Euler.Simple Origin
open MvPolynomial (degreeOf)
open scoped Classical
local notation "mc" => MvPolynomial.C
variable {k : Type} [Field k] [Infinite k] [CharP k 2130706433]
    {A B : Form k} {ξ r:k} {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {P₀ : k[X][X]} {U : (Frozen k)[X]} {F : k[X]}
    {σ : Frozen k →+* Frozen k} {u : ℕ}
set_option maxHeartbeats 1700000
set_option maxRecDepth 19000
theorem Firm.miss_swing (h : Firm Γ g S T I site value A B)
    (hA : degreeOf 1 A ≤ 6) (hB : degreeOf 1 B ≤ 5)
    (hb : polar k B=C (F.map (Aster71.Plane.Cramer.incl k)*U)*Tensor.fixedPlane k P₀)
    (hv : F.map (Aster71.Plane.Cramer.incl k)*U≠0) (hσ : Tensor.Forward σ)
    (ht : mc («X»-C ξ)^u ∣ tube ξ r (law A B))
    (hs : Tensor.NeedleSite (Tensor.fixedPlane k P₀) (Tensor.swing σ U (polar k A))
      (F.map (Aster71.Plane.Cramer.incl k)*U) (Aster71.Plane.Cramer.incl k ξ) (Aster71.Plane.Cramer.incl k r) u) :
    (Γ.filter fun z=>(g z).eval ξ ≠ r).card ≤ 2*(2*194310)^2*851 := by
  obtain ⟨w,hw,hw',rfl,ht₁,D,Q,hd,hd₀,hq,hq₀,hc⟩ := hs
  obtain ⟨hz,M,hm,hm₀⟩ := Tensor.slot_denominator (ξ:=ξ) (r:=r) hb hv ht₁ hd hd₀
  have ha := (center_contact_pow ht).1
  rw [show w+2-1=w+1 by omega] at ha
  obtain ⟨J,hj⟩ := ordinary_fiber ha
  have hf := Tensor.slot_numerator (ξ:=ξ) (r:=r) (A:=A) hj
  have hh : M.eval 0=J.eval 0 := by
    rw [←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,hm 0,hf 0,zero_add,zero_add,
      drift_pick,drift_pick,(origin_coeffs ht).2.2 w (by omega)]
  have hj₀ : J.eval 0≠0 := hh ▸ hm₀
  refine h.miss_signal hA hB ht hw hw' ?_ hf hm hj₀
    (Tensor.slot_coprime hσ hf hm h.num.2.1 h.den.2.1
      (Tensor.slot_collinear hσ hm hz (by rw [hb]; exact Tensor.no_swing hσ))
      (Tensor.slot_swing hσ hf hq) hj₀ hh hq₀ hc)
  intro j
  apply IsFractionRing.injective (Salt k) (Frozen k)
  rw [←drift_pick,hz,map_zero]

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
section
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K:Type} [Field K] {P L M A B D:(Polynomial K)[X]} {U V W G:(Polynomial K)} {a b:K} {v N z:ℕ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 18500
def fanCross (L M : (Polynomial K)[X]) := L.coeff 1*M.coeff 0-L.coeff 0*M.coeff 1

private theorem linear_form (h:L.natDegree≤1) : L=C (L.coeff 0)+C (L.coeff 1)*«X» := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' L (show L.natDegree<2 by omega)]
  simp [sum_range_succ]

theorem fan_identity (hl:L.natDegree≤1) (hm:M.natDegree≤1) :
    derivative L*M-L*derivative M=C (fanCross L M) := by
  have h₁ := linear_form hl
  have h₂ := linear_form hm
  conv_lhs => rw [h₁,h₂]
  simp only [map_add,derivative_C,derivative_C_mul,derivative_X,fanCross,map_sub,map_mul]
  ring

theorem fan_divide (hp:P.IsPrimitive) (hu:U≠0)
    (hl:L.natDegree≤1) (hm:M.natDegree≤1)
    (hL : C U*B-C V*A=P*L) (hM : C U*D-C W*A=P*M) :
    U∣fanCross L M := by
  have ht : C U∣P^2*C (fanCross L M) := by
    rw [←fan_identity hl hm,show P^2*(derivative L*M-L*derivative M)=
      derivative (P*L)*(P*M)-(P*L)*derivative (P*M) by rw [derivative_mul,derivative_mul];ring,
      ←hL,←hM,map_sub,map_sub,derivative_C_mul,derivative_C_mul,derivative_C_mul,derivative_C_mul]
    refine ⟨C U*(derivative B*D-B*derivative D)-
      C V*(derivative A*D-A*derivative D)-C W*(derivative B*A-B*derivative A),by ring⟩
  have hv := (prim_relConst hp hu).symm.pow_right.dvd_of_dvd_mul_left ht
  simpa using (C_dvd_iff_dvd_coeff ..).mp hv 0

theorem fan_shift (hl:L.natDegree≤1) (hm:M.natDegree≤1) (a b:K) :
    fanCross (moved a b L) (moved a b M)= taylor a (fanCross L M) := by
  apply C_injective
  rw [←moved_cast a b,←fan_identity hl hm,map_sub,map_mul,map_mul,
    ←derivative_moved,←derivative_moved]
  exact (fan_identity (by rw [moved_natDegree];exact hl)
    (by rw [moved_natDegree];exact hm)).symm

theorem fan_local (hl:L.natDegree≤1) (hm:M.natDegree≤1)
    (hL:Koala29.Contact.Syl.ordinary (moved a b L) v) (hM:Koala29.Contact.Syl.ordinary (moved a b M) v)
    (h : fanCross L M = G*U) (hg:G.eval a≠0) :
    («X»-C a)^(2*v-1)∣U := by
  have ht : «X»^(2*v-1)∣fanCross (moved a b L) (moved a b M) := by
    unfold fanCross
    exact dvd_sub (dvd_trans (by rw [←pow_add];exact pow_dvd_pow _ (by omega))
      (mul_dvd_mul (hL 1) (hM 0)))
      (dvd_trans (by rw [←pow_add];exact pow_dvd_pow _ (by omega)) (mul_dvd_mul (hL 0) (hM 1)))
  rw [fan_shift hl hm,h,taylor_mul] at ht
  rw [←xd_taylor]
  exact prime_X.pow_dvd_of_dvd_mul_left _ (by rw [X_dvd_iff,taylor_coeff_zero];exact hg) ht

theorem fan_height (hl:weighted L N (1*N+z)) (hm:weighted M N (1*N+z)) :
    (fanCross L M).natDegree ≤ N+2*z := by
  have h (P:(Polynomial K)[X]) (hP:weighted P N (1*N+z)) :
      (P.coeff 1).natDegree≤z ∧ (P.coeff 0).natDegree≤N+z := by
    constructor
    · by_cases hz:P.coeff 1=0
      · simp [hz]
      have := hP 1 hz
      omega
    by_cases hz:P.coeff 0=0
    · simp [hz]
    have := hP 0 hz
    omega
  obtain ⟨h₁,h₂⟩ := h L hl
  obtain ⟨h₃,h₄⟩ := h M hm
  exact (natDegree_sub_le ..).trans (max_le (natDegree_mul_le.trans (by omega))
    (natDegree_mul_le.trans (by omega)))

end
section
open Polynomial Finset
open QuadTaylor.Singular.Fine.Arrow QuadTaylor.Singular.Fine.Arrow.Origin
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B : MvPolynomial (Fin 4) k} {P L M J W : (Polynomial K)[X]} {q:(Polynomial K)} {e:ℕ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 23000
def spanQuad (a b : K) (P Q R S : (Polynomial K)[X]) :=
  C (C ((1-a)*(1-b)))*P+C (C (a*(1-b)))*Q+C (C ((1-a)*b))*R+C (C (a*b))*S

def planeAt (ι:k→+*K) (s t:K) : MvPolynomial (Fin 4) k→+* (Polynomial K)[X] :=
  MvPolynomial.eval₂Hom (C.comp (C.comp ι)) ![C «X»,«X»,C (C s),C (C t)]

theorem span_plane (ι:k→+*K) (s t u v:K)
    (hA : MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1) :
    planeAt ι u v A=
      spanQuad (u-s) (v-t) (planeAt ι s t A) (planeAt ι (s+1) t A)
        (planeAt ι s (t+1) A) (planeAt ι (s+1) (t+1) A) := by
  rw [MvPolynomial.as_sum A]
  simp only [spanQuad,map_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun m hm=>?_
  have h₁ := (MvPolynomial.monomial_le_degreeOf 2 hm).trans hA.1
  have h₂ := (MvPolynomial.monomial_le_degreeOf 3 hm).trans hA.2
  rcases (by omega : m 2=0 ∨ m 2=1) with h|h <;>
    rcases (by omega : m 3=0 ∨ m 3=1) with j|j <;>
    simp [planeAt,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four,h,j] <;> ring

def pane (A:MvPolynomial (Fin 4) k) (s t:k) : k[X][X] := planeAt (RingHom.id k) s t A

theorem place_plane (A:MvPolynomial (Fin 4) k) (s t:k) :
    fixedPlane k (pane A s t)=planeAt (Aster71.Plane.Cramer.incl k) (Aster71.Plane.Cramer.incl k s) (Aster71.Plane.Cramer.incl k t) A := by
  suffices (mapRingHom (mapRingHom (Aster71.Plane.Cramer.incl k))).comp (planeAt (RingHom.id k) s t)=
      planeAt (Aster71.Plane.Cramer.incl k) (Aster71.Plane.Cramer.incl k s) (Aster71.Plane.Cramer.incl k t) from DFunLike.congr_fun this A
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [planeAt]
  fin_cases i <;>simp [planeAt]

def atS (k:Type) [Field k] : Frozen k := algebraMap (Salt k) (Frozen k) (MvPolynomial.X 0)
def atT (k:Type) [Field k] : Frozen k := algebraMap (Salt k) (Frozen k) (MvPolynomial.X 1)

theorem pane_full (hA : MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1) :
    polar k A = spanQuad (atS k) (atT k) (fixedPlane k (pane A 0 0))
      (fixedPlane k (pane A 1 0)) (fixedPlane k (pane A 0 1)) (fixedPlane k (pane A 1 1)) := by
  simp only [place_plane,map_zero,map_one]
  change planeAt (Aster71.Plane.Cramer.incl k) (atS k) (atT k) A=_
  simpa only [sub_zero,zero_add] using span_plane (Aster71.Plane.Cramer.incl k) 0 0 (atS k) (atT k) hA

theorem pane_s (A:MvPolynomial (Fin 4) k) (s t:Frozen k) :
    planeAt (Aster71.Plane.Cramer.incl k) s t (nudge k A)=planeAt (Aster71.Plane.Cramer.incl k) (s+1) t A := by
  suffices (planeAt (Aster71.Plane.Cramer.incl k) s t).comp (nudge k)=planeAt (Aster71.Plane.Cramer.incl k) (s+1) t from DFunLike.congr_fun this A
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [planeAt,nudge]
  fin_cases i <;>simp [planeAt,nudge]

theorem pane_t (A:MvPolynomial (Fin 4) k) (s t:Frozen k) :
    planeAt (Aster71.Plane.Cramer.incl k) s t (nudgeT k A)=planeAt (Aster71.Plane.Cramer.incl k) s (t+1) A := by
  suffices (planeAt (Aster71.Plane.Cramer.incl k) s t).comp (nudgeT k)=planeAt (Aster71.Plane.Cramer.incl k) s (t+1) from DFunLike.congr_fun this A
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [planeAt,nudgeT,nudge,flip_const]
  fin_cases i <;>simp [planeAt,nudgeT,nudge,flip_var,switchIndex,Equiv.swap_apply_def]

theorem pane_shift (s t:k) (hA : MvPolynomial.degreeOf 2 A≤1 ∧ MvPolynomial.degreeOf 3 A≤1) :
    fixedPlane k (pane A s t)=spanQuad (Aster71.Plane.Cramer.incl k s-atS k) (Aster71.Plane.Cramer.incl k t-atT k)
      (polar k A) (polar k (nudge k A)) (polar k (nudgeT k A)) (polar k (nudgeT k (nudge k A))) := by
  rw [place_plane,span_plane (Aster71.Plane.Cramer.incl k) (atS k) (atT k) _ _ hA]
  change _=spanQuad _ _ _ (planeAt (Aster71.Plane.Cramer.incl k) (atS k) (atT k) (nudge k A))
    (planeAt (Aster71.Plane.Cramer.incl k) (atS k) (atT k) (nudgeT k A))
    (planeAt (Aster71.Plane.Cramer.incl k) (atS k) (atT k) (nudgeT k (nudge k A)))
  rw [pane_s,pane_t,pane_t,pane_s]
  rfl

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor.Segre
section
open Polynomial Finset QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {A B:Four k}
local notation "Fk" => RatFunc k
local notation "d" => MvPolynomial.pderiv
set_option maxHeartbeats 300000
set_option maxRecDepth 23000
def corners {R:Type} [CommRing R] (a b c e:R) : Row R := ![a,b-a,c-a,e-b-c+a]
def plain (A:Four k) := corners (pane A 0 0) (pane A 1 0) (pane A 0 1) (pane A 1 1)
def flat (A:Four k) : Row (Frozen k)[X][X] := fun i=> fixedPlane k (plain A i)

def flatten (k:Type) [Field k] : Plane (RatFunc k) →+* (RatFunc k)[X] :=
  MvPolynomial.eval₂Hom C ![«X»,0,0,0]

theorem flatten_pinned (A:Four k) (s t:k) :
    flatten k (pinned s t A)=(pane A s t).map (algebraMap k[X] Fk) := by
  suffices (flatten k).comp (pinned s t)=(mapRingHom (algebraMap k[X] Fk)).comp
      (planeAt (RingHom.id k) s t) from DFunLike.congr_fun this A
  refine MvPolynomial.ringHom_ext (fun a=>?_) (fun i=>?_)
  · simp [flatten,pinned,planeAt]
  fin_cases i <;>simp [flatten,pinned,planeAt]

theorem flatten_line (A:Four k) (i:Fin 4) :
    flatten k (line A i)=(plain A i).map (algebraMap k[X] Fk) := by
  fin_cases i <;> simp [line,plain,corners,flatten_pinned]






end
section
open Polynomial Finset QuadTaylor.Euler.Simple Cubic.Grid.Arc Polynomial.Bivariate
section
open MvPolynomial (pderiv pderiv_mul pderiv_X)
open scoped Classical
variable {k:Type} [Field k] {A B:Four k}
local notation "d" => MvPolynomial.pderiv
set_option maxHeartbeats 1900000
set_option maxRecDepth 22000
theorem pin_x (A:Four k) (s t:k) :
    wheel 1 0 (fixedPlane k (pane A s t))=fixedPlane k (pane (d 0 A) s t) := by
  rw [place_plane,place_plane]
  induction A using MvPolynomial.induction_on with
  | C c => simp [planeAt,wheel_C]
  | add P Q hp hq => rw [map_add,wheel_add,hp,hq,map_add,map_add]
  | mul_X P i hp =>
    have hx : wheel 1 0 (planeAt (Aster71.Plane.Cramer.incl k) (Aster71.Plane.Cramer.incl k s) (Aster71.Plane.Cramer.incl k t) (MvPolynomial.X i))=
        planeAt (Aster71.Plane.Cramer.incl k) (Aster71.Plane.Cramer.incl k s) (Aster71.Plane.Cramer.incl k t) (d 0 (MvPolynomial.X i)) := by
      fin_cases i <;>simp [planeAt,wheel_C,wheel_X,pderiv_X,Pi.single_apply]
    rw [map_mul,wheel_mul,hx,hp,pderiv_mul,map_add,map_mul,map_mul]

theorem pin_y (A:Four k) (s t:k) :
    derivative (fixedPlane k (pane A s t))=fixedPlane k (pane (d 1 A) s t) := by
  rw [place_plane,place_plane]
  induction A using MvPolynomial.induction_on with
  | C c => simp [planeAt]
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X P i hp =>
    have hx : derivative (planeAt (Aster71.Plane.Cramer.incl k) (Aster71.Plane.Cramer.incl k s) (Aster71.Plane.Cramer.incl k t) (MvPolynomial.X i))=
        planeAt (Aster71.Plane.Cramer.incl k) (Aster71.Plane.Cramer.incl k s) (Aster71.Plane.Cramer.incl k t) (d 1 (MvPolynomial.X i)) := by
      fin_cases i <;>simp [planeAt,pderiv_X,Pi.single_apply]
    rw [map_mul,derivative_mul,hx,hp,pderiv_mul,map_add,map_mul,map_mul]

theorem flat_x (A:Four k) (i:Fin 4) :
    wheel 1 0 (flat A i)=flat (d 0 A) i := by
  have h (P Q:(Frozen k)[X][X]) : wheel 1 0 (P-Q)=wheel 1 0 P-wheel 1 0 Q := by
    simp [wheel]
  have hpin := pin_x A
  unfold fixedPlane at hpin
  fin_cases i <;>
    simp [flat,plain,corners,fixedPlane,Polynomial.map_sub,Polynomial.map_add,
      Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,h,wheel_add,hpin]

theorem flat_y (A:Four k) (i:Fin 4) :
    derivative (flat A i)=flat (d 1 A) i := by
  have hpin := pin_y A
  unfold fixedPlane at hpin
  fin_cases i <;>
    simp [flat,plain,corners,fixedPlane,Polynomial.map_sub,Polynomial.map_add,
      Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_one,map_sub,map_add,hpin]

end
section
open MvPolynomial (pderiv)
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0


def pin (k:Type) [Field k] : RatFunc k →+* RatFunc (Frozen k) :=
  IsFractionRing.lift (show Function.Injective ((algebraMap (Frozen k)[X] (RatFunc (Frozen k))).comp
    (mapRingHom (Aster71.Plane.Cramer.incl k))) from (RatFunc.algebraMap_injective (Frozen k)).comp
      (Polynomial.map_injective _ (Aster71.Plane.Cramer.incl k).injective))

def send (k:Type) [Field k] : (Frozen k)[X][X]→+*(RatFunc (Frozen k))[X] :=
  mapRingHom (algebraMap (Frozen k)[X] (RatFunc (Frozen k)))

theorem pin_map (P:k[X]) : pin k (algebraMap k[X] (RatFunc k) P)=ι (P.map (Aster71.Plane.Cramer.incl k)) := by
  unfold pin
  rw [IsFractionRing.lift_algebraMap]
  rfl

theorem send_i : Function.Injective (send k) :=
  Polynomial.map_injective _ (RatFunc.algebraMap_injective (Frozen k))

theorem slit_flat (A:Four k) :
    slit (C.comp (pin k)) Polynomial.X A=fun i=> send k (flat A i) := by
  have hb : atV (C.comp (pin k)) Polynomial.X 0 =
      (mapRingHom (pin k)).comp (flatten k) := by
    refine MvPolynomial.ringHom_ext (fun c=>?_) (fun i=>?_)
    · simp [flatten,atV]
    fin_cases i <;> simp [flatten,atV]
  funext i
  simp only [slit,hb,RingHom.comp_apply,flatten_line,flat,send,fixedPlane]
  change ((plain A i).map (algebraMap k[X] (RatFunc k))).map (pin k)=((plain A i).map (mapRingHom (Aster71.Plane.Cramer.incl k))).map ι
  rw [Polynomial.map_map,Polynomial.map_map]
  congr 1
  apply RingHom.ext
  exact pin_map

def push (q:Frame J) (A:Four k) : Row J[X] := (q.along C).act (flat A)

def view (q:Frame J) (A:Four k) : Row (Polynomial K) := fun i=>send k (q.push A i)

theorem view_eq (q:Frame J) (A:Four k) :
    q.view A = ((q.along ι).along C).act (slit (C.comp (pin k)) Polynomial.X A) := by
  rw [slit_flat]
  have hu : ((q.along ι).along C:Frame (Polynomial K))=along (S:=(Polynomial K)) (R:=J[X]) (q.along C) (send k) := by
    simp [along,send]
  rw [hu,act_along]
  rfl

theorem push_y (q:Frame J) (A:Four k) (i:Fin 4) :
    (q.push A i).derivative=q.push (pderiv 1 A) i := by
  fin_cases i <;>simp [push,along,act,roll,flip,flat_y,Polynomial.derivative_mul]

theorem view_y (q:Frame J) (A:Four k) (i:Fin 4) :
    (q.view A i).derivative=q.view (pderiv 1 A) i := by
  simp [view,send,derivative_map,push_y]

end Frame
end
section
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0


structure Mobile (q:Frame J) : Prop where
  left : q.m-q.s*q.l≠0
  right : q.f-q.t*q.n≠0
  s : q.s.derivative=0
  t : q.t.derivative=0

def dx (P:J[X]) : (Polynomial K) := send k (Dc P)

def Swift (q:Frame J) (α β γ δ:(Polynomial K)) :=
  Rate (q.along (C:J→+*J[X])) (send k) dx α β γ δ

variable {q:Frame (Frozen k)[X]} {α β γ δ:(RatFunc (Frozen k))[X]}

theorem Mobile.left' (h:Mobile (k:=k) q) :
    (q.along ι).m-(q.along ι).s*(q.along ι).l≠0 := by
  simpa [along] using (map_ne_zero_iff ι (RatFunc.algebraMap_injective (Frozen k))).mpr h.left

theorem Mobile.right' (h:Mobile (k:=k) q) :
    (q.along ι).f-(q.along ι).t*(q.along ι).n≠0 := by
  simpa [along] using (map_ne_zero_iff ι (RatFunc.algebraMap_injective (Frozen k))).mpr h.right

theorem Mobile.swift (h:Mobile (k:=k) q) : ∃α β γ δ,Swift (k:=k) q α β γ δ := by
  obtain ⟨a,b,c,e,ha,hb,hc,he⟩ := coeffs h.left' h.right'
    (ι q.l.derivative) (ι q.m.derivative) (ι q.n.derivative) (ι q.f.derivative)
  simp only [along] at ha hb hc he
  refine ⟨C a,C b,C c,C e,?_⟩
  constructor
  · intro x y; simp [dx,wheel_add]
  · intro x y; simp [dx,wheel_mul]
  · simp [dx,wheel_C,along,h.s]
  · simp [dx,wheel_C,along,h.t]
  · simp [dx,wheel_C,along,send,ha]
  · simp [dx,wheel_C,along,send,hb]
  · simp [dx,wheel_C,along,send,hc]
  simp [dx,wheel_C,along,send,he]

theorem Swift.rates (h:Swift (k:=k) q α β γ δ) (F:Four k) :
    let b := q.view F
    let c := q.view (pderiv 0 F)
    dx (q.push F 0)=c 0 ∧
    dx (q.push F 1)=c 1+α*b 0+β*b 1 ∧
    dx (q.push F 2)=c 2+γ*b 0+δ*b 2 ∧
    dx (q.push F 3)=c 3+α*b 2+γ*b 1+(β+δ)*b 3 := by
  have hv := Rate.rate h (flat F)
  have hx : (fun i=>dx (flat F i))=fun i=>send k (flat (pderiv 0 F) i) := by
    funext i
    rw [dx,flat_x]
  rw [hx,act_along] at hv
  exact hv

end Frame
end
section
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

variable {q:Frame (Frozen k)[X]} {β δ:(RatFunc (Frozen k))[X]}
theorem Swift.quiet (h:Swift (k:=k) q 0 β 0 δ)
    (F:Four k) (i:Fin 4) (hi:i.val≤1) (hF:q.view F 3=0) :
    q.view (pderiv i F) 3=0 := by
  have hz : q.push F 3=0 :=
    send_i (by rw [map_zero];exact hF)
  rcases (show i=0 ∨ i=1 from by omega) with rfl|rfl
  · have h₀ := (h.rates F).2.2.2
    simpa [hz,hF,dx,wheel] using h₀.symm
  rw [←view_y,hF,map_zero]

theorem view_three (q:Frame J) (F:Four k) :
    (∑l,slit (C.comp (pin k)) Polynomial.X F l*C ((q.along ι).vector l))=q.view F 3 := by
  have hw : (fun i=>C ((q.along ι).vector i))=((q.along ι).along C).vector := by
    funext i
    fin_cases i <;>simp [vector,along]
  rw [view_eq,←vector_dot,←hw]

def Hidden (q:Frame J) (A B:Four k) : Prop :=
    ∀ F:Four k, F=A ∨ F=B →
      (∀ i j:Fin 4, i.val≤1 → j.val≤1 →
        (∑ l, slit (C.comp (pin k)) Polynomial.X (pderiv i (pderiv j F)) l * C ((q.along ι).vector l))=0) ∧
      (∀ i:Fin 4, i.val≤1 →
        (∑ l, slit (C.comp (pin k)) Polynomial.X (pderiv i F) l * C ((q.along ι).vector l))=0) ∧
      (∑ l, slit (C.comp (pin k)) Polynomial.X F l * C ((q.along ι).vector l))=0

theorem Swift.hidden (h:Swift (k:=k) q 0 β 0 δ) (ha:q.view A 3=0) (hb:q.view B 3=0) :
    Hidden (k:=k) q A B := by
  intro F hF
  have hx : q.view F 3=0 := by rcases hF with rfl|rfl <;>assumption
  simp only [view_three]
  exact ⟨fun i j hi hj=>h.quiet _ _ hi (h.quiet _ _ hj hx),fun i hi=>h.quiet _ _ hi hx,hx⟩

end Frame
end
section
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

open Pole
variable {q:Frame (Frozen k)[X]} {a m e p c h z:(Frozen k)[X][X]}

theorem view_face (ha:q.push A=face a m e) :
    q.view A = face (send k a) (send k m) (send k e) := by
  funext i
  fin_cases i <;>simp [view,ha,face,slab]

theorem view_face_y (ha:q.push A=face a m e) :
    q.view (pderiv 1 A) = face (send k a).derivative (send k m).derivative (send k e).derivative := by
  funext i
  rw [←view_y,view_face ha]
  fin_cases i <;>simp [face,slab]

theorem vanish [NeZero (2:(Polynomial K))] [NeZero (3:(Polynomial K))]
    (hq:Mobile q) (hA:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hB:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hSeal:Coal.Seal A B)
    (h₁:q.push A=face a m (p*c)) (h₂:q.push B=face (p*h) (p*z) 0)
    (hp:Prime (send k p)) (h2:¬send k p∣2) (ha:¬send k p∣send k a)
    (hc:¬send k p∣send k c) (hz:¬send k p∣send k z) (hD:¬send k p∣(send k p).derivative)
    (hW:¬send k p∣send k h*(send k z).derivative-send k z*(send k h).derivative) :
    Hidden q A B := by
  obtain ⟨α,β,γ,δ,hv⟩ := hq.swift
  obtain ⟨ht,hu⟩ := ((q.along ι).along C).seal_rows (C.comp (pin k)) Polynomial.X hA hB hSeal
  simp only [←view_eq,view_face h₁,view_face h₂,map_mul,map_zero] at ht hu
  have hg := view_face_y h₁
  have hs := view_face_y h₂
  simp only [map_mul,map_zero] at hg hs
  have hf := (hv.rates A).2.2.2
  obtain ⟨h₀,hx,hy,hw⟩ := hv.rates B
  have d0 : dx (0:J[X])=0 := by simp [dx,wheel]
  have dM (u w:J[X]) : dx (u*w)=dx u*send k w+send k u*dx w := by
    simp [dx,wheel_mul]
  have dN (u:J[X]) : dx (0-u)=0-dx u := by simp [dx,wheel]
  simp only [view_face h₁,view_face h₂,h₁,h₂,face,slab,Matrix.cons_val,Matrix.cons_val_zero,
    Matrix.cons_val_one,map_mul,map_zero,d0,dN,dM,mul_zero,add_zero] at hf h₀ hx hy hw
  obtain ⟨rfl,rfl⟩ := force_equal hp h2 ha hc hz hD hW hf hg hs h₀ hx hw (by rw [←hx,←hy];ring) ht hu
  apply hv.hidden
  · rw [view_face h₁];rfl
  rw [view_face h₂];rfl

end Frame
end
end
end
section
open MvPolynomial Finset
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
section
namespace Pole
variable [IsDomain R] {a m h z x p c s g r:R}

theorem meets.once (hp:Prime p) (h₂:¬p∣2) (hz:¬p∣z)
    (hr:p∣r) (hflat:p∣g → p^2∣x ∧ p^2∣r) (ht:meets (p*z) x (p^2*s) g r) :
    p^2∣g := by
  have h₀ : meets z x (p*s) g r := by
    unfold meets at ht ⊢
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination ht
  have hg := h₀.dvd hp h₂ hz (dvd_mul_of_dvd_right (dvd_mul_right ..) _) hr
  obtain ⟨⟨d,hd⟩,⟨f,hf⟩⟩:=hflat hg
  obtain ⟨b,hb⟩ := hg
  have h₁ : meets z (p*d) s b (p*f) := by
    unfold meets at h₀ ⊢
    rw [hd,hb,hf] at h₀
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    linear_combination h₀
  rw [pow_two,hb]
  exact mul_dvd_mul_left p (h₁.dvd hp h₂ hz (dvd_mul_of_dvd_left (dvd_mul_right ..) _) (dvd_mul_right ..))

theorem trip (hp:Prime p) (h₂:¬p∣2) (hz:¬p^2∣z)
    (hr:p∣r) (hflat:p∣g → p∣x ∧ p^2∣r) (hdual:p∣z → p∣g → p^2∣x)
    (ht:meets z x (p^2*s) g r) : p^2∣g := by
  by_cases h₀:p∣z
  · have h₁ (h:p∣g) := And.intro (hdual h₀ h) (hflat h).2
    obtain ⟨b,rfl⟩ := h₀
    have hb : ¬p∣b := by
      intro h
      apply hz
      rw [pow_two]
      exact mul_dvd_mul_left _ h
    exact meets.once hp h₂ hb hr h₁ ht
  exact ht.twice hp h₂ h₀ hr hflat

theorem bar_thrice {l y t b:R} {f:Row R} (hp:Prime p) (h₂:¬p∣2)
    (hz:¬p^2∣z) (ws:R) (hv:R) (hh:¬p∣hv)
    (hne:meets z (z*bar a m (p*c) h z f+(a*z-m*h+p*c*h)*(a*z-m*h)*l)
      (p*c*p*ws) ((a*z-m*h)*hv+p*c*y) (p*((a*z-m*h)*b+p*c*t))) :
    p∣a*z-m*h ∧ p^2 ∣ (a*z-m*h)*hv+p*c*y := by
  have h₅ : p∣p*c := dvd_mul_right ..
  have hd : p∣ (a*z-m*h)*hv+p*c*y → p∣a*z-m*h := by
    intro hk
    have hx := (dvd_add_left (dvd_mul_of_dvd_left h₅ y)).mp hk
    exact (hp.dvd_or_dvd hx).resolve_right hh
  rw [show p*c*p*ws=p^2*(c*ws) by ring] at hne
  suffices ht:p^2∣(a*z-m*h)*hv+p*c*y by
    exact ⟨hd ((dvd_pow_self p (by decide : 2≠0)).trans ht),ht⟩

  apply trip hp h₂ hz (dvd_mul_right ..) _ _ hne
  · intro hh
    have hj := hd hh
    refine ⟨dvd_add (dvd_mul_of_dvd_right (bar_f_dvd f h₅ hj) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hj _) _),?_⟩
    rw [pow_two]
    exact mul_dvd_mul_left p (dvd_add (dvd_mul_of_dvd_left hj _) (dvd_mul_of_dvd_left h₅ _))
  intro hk hh
  have hj := hd hh
  rw [pow_two]
  exact dvd_add (mul_dvd_mul hk (bar_f_dvd f h₅ hj))
    (dvd_mul_of_dvd_left (mul_dvd_mul (dvd_add hj (dvd_mul_of_dvd_left h₅ _)) hj) _)
end Pole
end
section
namespace Pole
open Polynomial
variable {a m h z p c l:(Polynomial K)} {f g r s : Row (Polynomial K)}
theorem pole_cube [NeZero (2:(Polynomial K))] [NeZero (3:(Polynomial K))]
    (hp:Prime p) (h₂:¬p∣2) (ha:¬p∣a) (hc:¬p∣c) (hz:¬p^2∣z)
    (hp':¬p∣p.derivative) (hw:¬p∣h*z.derivative-z*h.derivative)
    (hl:l≠0) (hf:f 3= -l*(p*c))
    (hg:g=face a.derivative m.derivative (p*c).derivative)
    (hs:s=face (p*h).derivative (p*z).derivative 0)
    (hr:∃ d y t b, r=face (d*h+p*y) (d*z+p*t) (p*b))
    (ht:Equation (face a m (p*c)) (face (p*h) (p*z) 0) f g r s) : False := by
  obtain ⟨d,y,t,b,hr⟩ := hr
  have he : p*c≠0 := mul_ne_zero hp.ne_zero (fun h => hc (by rw [h];exact dvd_zero _))
  have hz' : z≠0 := fun h=>hz (by rw [h];exact dvd_zero _)
  have hv : h*z.derivative-z*h.derivative≠0 :=
    fun h'=>hw (by rw [h'];exact dvd_zero _)
  have h₁ : bar a m (p*c) h z s≠0 := by
    rw [hs,Polynomial.derivative_mul,Polynomial.derivative_mul,bar_s]
    exact mul_ne_zero (mul_ne_zero he hp.ne_zero) hv
  have h₀ := meets_of_eq he hz' (g:=g) (r:=r) (s:=s) (by rw [hg];rfl)
    (by rw [hr];rfl) (by rw [hs];rfl) h₁ hl hf (unscale hp.ne_zero ht)
  rw [hs,Polynomial.derivative_mul,Polynomial.derivative_mul,bar_s,hr,bar_r,hg,bar_y] at h₀
  obtain ⟨h₃,h₄⟩ := bar_thrice hp h₂ hz _ _ (exposed hp hp' hc) h₀
  exact breach hp ha hc hw h₃ h₄
end Pole
end
section
namespace Pole
open Polynomial
variable {a m h z p c α β γ δ d y t:(Polynomial K)} {f g r s : Row (Polynomial K)}
theorem force_cube [NeZero (2:(Polynomial K))] [NeZero (3:(Polynomial K))]
    (hp:Prime p) (h₂:¬p∣2) (ha:¬p∣a) (hc:¬p∣c) (hz:¬p^2∣z)
    (hp':¬p∣p.derivative) (hw:¬p∣h*z.derivative-z*h.derivative)
    (hf:0=f 3+α*(p*c-m)+γ*m)
    (hg:g=face a.derivative m.derivative (p*c).derivative)
    (hs:s=face (p*h).derivative (p*z).derivative 0)
    (h₀:d*h+p*y=r 0)
    (h₁:d*z+p*t=r 1+α*(p*h)+β*(p*z))
    (h₃:0=r 3+α*(0-p*z)+γ*(p*z))
    (h₄:0=r 1+α*(p*h)+β*(p*z)+(r 2+γ*(p*h)+δ*(0-p*z)))
    (ht:Equation (face a m (p*c)) (face (p*h) (p*z) 0) f g r s)
    (hu:∀v,test (face a m (p*c)) (face (p*h) (p*z) 0) (D0 g r s v)=0) :
    α=0 ∧ γ=0 := by
  have he : p*c≠0 := mul_ne_zero hp.ne_zero (fun h => hc (by rw [h];exact dvd_zero _))
  have hz' : z≠0 := fun h=>hz (by rw [h];exact dvd_zero _)
  have hv : h*z.derivative-z*h.derivative≠0 :=
    fun h'=>hw (by rw [h'];exact dvd_zero _)
  have hm : bar a m (p*c) h z s≠0 := by
    rw [hs,Polynomial.derivative_mul,Polynomial.derivative_mul,bar_s]
    exact mul_ne_zero (mul_ne_zero he hp.ne_zero) hv
  have htest (v:(Polynomial K)) : test (face a m (p*c)) (face h z 0) (D0 g r s v)=0 := by
    have hx := hu v
    rw [scaled_test] at hx
    exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hp.ne_zero)
  have hr := steady he hz' (by rw [hg];rfl) (by rw [hs];rfl) hm (htest 0) (htest 1)
  have hαγ:α=γ := by
    apply mul_right_cancel₀ (mul_ne_zero hp.ne_zero hz')
    linear_combination h₃ + hr
  have hk : α=0 := by
    by_contra hα
    refine pole_cube hp h₂ ha hc hz hp' hw hα ?_ hg hs ?_ ht
    · rw [←hαγ] at hf
      linear_combination -hf
    refine ⟨d,y,t-α*h-β*z,-α*h-β*z-γ*h+δ*z,?_⟩
    funext i
    fin_cases i
    · exact h₀.symm
    · change r 1=_
      simp [face,slab]
      linear_combination -h₁
    · change r 2=_
      simp [face,slab]
      linear_combination h₁-h₄
    exact hr
  exact ⟨hk,hαγ.symm.trans hk⟩
end Pole
end
end
end Aster71.Plane.Cramer.Tensor.Segre
end
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Plane.Cramer.Tensor.Segre
section
open Polynomial Finset QuadTaylor.Euler.Simple Cubic.Grid.Arc Polynomial.Bivariate
open MvPolynomial (pderiv)
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

open Pole
variable {q:Frame (Frozen k)[X]} {a m e p c h z:(Frozen k)[X][X]}

theorem vanish_cube [NeZero (2:(Polynomial K))] [NeZero (3:(Polynomial K))]
    (hq:Mobile q) (hA:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hB:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hSeal:Coal.Seal A B)
    (h₁:q.push A=face a m (p*c)) (h₂:q.push B=face (p*h) (p*z) 0)
    (hp:Prime (send k p)) (h2:¬send k p∣2) (ha:¬send k p∣send k a)
    (hc:¬send k p∣send k c) (hz:¬(send k p)^2∣send k z) (hD:¬send k p∣(send k p).derivative)
    (hW:¬send k p∣send k h*(send k z).derivative-send k z*(send k h).derivative) :
    Hidden q A B := by
  obtain ⟨α,β,γ,δ,hv⟩ := hq.swift
  obtain ⟨ht,hu⟩ := ((q.along ι).along C).seal_rows (C.comp (pin k)) Polynomial.X hA hB hSeal
  simp only [←view_eq,view_face h₁,view_face h₂,map_mul,map_zero] at ht hu
  have hg := view_face_y h₁
  have hs := view_face_y h₂
  simp only [map_mul,map_zero] at hg hs
  have hf := (hv.rates A).2.2.2
  obtain ⟨h₀,hx,hy,hw⟩ := hv.rates B
  have d0 : dx (0:J[X])=0 := by simp [dx,wheel]
  have dM (u w:J[X]) : dx (u*w)=dx u*send k w+send k u*dx w := by
    simp [dx,wheel_mul]
  have dN (u:J[X]) : dx (0-u)=0-dx u := by simp [dx,wheel]
  simp only [view_face h₁,view_face h₂,h₁,h₂,face,slab,Matrix.cons_val,Matrix.cons_val_zero,
    Matrix.cons_val_one,map_mul,map_zero,d0,dN,dM,mul_zero,add_zero] at hf h₀ hx hy hw
  obtain ⟨rfl,rfl⟩ := force_cube hp h2 ha hc hz hD hW hf hg hs h₀ hx hw (by rw [←hx,←hy];ring) ht hu
  apply hv.hidden
  · rw [view_face h₁];rfl
  rw [view_face h₂];rfl

end Frame
end
section
open Polynomial Finset
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
namespace Frame
variable {h z:(Polynomial K)}

theorem quad_poly (hh:h.natDegree≤2) :
    h=C (h.coeff 0)+C (h.coeff 1)*Polynomial.X+C (h.coeff 2)*Polynomial.X^2 := by
  simpa [sum_range_succ] using (as_sum_range_C_mul_X_pow' h (show h.natDegree<3 by omega))

theorem quad_second (hh:h.natDegree≤2) :
    h.derivative.derivative=2*C (h.coeff 2) := by
  calc
    _ = derivative (derivative (C (h.coeff 0)+C (h.coeff 1)*Polynomial.X+C (h.coeff 2)*Polynomial.X^2)) :=
      congrArg (fun p:(Polynomial K)=>p.derivative.derivative) (quad_poly hh)
    _ = _ := by simp [Polynomial.derivative_mul,Polynomial.derivative_pow,map_ofNat];ring

theorem wronski_prop [NeZero (2:(Polynomial K))] (hh:h.natDegree≤2) (hz:z.natDegree≤2)
    (he:h*z.derivative-z*h.derivative=0) :
    h*C (z.coeff 2)=z*C (h.coeff 2) := by
  have hw := congrArg derivative he
  rw [map_sub,Polynomial.derivative_mul,Polynomial.derivative_mul,quad_second hh,quad_second hz,
    map_zero] at hw
  apply mul_left_cancel₀ (NeZero.ne (2:(Polynomial K)))
  linear_combination hw

theorem wronski_height (hh:h.natDegree≤2) (hz:z.natDegree≤2) :
    (h*z.derivative-z*h.derivative).natDegree≤2 := by
  have hu (a b c f g j:K) :
      let H:=C a+C b*Polynomial.X+C c*Polynomial.X^2
      let zLine:=C f+C g*Polynomial.X+C j*Polynomial.X^2
      H*zLine.derivative-zLine*H.derivative=
        C (a*g-f*b)+C (2*(a*j-f*c))*Polynomial.X+C (b*j-g*c)*Polynomial.X^2 := by
    simp [Polynomial.derivative_mul,Polynomial.derivative_pow,map_ofNat]
    ring
  rw [quad_poly hh,quad_poly hz,hu]
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · rw [natDegree_C]; decide
    exact (natDegree_C_mul_le _ (Polynomial.X:(Polynomial K))).trans (by simp : (Polynomial.X:(Polynomial K)).natDegree≤2)
  exact (natDegree_C_mul_le _ _).trans (by simp)
end Frame
end
section
open Polynomial Finset QuadTaylor.Euler.Simple Cubic.Grid.Arc Polynomial.Bivariate
open MvPolynomial (pderiv)
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

variable {p a:(Frozen k)[X][X]}

theorem send_degree (P:J[X]) : (send k P).natDegree=P.natDegree :=
  natDegree_map_eq_of_injective (RatFunc.algebraMap_injective (Frozen k)) P

theorem send_avoid (hp:p.IsPrimitive) (ha:¬p∣a) : ¬send k p∣send k a := by
  intro hv
  exact ha (hp.dvd_of_fraction_map_dvd_fraction_map («K»:=K) hv)

theorem send_prime (hp:p.IsPrimitive) (hd:Irreducible p) : Prime (send k p) :=
  ((hp.irreducible_iff_irreducible_map_fraction_map («K»:=K)).mp hd).prime

theorem low_avoid {L:Type} [Field L] {u v:L[X]} (hu:u≠0)
    (hh:u.natDegree<v.natDegree) : ¬v∣u := by
  exact fun h=> (not_le.mpr hh) (natDegree_le_of_dvd h hu)

theorem derivative_avoid {L:Type} [Field L] {u:L[X]}
    (hu:0<u.natDegree) (hc:(u.natDegree:L)≠0) : ¬u∣u.derivative := by
  apply low_avoid
  · have ht : u.derivative.coeff (u.natDegree-1)≠0 := by
      rw [coeff_derivative,←Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hu,coeff_natDegree]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hu)) hc
    exact fun h=> ht (by rw [h,coeff_zero])
  have := natDegree_derivative_le u
  omega

theorem send_dvd_free [CharP k 2130706433] [NeZero (2:(Polynomial K))] (h₀:3≤p.natDegree) (h₁:p.natDegree≤4) :
    (¬ send k p∣2) ∧ (¬send k p∣(send k p).derivative) := by
  have ht : (send k p).natDegree=p.natDegree := send_degree _
  constructor
  · apply low_avoid (NeZero.ne (2:(Polynomial K)))
    rw [ht]; exact (show (2:(Polynomial K)).natDegree<3 by simp).trans_le h₀
  apply derivative_avoid (by omega)
  intro he
  have hx : (p.natDegree:k)=0 := by
    apply (Aster71.Plane.Cramer.incl k).injective
    apply (RatFunc.C : Frozen k→+*K).injective
    simpa [ht] using he
  have hd := (CharP.cast_eq_zero_iff k 2130706433 p.natDegree).mp hx
  have := Nat.le_of_dvd (show 0<p.natDegree by omega) hd
  omega

end Frame
end
section
open Polynomial Finset
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
namespace Frame

def Hub (a:Row R[X]) (u:R[X]) (x:R) := ∀ i,∃v:R,a i*C x=u*C v

variable {a:Row R[X]} {u:R[X]} {x s l m:R}

theorem Hub.flip' (h:Hub (flip a) u x) : Hub a u x := by
  intro i
  fin_cases i
  · exact h 0
  · exact h 2
  · exact h 1
  exact h 3

theorem Hub.roll' (h:Hub (roll (C s) (C l) (C m) a) u x) :
    Hub a u (x*(m-s*l)) := by
  obtain ⟨a₀,h₀⟩ := h 0
  obtain ⟨a₁,h₁⟩ := h 1
  obtain ⟨a₂,h₂⟩ := h 2
  obtain ⟨a₃,h₃⟩ := h 3
  simp [roll] at h₀ h₁ h₂ h₃
  intro i
  fin_cases i
  · refine ⟨m*a₀-s*a₁,?_⟩
    simp only [map_mul,map_sub]
    linear_combination (norm:=ring1!) C m*h₀-C s*h₁
  · refine ⟨a₁-l*a₀,?_⟩
    simp only [map_mul,map_sub]
    linear_combination (norm:=ring1!) h₁-C l*h₀
  · refine ⟨m*a₂-s*a₃,?_⟩
    simp only [map_mul,map_sub]
    linear_combination (norm:=ring1!) C m*h₂-C s*h₃
  refine ⟨a₃-l*a₂,?_⟩
  simp only [map_mul,map_sub]
  linear_combination (norm:=ring1!) h₃-C l*h₂

def Pairing (a:Row R[X]) : Prop :=
   ∃r s i j,(a r).coeff i*(a s).coeff j≠(a r).coeff j*(a s).coeff i

theorem Hub.pair [IsDomain R] (h:Hub a u x) (hx:x≠0) (h₁:Pairing a) : False := by
  obtain ⟨r,s,i,j,he⟩ := h₁
  obtain ⟨v,hv⟩ := h r
  obtain ⟨w,hw⟩ := h s
  have hu (n:ℕ) : (a r).coeff n*x=u.coeff n*v := by
    simpa only [coeff_mul_C] using congrArg (fun p:R[X]=>p.coeff n) hv
  have hz (n:ℕ) : (a s).coeff n*x=u.coeff n*w := by
    simpa only [coeff_mul_C] using congrArg (fun p:R[X]=>p.coeff n) hw
  apply he
  apply mul_right_cancel₀ (mul_ne_zero hx hx)
  rw [mul_mul_mul_comm,hu,hz,mul_mul_mul_comm ((a r).coeff j) _ x x,hu,hz]
  ring

theorem Hub.face' {p h z:R[X]} (e:h*C (z.coeff 2)=z*C (h.coeff 2)) :
    Hub (Pole.face (p*h) (p*z) 0) (p*h) (h.coeff 2) := by
  intro i
  fin_cases i
  · exact ⟨_,rfl⟩
  · exact ⟨z.coeff 2, by simp [Pole.face,Pole.slab,mul_assoc,e]⟩
  · exact ⟨-z.coeff 2, by simp [Pole.face,Pole.slab,mul_assoc,e]⟩
  exact ⟨0,by simp [Pole.face,Pole.slab]⟩

end Frame
end
section
open Polynomial Finset QuadTaylor.Euler.Simple Cubic.Grid.Arc Polynomial.Bivariate
open MvPolynomial (pderiv)
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

open Pole
variable {q:Frame (Frozen k)[X]} {a m p c h z:(Frozen k)[X][X]}

theorem Mobile.solve [NeZero (2:(Polynomial K))]
    (hq:Mobile q) (hb:q.push B=face (p*h) (p*z) 0) (hpair:Pairing (flat B))
    (hh:h.natDegree=2) (hz:z.natDegree≤2) :
    send k h*(send k z).derivative-send k z*(send k h).derivative≠0 := by
  intro he
  have hv := wronski_prop (show (send k h).natDegree≤2 by rw [send_degree,hh])
    (show (send k z).natDegree≤2 by rw [send_degree];exact hz) he
  have hm : h*C (z.coeff 2)=z*C (h.coeff 2) := by
    apply send_i (k:=k)
    simpa [send,Polynomial.map_mul,coeff_map] using hv
  have h₁ : Hub (q.push B) (p*h) (h.coeff 2) := hb.symm ▸ Hub.face' hm
  simp only [push,act,along] at h₁
  have h₂ := h₁.flip'.roll'.flip'.roll'
  have h₃ : h.coeff 2≠0 := by
    have hx : h.coeff h.natDegree≠0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<h.natDegree))
    rwa [hh] at hx
  exact h₂.pair (mul_ne_zero (mul_ne_zero h₃ hq.right) hq.left) hpair

theorem Mobile.hide [CharP k 2130706433] [NeZero (2:(Polynomial K))] [NeZero (3:(Polynomial K))]
    (hq:Mobile q) (hA:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hB:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hSeal:Coal.Seal A B)
    (h₁:q.push A=face a m (p*c)) (h₂:q.push B=face (p*h) (p*z) 0)
    (hpair:Pairing (flat B)) (hh:h.natDegree=2) (hz:z.natDegree≤2)
    (hp:p.IsPrimitive) (hr:Irreducible p) (h₃:3≤p.natDegree) (h₄:p.natDegree≤4)
    (ha:¬p∣a) (hc:¬p∣c) : Hidden q A B := by
  have he := hq.solve h₂ hpair hh hz
  obtain ⟨h2,hD⟩ := send_dvd_free h₃ h₄
  have hn : send k z≠0 := by
    intro hn
    apply he
    rw [hn,map_zero,zero_mul,mul_zero,sub_zero]
  have hW := wronski_height (show (send k h).natDegree≤2 by rw [send_degree,hh])
    (show (send k z).natDegree≤2 by rw [send_degree];exact hz)
  refine vanish hq hA hB hSeal h₁ h₂ (send_prime hp hr) h2 (send_avoid hp ha)
    (send_avoid hp hc) (low_avoid hn ?_) hD (low_avoid he ?_)
  · rw [send_degree,send_degree];omega
  rw [send_degree]
  omega

end Frame
end
section
open Polynomial Finset
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
namespace Frame
variable {h z:(Polynomial K)}

theorem third_hit (hh:h.natDegree≤3) :
    h.derivative.derivative.derivative=2*3*C (h.coeff 3) := by
  rw [quad_second (show h.derivative.natDegree≤2 by have := natDegree_derivative_le h;omega),
    coeff_derivative]
  simp [map_ofNat]
  ring

theorem wr₃ (hh:h.natDegree≤3) (hz:z.natDegree≤3)
    (he:h*z.derivative-z*h.derivative=0) :
    2*2*3*(h.derivative*C (z.coeff 3)-z.derivative*C (h.coeff 3))=0 := by
  have hw := congrArg (fun p:(Polynomial K)=>p.derivative.derivative.derivative) he
  simp only [map_sub,map_add,derivative_mul,third_hit hh,third_hit hz,map_zero,
    derivative_C,derivative_ofNat] at hw
  linear_combination hw

theorem cube_prop [NeZero (2:(Polynomial K))] [NeZero (3:(Polynomial K))]
    (hh:h.natDegree=3) (hz:z.natDegree≤3) (he:h*z.derivative-z*h.derivative=0) :
    h*C (z.coeff 3)=z*C (h.coeff 3) := by
  have h₀ := wr₃ hh.le hz he
  have h₁ := (mul_eq_zero.mp h₀).resolve_left
    (mul_ne_zero (mul_ne_zero (NeZero.ne 2) (NeZero.ne 2)) (NeZero.ne 3))
  have hn : h.derivative≠0 := by
    intro h'
    have hv := third_hit hh.le
    have ht : h.coeff 3≠0 := by
      rw [←hh,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<h.natDegree))
    rw [h',map_zero,map_zero] at hv
    exact mul_ne_zero (mul_ne_zero (NeZero.ne 2) (NeZero.ne 3)) (by exact C_ne_zero.mpr ht) hv.symm
  apply mul_left_cancel₀ hn
  linear_combination h*h₁ + C (h.coeff 3)*he

end Frame
end
section
open Polynomial Finset QuadTaylor.Euler.Simple Cubic.Grid.Arc Polynomial.Bivariate
open MvPolynomial (pderiv)
open Aster71.Plane.Cubic.Grid.Generic
open scoped Classical
namespace Frame
variable {k:Type} [Field k] {A B:Four k}
local notation "J" => (Frozen k)[X]
local notation "K" => RatFunc (Frozen k)
local notation "ι" => algebraMap J K
local notation "Dc" => wheel (1:J[X]) 0

variable {R:Type} [CommRing R]
theorem Hub.face_cube {p h z:R[X]} (e:h*C (z.coeff 3)=z*C (h.coeff 3)) :
    Hub (Pole.face (p*h) (p*z) 0) (p*h) (h.coeff 3) := by
  intro i
  fin_cases i
  · exact ⟨_,rfl⟩
  · exact ⟨z.coeff 3, by simp [Pole.face,Pole.slab,mul_assoc,e]⟩
  · exact ⟨-z.coeff 3, by simp [Pole.face,Pole.slab,mul_assoc,e]⟩
  exact ⟨0,by simp [Pole.face,Pole.slab]⟩


open Pole
variable {q:Frame (Frozen k)[X]} {a m p c h z:(Frozen k)[X][X]}

theorem Mobile.solve_cube [NeZero (2:(Polynomial K))] [NeZero (3:(Polynomial K))]
    (hq:Mobile q) (hb:q.push B=face (p*h) (p*z) 0) (hpair:Pairing (flat B))
    (hh:h.natDegree=3) (hz:z.natDegree≤3) :
    send k h*(send k z).derivative-send k z*(send k h).derivative≠0 := by
  intro he
  have hv := cube_prop (show (send k h).natDegree=3 by rw [send_degree,hh])
    (show (send k z).natDegree≤3 by rw [send_degree];exact hz) he
  have hm : h*C (z.coeff 3)=z*C (h.coeff 3) := by
    apply send_i (k:=k)
    simpa [send,Polynomial.map_mul,coeff_map] using hv
  have h₁ : Hub (q.push B) (p*h) (h.coeff 3) := hb.symm ▸ Hub.face_cube hm
  simp only [push,act,along] at h₁
  have h₂ := h₁.flip'.roll'.flip'.roll'
  have h₃ : h.coeff 3≠0 := by
    have hx : h.coeff h.natDegree≠0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<h.natDegree))
    rwa [hh] at hx
  exact h₂.pair (mul_ne_zero (mul_ne_zero h₃ hq.right) hq.left) hpair

theorem Mobile.cube_core [CharP k 2130706433] [NeZero (2:(Polynomial K))] [NeZero (3:(Polynomial K))]
    (hq:Mobile q) (hA:Aster71.Plane.QuadTaylor.Euler.Simple.narrow A) (hB:Aster71.Plane.QuadTaylor.Euler.Simple.narrow B) (hSeal:Coal.Seal A B)
    (h₁:q.push A=face a m (p*c)) (h₂:q.push B=face (p*h) (p*z) 0)
    (hpair:Pairing (flat B)) (hh:h.natDegree=3) (hz:z.natDegree≤3)
    (hp:p.IsPrimitive) (hr:Irreducible p) (h₃:3≤p.natDegree) (h₄:p.natDegree≤4)
    (ha:¬p∣a) (hc:¬p∣c) (hV:¬Hidden q A B) :
    let W:=send k h*(send k z).derivative-send k z*(send k h).derivative
    W ≠ 0 ∧ send k p∣W := by
  have he := hq.solve_cube h₂ hpair hh hz
  obtain ⟨h2,hD⟩ := send_dvd_free h₃ h₄
  have hn : send k z≠0 := by
    intro hn
    apply he
    rw [hn,map_zero,zero_mul,mul_zero,sub_zero]
  refine ⟨he,?_⟩
  by_contra hv
  apply hV
  refine vanish_cube hq hA hB hSeal h₁ h₂ (send_prime hp hr) h2 (send_avoid hp ha)
    (send_avoid hp hc) (low_avoid hn ?_) hD hv
  rw [natDegree_pow,send_degree,send_degree]
  omega

end Frame
end
section
open Polynomial Finset
open scoped Classical
variable {K:Type} [Field K] {R:Type} [CommRing R]
namespace Wake


theorem euler_top (P:(Polynomial K)) :
    (Polynomial.X*P.derivative).natDegree ≤ P.natDegree ∧
    (Polynomial.X*P.derivative).coeff P.natDegree=P.leadingCoeff*P.natDegree := by
  constructor
  · by_cases he:P.natDegree=0
    · rw [eq_C_of_natDegree_eq_zero he,derivative_C,mul_zero,natDegree_zero]
      exact Nat.zero_le _
    have hm:=natDegree_derivative_le P
    exact (natDegree_mul_le).trans (by rw [natDegree_X];omega)
  cases hd:P.natDegree with
  | zero=>simp
  | succ n=>rw [coeff_X_mul,coeff_derivative,←hd,coeff_natDegree,hd,Nat.cast_add_one]

theorem wr_low [CharP K 2130706433] {P Q:(Polynomial K)} (hp:P.natDegree=5)
    (hq:Q.natDegree<5) (he:P*Q.derivative-Q*P.derivative=0) : Q=0 := by
  by_contra hh
  have ht : P*(Polynomial.X*Q.derivative)=Q*(Polynomial.X*P.derivative) := by
    linear_combination Polynomial.X*he
  have h:=congrArg (fun p:(Polynomial K)=>p.coeff (P.natDegree+Q.natDegree)) ht
  rw [coeff_mul_add_eq_of_natDegree_le le_rfl (euler_top Q).1,
    Nat.add_comm,coeff_mul_add_eq_of_natDegree_le le_rfl (euler_top P).1,
    (euler_top Q).2,(euler_top P).2,coeff_natDegree,coeff_natDegree,←mul_assoc,←mul_assoc,
    mul_comm Q.leadingCoeff] at h
  have hh':=mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt (by omega : 0<P.natDegree))) (leadingCoeff_ne_zero.mpr hh)) h
  have hn:((5-Q.natDegree:ℕ):K)=0 := by
    rw [Nat.cast_sub hq.le,←hp,hh',sub_self]
  exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) ((CharP.cast_eq_zero_iff K 2130706433 _).mp hn)

theorem wr_high [CharP K 2130706433] {P Q:(Polynomial K)} (hp:P.natDegree=5)
    (hq:Q.natDegree≤5) (he:P*Q.derivative-Q*P.derivative=0) :
    P*C (Q.coeff 5)=Q*C (P.coeff 5) := by
  apply sub_eq_zero.mp
  refine wr_low hp ?_ ?_
  · rw [show 5=4+1 by rfl]
    apply Nat.lt_succ_of_le
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_sub,coeff_mul_C,coeff_mul_C]
    rcases eq_or_lt_of_le (show 5≤ i by omega) with rfl|h
    · ring
    rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h),coeff_eq_zero_of_natDegree_lt (hq.trans_lt h)]
    ring
  simp only [map_sub,Polynomial.derivative_mul,derivative_C]
  linear_combination -C (P.coeff 5)*he

end Wake
end
end Aster71.Plane.Cramer.Tensor.Segre
end
