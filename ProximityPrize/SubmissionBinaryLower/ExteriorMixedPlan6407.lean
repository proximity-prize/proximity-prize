import ProximityPrize.SubmissionBinaryLower.MixedRegularEquation6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousShearFast6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular

open Polynomial B6401ContactKerD B6401QuotInterp B6407HomogeneousShear
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000

structure ExteriorPlan where
  m : ℕ
  s : ℕ
  b : ℕ
  p : ℕ
  d : ℕ
  J : ℕ
  deriving DecidableEq

def ExteriorPlan.weight (T : ExteriorPlan) (A N n r : ℕ) : ℕ :=
  2*((T.m-T.b)*A+T.b*N+T.p*(r-1)+T.d*(n-(r-1)))-1

def ExteriorPlan.numeric (T : ExteriorPlan) (w WF A N n r t : ℕ) : Prop :=
  let W := T.weight A N n r
  N*rankKerD T.m T.s+n*rankKerD T.p T.s+
    (N*testCount (T.J+4*T.s) (ord T.m 2 T.s) T.b+
      n*testCount (T.J+4*T.s) (ord T.p 1 T.s) T.d)+
    shearCount w (W-WF) (T.s-1) (T.J-4) t <
    shearCount w W T.s T.J t+
      (N*rankKerD (T.m-2) (T.s-1)+n*rankKerD (T.p-1) (T.s-1))

theorem ExteriorPlan.numeric_anti (T : ExteriorPlan) (w WF A N n r lo hi : ℕ) (le : lo≤hi)
    (hw : 1≤w) (hW : WF≤T.weight A N n r) (hs : 1≤T.s)
    (hJ : 4≤T.J) (hiCap : hi+5*w≤WF+1)
    (budget : T.numeric w WF A N n r hi) : T.numeric w WF A N n r lo := by
  have margin := shearCount_pair_anti w (T.weight A N n r) WF T.s T.J lo hi le hw hW hs hJ hiCap
  unfold ExteriorPlan.numeric at budget ⊢
  dsimp only at budget ⊢
  omega

theorem ExteriorPlan.to_mixedBudget {I E : Type*} [Fintype I] [Fintype E]
    (T : ExteriorPlan) (w WF A N n r t : ℕ) (hw : 1<w)
    (hI : Fintype.card I=N) (hE : Fintype.card E=n)
    (budget : T.numeric w WF A N n r t) :
    mixedBudget w (T.weight A N n r) WF T.s T.J t
      (fun i : I⊕E => i.elim (fun _ => T.m) (fun _ => T.p))
      (fun i => i.elim (fun _ => 2) (fun _ => 1))
      (fun i => i.elim (fun _ => T.b) (fun _ => T.d)) := by
  unfold mixedBudget
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,hI,hE,shearCount_card _ _ _ _ _ hw]
  exact budget

private theorem sum_site_load {I : Type*} [Fintype I] (fit : I→Prop) [DecidablePred fit] (m b : ℕ) :
    (∑ i,if fit i then 2*m else 2*b)=
      2*(m*(Finset.univ.filter fit).card+b*(Fintype.card I-(Finset.univ.filter fit).card)) := by
  have h (i : I) : (if fit i then 2*m else 2*b) =
      (if fit i then 2*m else 0)+(if ¬fit i then 2*b else 0) := by
    by_cases q : fit i <;> simp [q]
  simp_rw [h,Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have eq := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset I)) fit
  rw [Finset.card_univ] at eq
  have e : (Finset.univ.filter fun i => ¬fit i).card=
      Fintype.card I-(Finset.univ.filter fit).card := by omega
  rw [e]
  simp only [Nat.cast_id]
  ring

private theorem load_min_original (a A N m b : ℕ) (aN : a≤N) (ha : A≤a) (bm : b≤m) :
    (m-b)*A+b*N≤m*a+b*(N-a) := by
  have e : m*a+b*(N-a)=(m-b)*a+b*N := by
    calc
      _ = ((m-b)+b)*a+b*(N-a) := by rw [Nat.sub_add_cancel bm]
      _ = (m-b)*a+(b*a+b*(N-a)) := by ring
      _ = _ := by rw [←mul_add,Nat.add_sub_of_le aN]
  rw [e]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ha) _

private theorem load_min_exterior (e r n p d : ℕ) (hr : e<r) (rn : r-1≤n) (pd : p≤d) :
    p*(r-1)+d*(n-(r-1))≤p*e+d*(n-e) := by
  have pe : e≤r-1 := by omega
  have pn : e≤n := pe.trans rn
  have move (a : ℕ) (an : a≤n) : p*a+d*(n-a)=p*n+(d-p)*(n-a) := by
    calc
      _ = p*a+((d-p)+p)*(n-a) := by rw [Nat.sub_add_cancel pd]
      _ = (p*a+p*(n-a))+(d-p)*(n-a) := by ring
      _ = _ := by rw [←mul_add,Nat.add_sub_of_le an]
  rw [move _ rn,move _ pn]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left pe n)) _

theorem ExteriorPlan.load {I E : Type*} [Fintype I] [Fintype E]
    (T : ExteriorPlan) (A N n r : ℕ)
    (hI : Fintype.card I=N) (hE : Fintype.card E=n)
    (f : I→Prop) [DecidablePred f] (g : E→Prop) [DecidablePred g]
    (fA : A≤(Finset.univ.filter f).card) (gr : (Finset.univ.filter g).card<r)
    (rn : r-1≤n) (bm : T.b≤T.m) (pd : T.p≤T.d)
    (positive : 0<(T.m-T.b)*A+T.b*N+T.p*(r-1)+T.d*(n-(r-1))) :
    T.weight A N n r<∑ i : I⊕E, i.elim
      (fun j => if f j then 2*T.m else 2*T.b)
      (fun j => if g j then 2*T.p else 2*T.d) := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,sum_site_load,hI,hE]
  have aN : (Finset.univ.filter f).card≤N := by
    rw [←hI,←Finset.card_univ]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have x := load_min_original _ A N T.m T.b aN fA bm
  have y := load_min_exterior _ r n T.p T.d gr rn pd
  unfold ExteriorPlan.weight
  omega

end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
