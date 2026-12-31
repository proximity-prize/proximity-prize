import ProximityPrize.SubmissionLower.QuadJetAltitude
import Mathlib.LinearAlgebra.Dual.Lemmas
import ProximityPrize.SubmissionLower.QuadTensorPair
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxRecDepth 16000
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
section
open Polynomial Finset Koala29.Contact.Syl
section
variable {K : Type} [Field K] {P Q : K[X][X]} {e i j u w : ℕ}
set_option maxHeartbeats 1400000
def heavy (P : K[X][X]) (w : ℕ) :=
  Koala29.Contact.Syl.ordinary P w ∧ vertical_order P (w+2) ∧ («X» : K[X])^2 ∣ P.coeff (w-1)

private def rise (a i : ℕ) : ℕ :=
  (a-i) + (if a≤ i+2 ∧ i≤a+2 then 1 else 0) + if i=a then 1 else 0

private def tilt (a j : ℕ) : ℕ :=
  (a-j) + if j=a then 1 else 0

private def shift (e w : ℕ) (j : Fin (e+e)) : ℕ :=
  j.addCases (fun i => tilt (w-1) i.val) (fun i => tilt w i.val)

private theorem rise_entry (hp : heavy P w) (h : j≤ i) (u : ℕ) :
    («X» : K[X])^(rise (u+w) i - tilt u j) ∣ P.coeff (i-j) := by
  obtain ⟨h₀,h₁,h₂⟩ := hp
  by_cases h' : i-j+1=w
  · rw [show i-j=w-1 by omega]
    refine dvd_trans (pow_dvd_pow _ ?_) h₂
    unfold rise tilt
    split_ifs <;> omega
  by_cases h'' : w≤ i-j ∧ i-j<w+2
  · have ht := h₁ _ h''.2
    rw [← pow_one «X»] at ht
    refine dvd_trans (pow_dvd_pow _ ?_) ht
    unfold rise tilt
    split_ifs <;> omega
  refine dvd_trans (pow_dvd_pow _ ?_) (h₀ _)
  unfold rise tilt
  split_ifs <;> omega

private theorem syl_heavy (hq : heavy Q (w-1)) (hp : heavy P w) (i j : Fin (e+e)) :
    («X» : K[X])^(rise (w-1+w) i.val - shift e w j) ∣ sylvester Q P e e i j := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester,Matrix.of_apply,shift,Fin.addCases_left]
    split
    · rename_i h
      exact rise_entry hp h.1 _
    · exact dvd_zero _
  | right j =>
    simp only [sylvester,Matrix.of_apply,shift,Fin.addCases_right]
    rw [add_comm (w-1) w]
    split
    · rename_i h
      exact rise_entry hq h.1 _
    · exact dvd_zero _

private theorem spike (a n : ℕ) (ha : a<n) :
    ∑ i : Fin n, (if i.val=a then 1 else 0 : ℕ) = 1 := by
  have h (i : Fin n) : (i.val=a) = (i=⟨a,ha⟩) := by simp [Fin.ext_iff]
  simp_rw [h]
  simp

private theorem shift_sum (hw : w<e) :
    ∑ j : Fin (e+e), shift e w j = cone e (w-1) + cone e w + 2 := by
  rw [Fin.sum_univ_add]
  simp only [shift,Fin.addCases_left,Fin.addCases_right,tilt,sum_add_distrib,
    spike _ _ hw,spike _ _ (show w-1<e by omega),cone]
  omega

private theorem steps (n b : ℕ) (hb : b≤n) :
    (∑ i : Fin n, if i.val<b then 1 else 0 : ℕ) = b := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Fin.sum_univ_add]
  simp [Fin.val_natAdd,Fin.val_castAdd]

private theorem rise_sum (a n : ℕ) (ha : 2≤a) (hb : a+2<n) :
    ∑ i : Fin n, rise a i.val = cone n a + 6 := by
  have hh (i : Fin n) : rise a i.val + (if i.val<a-2 then 1 else 0) =
      a-i.val + (if i.val<a+3 then 1 else 0) + if i.val=a then 1 else 0 := by
    unfold rise
    split_ifs <;> omega
  have ht := sum_congr (s₁:=univ) rfl (fun i _ => hh i)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,spike _ _ (by omega),
    steps _ _ (by omega),steps _ _ (by omega)] at ht
  unfold cone
  omega

theorem order_heavy (hw : 2≤w) (he : w<e) (hq : heavy Q (w-1)) (hp : heavy P w) :
    («X» : K[X])^((w-1)*w+4) ∣ resultant Q P e e := by
  rw [resultant,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  let a (i : Fin (e+e)) := rise (w-1+w) (σ i).val - shift e w i
  have hsum : ∑ i : Fin (e+e), rise (w-1+w) i.val ≤
      (∑ i : Fin (e+e), a i) + ∑ i : Fin (e+e), shift e w i := by
    rw [← sum_add_distrib,← Equiv.sum_comp σ]
    exact sum_le_sum fun i _ => by dsimp only [a]; omega
  rw [rise_sum _ _ (by omega) (by omega),shift_sum he] at hsum
  have hd : (w-1)*w+4 ≤ ∑ i : Fin (e+e), a i := by
    have hl := cone_le (e:=e) (r:=w-1) (q:=e) (d:=w) (by omega)
    omega
  refine dvd_trans (pow_dvd_pow _ hd) ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => syl_heavy hq hp (σ i) i)

theorem polarDisc_heavy (hw : 2≤w) (he : w<e) (hp : heavy P w) :
    («X» : K[X])^((w-1)*w+4) ∣ polarDisc (e+1) P := by
  obtain ⟨ho,hv,hc⟩ := hp
  refine order_heavy hw he ⟨diff_order ho,?_,?_⟩
    ⟨tail_order ho _,tail_vertical hv _,?_⟩
  · rw [show w-1+2=w+2-1 by omega]
    exact diff_vertical hv
  · rw [coeff_derivative,show w-1-1+1=w-1 by omega]
    exact dvd_mul_of_dvd_left hc _
  · rw [tail_coeff]
    exact dvd_mul_of_dvd_left hc _

end
section
variable {K : Type} [Field K] {P Q : K[X][X]} {e u w t c : ℕ}
open scoped Classical
set_option maxHeartbeats 1400000
def regular (P : K[X][X]) (u : ℕ) : Prop :=
  2≤u ∧ Koala29.Contact.Syl.ordinary P (u-1) ∧ vertical_order P u ∧ ¬ Koala29.Contact.Syl.ordinary P u ∧ ¬ heavy P (u-1)

def ridge (c u : ℕ) : ℕ :=
  let g := u-1
  min ((g-1)*g+min 4 (2*g)) (c+(g-2)*(g-1))

theorem vertical_cap (hd : P.natDegree≤e) (hf : ¬ C «X» ∣ P) (h : vertical_order P u) :
    u≤e := by
  by_contra! hu
  apply hf
  rw [C_dvd_iff_dvd_coeff]
  intro j
  by_cases hj : j<u
  · exact h j hj
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  exact dvd_zero _

theorem ordinary_cap (hd : P.natDegree≤e) (hf : ¬ C «X» ∣ P) (h : Koala29.Contact.Syl.ordinary P u) :
    u≤e := by
  refine vertical_cap hd hf ?_
  exact fun j hj => (dvd_pow_self _ (by omega : u-j≠0)).trans (h j)

private theorem weak_le (g : ℕ) :
    (g-1)*g+min 4 (2*g) ≤ g*(g+1) := by
  have h : (g-1)*g+2*g=g*(g+1) := by
    cases g with
    | zero => simp
    | succ x => rw [Nat.add_sub_cancel]; ring
  omega

private theorem fixed_le (hc : 2*e≤c) (hg : w≤e+2) (ht : t≠0) :
    c+(w-2)*(w-1) ≤ c*t+(w-t-1)*(w-t) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  clear ht
  induction s with
  | zero => rw [Nat.succ_eq_add_one,zero_add,mul_one,show w-1-1=w-2 by omega]
  | succ s ih =>
    apply ih.trans
    simp only [Nat.succ_eq_add_one]
    rw [mul_add c (s+1),mul_one]
    have he : w-(s+1)-1=w-(s+1+1) := by omega
    rw [he]
    by_cases ha : w-(s+1)=0
    · rw [ha,mul_zero]
      omega
    by_cases hb : w-(s+1+1)=0
    · rw [hb,zero_mul,mul_zero]
      omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hb
    have h₁ : w-(s+1)=j+2 := by omega
    rw [hj,h₁,Nat.succ_eq_add_one,Nat.add_sub_cancel]
    have hh : j+1 ≤ e := by omega
    nlinarith

theorem fixed_disc (hc : 2*e≤c) (hu : u≤e+3) (ht : t≠0)
    (hd : P.natDegree≤e+1) (hf : ¬ C «X» ∣ P) (ho : Koala29.Contact.Syl.ordinary P (u-1-t)) :
    («X» : K[X])^(ridge c u - c*t) ∣ polarDisc (e+1) P := by
  have hw := ordinary_cap hd hf ho
  have hd' := polarDisc_order (e:=e) (t:=u-1-t) le_rfl hw
    (by omega) ho (fun i hi => (dvd_pow_self _ (by omega : u-1-t-i≠0)).trans (ho i))
  refine dvd_trans (pow_dvd_pow _ ?_) hd'
  have hl := fixed_le (w:=u-1) hc (by omega) ht
  unfold ridge
  dsimp
  omega

theorem free_disc (c : ℕ) (hd : P.natDegree≤e+1) (hf : ¬ C «X» ∣ P)
    (ho : Koala29.Contact.Syl.ordinary P (u-1)) (hv : vertical_order P u) :
    («X» : K[X])^(ridge c u - (if regular P u then 3 else 0)) ∣ polarDisc (e+1) P := by
  by_cases hl : u≤1
  · rw [show ridge c u=0 by simp [ridge,show u-1=0 by omega],Nat.zero_sub,pow_zero]
    exact one_dvd _
  have hu := vertical_cap hd hf hv
  by_cases hh : Koala29.Contact.Syl.ordinary P u
  · have h := polarDisc_order (e:=e) le_rfl hu (.inl (by omega)) hh hv
    refine dvd_trans (pow_dvd_pow _ ?_) h
    have hl := weak_le (u-1)
    rw [show u-1+1=u by omega] at hl
    unfold ridge
    dsimp
    omega
  by_cases hb : heavy P (u-1)
  · have ht := vertical_cap hd hf hb.2.1
    have hw : 2≤u-1 := by
      by_contra! hm
      apply hh
      intro i
      by_cases hi : i=0
      · have he := hb.2.2
        rw [show u-1-1=0 by omega] at he
        rw [hi]
        exact dvd_trans (pow_dvd_pow _ (by omega)) he
      by_cases hi' : i<u
      · rw [show u-i=1 by omega,pow_one]
        exact hv i hi'
      rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
      exact one_dvd _
    refine dvd_trans (pow_dvd_pow _ ?_) (polarDisc_heavy hw (by omega : u-1<e) hb)
    unfold ridge
    dsimp
    omega
  have hx : regular P u := ⟨by omega,ho,hv,hh,hb⟩
  rw [if_pos hx]
  have h := polarDisc_order (e:=e) (w:=u-1) (by omega) hu (.inl (by omega)) ho hv
  refine dvd_trans (pow_dvd_pow _ ?_) h
  unfold ridge
  dsimp
  omega

end
section
variable {K : Type} [Field K] {P Q : K[X][X]} {e u w t c : ℕ}
    {U V : K[X]} {a b : K}
open scoped Classical
set_option maxHeartbeats 1400000
theorem prim_moved (h : P.IsPrimitive) (a b : K) :
    ¬ C «X» ∣ moved a b P := by
  intro hd
  have he : (moved (-a) (-b)).comp (moved a b) = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro u
      simp only [RingHom.comp_apply,moved_cast,taylor_taylor,neg_add_cancel,taylor_zero,
        RingHom.id_apply]
    simp only [RingHom.comp_apply,moved_def,map_X,taylor_X,RingHom.id_apply]
    simp [map_C,taylor_C]
  have hv := map_dvd (moved (-a) (-b)) hd
  rw [← RingHom.comp_apply (moved (-a) (-b)) (moved a b) P,he,RingHom.id_apply,moved_cast,
    taylor_X,map_neg,← sub_eq_add_neg] at hv
  exact (prime_X_sub_C a).not_unit (h _ hv)

theorem extract_ord (hU : U≠0) (h : («X» : K[X])^u ∣ taylor a U*V) :
    («X» : K[X])^(u-U.rootMultiplicity a) ∣ V := by
  by_cases hV : V=0
  · rw [hV]
    exact dvd_zero _
  have hh : taylor a U≠0 := mt (taylor_eq_zero a U).mp hU
  have he : (taylor a U).rootMultiplicity 0 ≤ U.rootMultiplicity a := by
    have ht := pow_rootMultiplicity_dvd (taylor a U) 0
    rw [map_zero,sub_zero,xd_taylor,← le_rootMultiplicity_iff hU] at ht
    exact ht
  have hr := (le_rootMultiplicity_iff (a:=0) (n:=u) (mul_ne_zero hh hV)).mpr
    (by rwa [map_zero,sub_zero])
  rw [rootMultiplicity_mul (mul_ne_zero hh hV)] at hr
  have hx : u-U.rootMultiplicity a ≤ V.rootMultiplicity 0 := by omega
  simpa using (le_rootMultiplicity_iff hV).mp hx

theorem ordinary_scalar (hU : U≠0) (h : Koala29.Contact.Syl.ordinary (C (taylor a U)*P) w) :
    Koala29.Contact.Syl.ordinary P (w-U.rootMultiplicity a) := by
  intro j
  have hj := h j
  rw [coeff_C_mul] at hj
  rw [show w-U.rootMultiplicity a-j=w-j-U.rootMultiplicity a by omega]
  exact extract_ord hU hj

theorem vertical_scalar (hU : U≠0) (h : vertical_order (C (taylor a U)*P) w)
    (hz : U.rootMultiplicity a=0) : vertical_order P w := by
  intro j hj
  have ht := h j hj
  rw [coeff_C_mul,← pow_one «X»] at ht
  have hd := extract_ord hU ht
  rwa [hz,Nat.sub_zero,pow_one] at hd

def eligible (P : K[X][X]) (U : K[X]) (a b : K) (u : ℕ) :=
  U.rootMultiplicity a=0 ∧ regular (moved a b P) u

theorem local_ridge (hc : 2*e≤c) (hu : u≤e+3)
    (hU : U≠0) (hd : P.natDegree=e+1) (hf : P.IsPrimitive)
    (ho : Koala29.Contact.Syl.ordinary (moved a b (C U * P)) (u-1)) (hv : vertical_order (moved a b (C U * P)) u) :
    («X» : K[X])^(ridge c u - (c*U.rootMultiplicity a+(if eligible P U a b u then 3 else 0))) ∣
      polarDisc (e+1) (moved a b P) := by
  rw [map_mul,moved_cast] at ho hv
  have h := ordinary_scalar hU ho
  have he : (moved a b P).natDegree≤e+1 := by rw [moved_natDegree,hd]
  by_cases hz : U.rootMultiplicity a=0
  · rw [hz,Nat.sub_zero] at h
    simp only [eligible,hz,true_and,mul_zero,zero_add]
    exact free_disc c he (prim_moved hf a b) h (vertical_scalar hU hv hz)
  simp only [eligible,hz,false_and,if_false,add_zero]
  exact fixed_disc hc hu hz he (prim_moved hf a b) h

variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι → ℕ} {N z : ℕ}

theorem ridge_total (hc : 2*e≤c)
    (hU : U≠0) (hd : P.natDegree=e+1) (hf : P.IsPrimitive)
    (he : ((e+1:ℕ):K)≠0) (hw : weighted P N ((e+1)*N+z))
    (hn : polarDisc (e+1) P ≠ 0) (hi : Set.InjOn site ↑I)
    (hm : ∀ i∈I, μ i≤e+3 ∧ Koala29.Contact.Syl.ordinary (moved (site i) (value i) (C U * P)) (μ i-1) ∧
      vertical_order (moved (site i) (value i) (C U * P)) (μ i)) :
    (∑ i∈I,ridge c (μ i)) ≤ e*((e+1)*N+2*z) +
      c*(∑ i∈I,U.rootMultiplicity (site i)) +
      3*(I.filter fun i => eligible P U (site i) (value i) (μ i)).card := by
  let r (i : ι) := ridge c (μ i)
  let s (i : ι) := c*U.rootMultiplicity (site i)
  let t (i : ι) := if eligible P U (site i) (value i) (μ i) then 3 else 0
  let d (i : ι) := r i-(s i+t i)
  have hx : ∑ i∈I,d i ≤ e*((e+1)*N+2*z) := by
    refine (charge_length hn hi ?_).trans (polarDisc_height hw)
    intro i h
    obtain ⟨hu,ho,hv⟩ := hm i h
    rw [← xd_taylor,← polarDisc_moved (site i) (value i) hd he]
    exact local_ridge hc hu hU hd hf ho hv
  have hs : ∑ i∈I,s i = c*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = 3*(I.filter fun i => eligible P U (site i) (value i) (μ i)).card := by
    unfold t
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  rw [← hs,← ht]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right hx _) _)
  rw [← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold d r;omega

end
section
variable {K : Type} [Field K] {P Q A B D : K[X][X]} {e u w t c r : ℕ}
    {U V : K[X]} {a b : K}
open scoped Classical
set_option maxHeartbeats 1400000
section
theorem flat {P : K[X][X]} {t : ℕ} :
    vertical_order P t ↔ («X» : K[X])^t ∣ fiber P := by
  rw [X_pow_dvd_iff,vertical_order]
  simp only [fiber_coeff,X_dvd_iff]

theorem block_tip (hp : ExactAt P w) (hv : vertical_order P (w+1))
    (h : P ∣ Q) (ho : Koala29.Contact.Syl.ordinary Q u) : («X» : K[X])^(u+1) ∣ fiber Q := by
  obtain ⟨T,rfl⟩ := h
  have ht : Koala29.Contact.Syl.ordinary T (u-w) := by
    by_contra hh
    let m := Nat.findGreatest (Koala29.Contact.Syl.ordinary T) (u-w)
    have hm : m≤u-w := Nat.findGreatest_le _
    have hx : Koala29.Contact.Syl.ordinary T m := Nat.findGreatest_spec (Nat.zero_le _) (ordinary_zero T)
    have hn : m<u-w := lt_of_le_of_ne hm (fun he => hh (he ▸ hx))
    have hg : ExactAt T m :=
      ⟨hx,Nat.findGreatest_is_greatest (P:=Koala29.Contact.Syl.ordinary T) (n:=u-w) (Nat.lt_succ_self m) hn⟩
    apply (hp.mul hg).high
    intro j
    exact dvd_trans (pow_dvd_pow _ (by omega)) (ho j)
  rw [fiber_mul]
  have hd := mul_dvd_mul (flat.mp hv) (ordinary_fiber ht)
  rw [← pow_add] at hd
  exact dvd_trans (pow_dvd_pow _ (by omega)) hd

def blend (f : K[X][X]) (e : ℕ) (A D : K[X][X]) : K[X][X] :=
  ∑ j ∈ range (e+1), C (f.coeff j) * A^j * D^(e-j)

theorem blend_order (f : K[X][X]) (e : ℕ) (ha : Koala29.Contact.Syl.ordinary A r) (hd : Koala29.Contact.Syl.ordinary D r) :
    Koala29.Contact.Syl.ordinary (blend f e A D) (e*r) := by
  intro i
  rw [blend,finsetSum_coeff]
  apply dvd_sum
  intro j hj
  have h := ordinary_mul (ordinary_mul (ordinary_zero (C (f.coeff j)))
    (ordinary_pow ha j)) (ordinary_pow hd (e-j))
  rw [zero_add,← add_mul,add_tsub_cancel_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))] at h
  exact h _

theorem fiber_sum {ι : Type} (s : Finset ι) (p : ι → K[X][X]) :
    fiber (∑ j∈s,p j) = ∑ j∈s,fiber (p j) := by
  change mapRingHom (evalRingHom (0:K)) (∑ j∈s,p j) = _
  rw [map_sum]
  rfl

theorem fiber_pow (P : K[X][X]) (e : ℕ) : fiber (P^e) = fiber P ^ e :=
  map_pow (mapRingHom (evalRingHom (0:K))) P e

theorem blend_top (f : K[X][X]) (e : ℕ)
    (ha : Koala29.Contact.Syl.ordinary A r) (hd : vertical_order D (r+1))
    (hs : («X» : K[X])^(e*r+1) ∣ fiber (blend f e A D)) :
    («X» : K[X])^(e*r+1) ∣ fiber (C (f.coeff e)) * fiber A ^ e := by
  rw [blend,sum_range_succ] at hs
  simp only [Nat.sub_self,pow_zero,mul_one] at hs
  have hy (U V : K[X][X]) : fiber (U+V) = fiber U+fiber V :=
    map_add (mapRingHom (evalRingHom (0:K))) U V
  rw [hy,fiber_mul,fiber_pow] at hs
  refine (dvd_add_right ?_).mp hs
  rw [fiber_sum]
  apply dvd_sum
  intro j hj
  rw [fiber_mul,fiber_mul,fiber_pow,fiber_pow,mul_assoc]
  apply dvd_mul_of_dvd_right
  have h := mul_dvd_mul (pow_dvd_pow_of_dvd (ordinary_fiber ha) j)
    (pow_dvd_pow_of_dvd (flat.mp hd) (e-j))
  rw [← pow_mul,← pow_mul,← pow_add] at h
  refine dvd_trans (pow_dvd_pow _ ?_) h
  rw [add_mul,one_mul,← add_assoc,← mul_add,add_tsub_cancel_of_le (mem_range.mp hj).le,mul_comm r]
  have := mem_range.mp hj
  omega

theorem blend_block (hp : ExactAt P w) (hv : vertical_order P (w+1))
    (ha : Sharp A r) (hd : Koala29.Contact.Syl.ordinary D r) (hz : vertical_order D (r+1))
    (f : K[X][X]) (e : ℕ) (h : P ∣ blend f e A D) : «X» ∣ f.coeff e := by
  have h₁ := blend_top f e ha.low hz (block_tip hp hv h (blend_order f e ha.low hd))
  have he : ¬ («X» : K[X])^(e*r+1) ∣ fiber A ^ e := by
    have hu : ¬ («X» : K[X])^(r+1) ∣ fiber A := by
      intro he
      apply ha.top
      rw [← fiber_coeff]
      exact X_pow_dvd_iff.mp he _ (by omega)
    clear h h₁
    induction e with
    | zero => simpa using (prime_X (R:=K)).not_dvd_one
    | succ e ih =>
      rw [pow_succ,Nat.succ_mul]
      exact exact_product prime_X
        (by rw [mul_comm,pow_mul]; exact pow_dvd_pow_of_dvd (ordinary_fiber ha.low) e)
        (ordinary_fiber ha.low) ih hu
  by_contra hn
  apply he
  refine prime_X.pow_dvd_of_dvd_mul_left _ ?_ h₁
  simp [fiber,X_dvd_iff,coeff_zero_eq_eval_zero] at hn ⊢
  exact hn

end
section
theorem blend_mul (f : K[X][X]) (e : ℕ) (A D W : K[X][X]) :
    blend f e (W*A) (W*D) = W^e * blend f e A D := by
  rw [blend,blend,mul_sum]
  refine sum_congr rfl ?_
  intro j h
  have he : W^j * W^(e-j)=W^e := by
    rw [← pow_add,add_tsub_cancel_of_le (Nat.lt_succ_iff.mp (mem_range.mp h))]
  rw [mul_pow,mul_pow,← he]
  ring

theorem blend_mod (f : K[X][X]) (e : ℕ) (h : P ∣ B-A) (hd : P ∣ blend f e A D) :
    P ∣ blend f e B D := by
  apply (dvd_sub_left hd).mp
  rw [blend,blend,← sum_sub_distrib]
  apply dvd_sum
  intro j _
  rw [← sub_mul,← mul_sub]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h.trans (sub_dvd_pow_sub_pow _ _ _)) _) _

theorem exact_regular (h : regular P u) : ExactAt P (u-1) := by
  exact ⟨h.2.1,by rw [show u-1+1=u by have := h.1;omega]; exact h.2.2.2.1⟩

theorem direct_tip (h : regular P u) (hU : ¬ «X» ∣ U)
    (ha : Koala29.Contact.Syl.ordinary A (u-1))
    (hc : Koala29.Contact.Syl.ordinary (C «X»*A-«X»*(C U*P)) (u+1)) :
    Sharp A (u-1) ∨ Sharp (C «X»*A-«X»*(C U*P)) (u+1) := by
  have hu := h.1
  by_cases hx : (A.coeff (u-1)).coeff 0 = 0
  · right
    refine ⟨hc,?_⟩
    intro he
    rw [coeff_sub,coeff_C_mul,coeff_X_mul,coeff_C_mul,coeff_sub,coeff_X_mul_zero,zero_sub,
      neg_eq_zero,← X_dvd_iff] at he
    have hv : vertical_order P (u-1+2) := by
      intro j hj
      rcases lt_or_eq_of_le (show j≤u by omega) with hi|rfl
      · exact h.2.2.1 j hi
      exact (prime_X.dvd_or_dvd he).resolve_left hU
    apply h.2.2.2.2
    refine ⟨h.2.1,hv,?_⟩
    have hd := hc (u-1)
    rw [show u+1-(u-1)=2 by omega,coeff_sub,coeff_C_mul] at hd
    have hh : («X» : K[X])^2 ∣ «X»*A.coeff (u-1) := by
      rw [pow_two]
      exact mul_dvd_mul_left _ (X_dvd_iff.mpr hx)
    have hf := (dvd_sub_right hh).mp hd
    rw [show u-1=u-1-1+1 by omega,coeff_X_mul,coeff_C_mul] at hf
    exact prime_X.pow_dvd_of_dvd_mul_left _ hU hf
  exact .inl ⟨ha,hx⟩

theorem regular_block (h : regular P u) (hU : ¬ «X» ∣ U)
    (ha : Koala29.Contact.Syl.ordinary A (u-1)) (hc : Koala29.Contact.Syl.ordinary (C «X»*A-«X»*(C U*P)) (u+1))
    (hd : Koala29.Contact.Syl.ordinary D u) (f : K[X][X]) (e : ℕ) (hm : P ∣ blend f e A D) :
    «X» ∣ f.coeff e := by
  have hu := h.1
  have h₀ := exact_regular h
  have hv : vertical_order P (u-1+1) := by
    rw [show u-1+1=u by omega]
    exact h.2.2.1
  rcases direct_tip h hU ha hc with hx|hx
  · refine blend_block h₀ hv hx ?_ ?_ f e hm
    · exact fun j => dvd_trans (pow_dvd_pow _ (by omega)) (hd j)
    rw [show u-1+1=u by omega]
    exact flat.mpr (ordinary_fiber hd)
  have he : P ∣ blend f e (C «X»*A-«X»*(C U*P)) (C «X»*D) := by
    apply blend_mod f e (A:=C «X»*A)
    · rw [sub_right_comm,sub_self,zero_sub]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_left P (C U)) «X»)
    rw [blend_mul]
    exact dvd_mul_of_dvd_right hm _
  refine blend_block h₀ hv hx ?_ ?_ f e he
  · rw [add_comm u]
    have hp : Koala29.Contact.Syl.ordinary (C «X» : K[X][X]) 1 := by
      rw [ordinary_iff,zoom,C_comp,pow_one]
    exact ordinary_mul hp hd
  rw [flat,fiber_mul]
  simp [fiber]

end
end
section
variable {R : Type} [CommRing R] [Nontrivial R] {e d u : ℕ}
open scoped Classical
set_option maxHeartbeats 1400000
def pencil (P A D : R[X]) (e d : ℕ) : R[X] :=
  resultant (P.map C) (C «X» * D.map C - A.map C) e d

private theorem core_low (P A D : R[X]) (i : Fin (e+d)) (j : Fin e) :
    (sylvester (P.map C) (C «X» * D.map C - A.map C) e d i (Fin.castAdd d j)).natDegree≤1 ∧
    (sylvester (P.map C) (C «X» * D.map C - A.map C) e d i (Fin.castAdd d j)).coeff 1 =
      sylvester P D e d i (Fin.castAdd d j) := by
  simp only [sylvester,Matrix.of_apply,Fin.addCases_left]
  split
  · rename_i h
    simp only [coeff_sub,coeff_C_mul,coeff_map]
    constructor
    · refine (natDegree_sub_le ..).trans (max_le ?_ ?_)
      · rw [mul_comm]
        exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X])
      rw [natDegree_C]; omega
    rw [show 1=0+1 by rfl,coeff_X_mul,coeff_C_zero,coeff_C_succ,sub_zero]
  simp

private theorem core_high (P A D : R[X]) (i : Fin (e+d)) (j : Fin d) :
    sylvester (P.map C) (C «X» * D.map C - A.map C) e d i (Fin.natAdd e j) =
      C (sylvester P D e d i (Fin.natAdd e j)) := by
  simp only [sylvester,Matrix.of_apply,Fin.addCases_right]
  split <;> simp

theorem pencil_bound (P A D : R[X]) (e d : ℕ) :
    (pencil P A D e d).natDegree ≤ e := by
  rw [pencil,resultant,Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  rw [Fin.prod_univ_add]
  simp_rw [core_high]
  rw [← map_prod,← map_intCast (C : R →+* R[X])]
  apply (natDegree_C_mul_le ..).trans
  rw [mul_comm]
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_prod_le ..).trans
  exact (sum_le_sum (s:=univ) (fun i _ => (core_low P A D (σ (Fin.castAdd d i)) i).1)).trans
    (by simp)

theorem pencil_coeff (P A D : R[X]) (e d : ℕ) :
    (pencil P A D e d).coeff e = resultant P D e d := by
  rw [pencil,resultant,resultant,Matrix.det_apply',Matrix.det_apply',finsetSum_coeff]
  apply sum_congr rfl
  intro σ _
  rw [Fin.prod_univ_add,Fin.prod_univ_add]
  simp_rw [core_high]
  rw [← map_prod,← map_intCast (C : R →+* R[X]),coeff_C_mul,coeff_mul_C]
  have he := coeff_prod_of_natDegree_le (univ : Finset (Fin e)) _ 1
    (fun i _ => (core_low P A D (σ (Fin.castAdd d i)) i).1)
  rw [card_univ,Fintype.card_fin,mul_one] at he
  rw [he]
  simp_rw [fun i j => (core_low P A D (e:=e) (d:=d) i j).2]

end
section
variable {R K L : Type} [CommRing R] [Field K] [Field L] {e d u : ℕ}
open scoped Classical
set_option maxHeartbeats 1400000
theorem pencil_eval (P A D : R[X]) (e d : ℕ) (φ : R →+* K) (x : K) :
    eval₂ φ x (pencil P A D e d) =
    resultant (P.map φ) (C x*D.map φ-A.map φ) e d := by
  let f := eval₂RingHom φ x
  have h : f.comp C=φ := by ext a; simp [f]
  change f (resultant _ _ _ _) = _
  rw [← resultant_map_map,Polynomial.map_sub,Polynomial.map_mul,map_C,Polynomial.map_map,Polynomial.map_map,Polynomial.map_map,h]
  rw [show f «X»=x from eval₂_X _ _]

theorem pencil_scale (P A D : R[X]) (e d : ℕ) (φ : R →+* K) (x y : K) (hy : y≠0) :
    y^e * eval₂ φ (x/y) (pencil P A D e d) =
    resultant (P.map φ) (C x*D.map φ-C y*A.map φ) e d := by
  rw [pencil_eval,← resultant_C_mul_right]
  rw [mul_sub,← mul_assoc,← map_mul,mul_div_cancel₀ x hy]

theorem blend_eval (P : K[X][X]) (e : ℕ) (hp : P.natDegree≤e)
    (φ : K[X][X] →+* L) (x y : K[X][X]) (hy : φ y≠0) :
    φ (blend P e x y) = φ y ^ e * eval₂ (φ.comp C) (φ x / φ y) P := by
  rw [blend,map_sum,eval₂_eq_sum_range' _ (by omega : P.natDegree<e+1),mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have h : φ y^i * φ y^(e-i) = φ y^e := by
    rw [← pow_add,add_tsub_cancel_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  rw [map_mul,map_mul,map_pow,map_pow,RingHom.comp_apply,div_pow,← h]
  field_simp

theorem blend_pencil (P A D : K[X][X]) (e d : ℕ) (hd : D≠0) :
    blend (pencil P A D e d) e A D =
      resultant (P.map C) (C A*D.map C-C D*A.map C) e d := by
  let φ := algebraMap K[X][X] (FractionRing K[X][X])
  have hi : Function.Injective φ := IsFractionRing.injective .. 
  have hv : φ D≠0 := by rw [Ne,← map_zero φ,hi.eq_iff];exact hd
  apply hi
  rw [blend_eval _ _ (pencil_bound ..) _ _ _ hv,pencil_scale _ _ _ _ _ _ _ _ hv,
    ← resultant_map_map,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,Polynomial.map_map,Polynomial.map_map,Polynomial.map_map]

theorem pencil_dvd {P A D : K[X][X]} (he : e≠0) (hp : P.natDegree≤e)
    (ha : A.natDegree≤d) (hd : D.natDegree≤d) (hn : D≠0) :
    P ∣ blend (pencil P A D e d) e A D := by
  rw [blend_pencil _ _ _ _ _ hn]
  obtain ⟨U,V,_,_,h⟩ := exists_mul_add_mul_eq_C_resultant (P.map C)
    (C A*D.map C-C D*A.map C) (natDegree_map_le.trans hp)
    ((natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans
      (natDegree_map_le.trans hd)) ((natDegree_C_mul_le ..).trans
      (natDegree_map_le.trans ha)))) (.inl he)
  have h₀ := congrArg (eval («X» : K[X][X])) h
  simp only [eval_add,eval_mul,eval_sub,eval_C,eval_map,eval₂_C_X] at h₀
  rw [mul_comm A D,sub_self,zero_mul,add_zero] at h₀
  exact ⟨_,h₀.symm⟩

end
section
variable {K : Type} [Field K] {P Q A D f : K[X][X]} {e d u w : ℕ}
    {U V : K[X]} {a b : K}
open scoped Classical
set_option maxHeartbeats 1400000
theorem prim_relConst (hp : P.IsPrimitive) (hv : V≠0) : IsRelPrime P (C V) := by
  intro L h₁ h₂
  have hd := natDegree_le_of_dvd h₂ (C_ne_zero.mpr hv)
  rw [natDegree_C] at hd
  have he := eq_C_of_natDegree_eq_zero (show L.natDegree=0 by omega)
  rw [he] at h₁ ⊢
  exact isUnit_C.mpr (hp _ h₁)

theorem blend_scalar (f : K[X][X]) (e : ℕ) (A D : K[X][X]) (V : K[X]) :
    blend (C V*f) e A D = C V*blend f e A D := by
  rw [blend,blend,mul_sum]
  refine sum_congr rfl ?_
  intro j h
  rw [coeff_C_mul,map_mul,mul_assoc,mul_assoc,mul_assoc]

theorem blend_shift (f : K[X][X]) (e : ℕ) (A D : K[X][X]) (a b : K) :
    moved a b (blend f e A D) =
      blend (f.map (taylorAlgHom a).toRingHom) e (moved a b A) (moved a b D) := by
  rw [blend,blend,map_sum]
  refine sum_congr rfl ?_
  intro j h
  rw [map_mul,map_mul,map_pow,map_pow,moved_cast,coeff_map]
  rfl

theorem blend_share (h : P ∣ blend f e A D)
    (hU : U≠0) (hr : eligible P U a b u)
    (ha : Koala29.Contact.Syl.ordinary (moved a b A) (u-1))
    (hc : Koala29.Contact.Syl.ordinary (C «X»*moved a b A-«X»*moved a b (C U*P)) (u+1))
    (hd : Koala29.Contact.Syl.ordinary (moved a b D) u) :
    «X»-C a ∣ f.coeff e := by
  have hv : ¬ «X» ∣ taylor a U := by
    intro he
    have hj := (xd_taylor U a 1).mp (by rwa [pow_one])
    rw [← le_rootMultiplicity_iff hU,hr.1] at hj
    omega
  have he := map_dvd (moved a b) h
  rw [blend_shift] at he
  rw [map_mul,moved_cast] at hc
  have hu := regular_block hr.2 hv ha hc hd _ _ he
  rw [coeff_map] at hu
  have hk := (xd_taylor (f.coeff e) a 1).mp (by rw [pow_one];exact hu)
  rwa [pow_one] at hk

variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι → ℕ}

theorem pencil_toll (he : e≠0) (hp : P.natDegree≤e) (hf : P.IsPrimitive)
    (ha : A.natDegree≤d) (hd : D.natDegree≤d) (hn : resultant P D e d ≠ 0)
    (hv : C V ∣ pencil P A D e d) (hU : U≠0) (hi : Set.InjOn site ↑I)
    (hm : ∀ i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) A) (μ i-1) ∧
      (0<μ i → Koala29.Contact.Syl.ordinary (C «X»*moved (site i) (value i) A-«X»*moved (site i) (value i) (C U * P)) (μ i+1)) ∧
      Koala29.Contact.Syl.ordinary (moved (site i) (value i) D) (μ i)) :
    (I.filter fun i => eligible P U (site i) (value i) (μ i)).card + V.natDegree ≤
      (resultant P D e d).natDegree := by
  have hD : D≠0 := by
    intro h
    rw [h,resultant_zero_right,zero_pow he,zero_mul] at hn
    contradiction
  obtain ⟨f,hf'⟩ := hv
  have ht := pencil_coeff P A D e d
  rw [hf',coeff_C_mul] at ht
  rw [← ht] at hn ⊢
  have hV := left_ne_zero_of_mul hn
  have h₀ := right_ne_zero_of_mul hn
  rw [natDegree_mul hV h₀,add_comm V.natDegree]
  have hb := pencil_dvd he hp ha hd hD
  rw [hf',blend_scalar] at hb
  have hc := (prim_relConst hf hV).dvd_of_dvd_mul_left hb
  apply Nat.add_le_add_right
  let J := I.filter fun i => eligible P U (site i) (value i) (μ i)
  have hJ : Set.InjOn site ↑J := hi.mono (by exact_mod_cast filter_subset _ _)
  have ht' : ∑ _i∈J,(1:ℕ) ≤ (f.coeff e).natDegree := by
    apply charge_length h₀ hJ
    intro i h
    obtain ⟨hi',hr⟩ := mem_filter.mp h
    obtain ⟨hx,hy,hz⟩ := hm i hi'
    rw [pow_one]
    exact blend_share hc hU hr hx (hy (lt_of_lt_of_le (by decide : 0<2) hr.2.1)) hz
  simpa [J] using ht'

end
section
variable {K : Type} [Field K] {P Q A D f : K[X][X]} {e d n w : ℕ}
    {U V : K[X]} {a b : K}
open scoped Classical
set_option maxHeartbeats 1400000
def cover (V : K[X]) (n : ℕ) : Submodule K K[X] where
  carrier := {R | V∣R ∧ R.natDegree≤n}
  add_mem' := fun hx hy => ⟨dvd_add hx.1 hy.1,(natDegree_add_le ..).trans (max_le hx.2 hy.2)⟩
  zero_mem' := ⟨dvd_zero _,by simp⟩
  smul_mem' := by
    intro a x hx
    exact ⟨by rw [smul_eq_C_mul]; exact dvd_mul_of_dvd_right hx.1 _,
      (natDegree_smul_le ..).trans hx.2⟩

theorem cover_iff : U∈cover V n ↔ V ∣ U ∧ U.natDegree≤n := Iff.rfl

theorem coeff_space (W : Submodule K K[X]) {s : Set K} (hs : s.Infinite)
    (hh : ∀ x∈s,f.eval (C x)∈W) (i : ℕ) : f.coeff i∈W := by
  by_cases hi : f.natDegree < i
  · rw [coeff_eq_zero_of_natDegree_lt hi]
    exact W.zero_mem
  by_contra ht
  obtain ⟨L,hL,hk⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  let p := ∑ j∈range (f.natDegree+1),C (L (f.coeff j))*«X»^j
  have hp : p=0 := by
    apply eq_zero_of_infinite_isRoot
    refine hs.mono ?_
    intro x hx
    have hg : L (f.eval (C x))∈W.map L := Submodule.mem_map_of_mem (hh x hx)
    rw [hk,Submodule.mem_bot] at hg
    rw [eval_eq_sum_range,map_sum] at hg
    change p.eval x=0
    rw [← hg]
    unfold p
    rw [eval_finsetSum]
    refine sum_congr rfl ?_
    intro j hj
    rw [eval_mul,eval_C,eval_pow,eval_X,mul_comm (f.coeff j),← map_pow,← smul_eq_C_mul,
      map_smul,smul_eq_mul,mul_comm]
  have he := congrArg (fun p : K[X] => p.coeff i) hp
  simp only [p,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at he
  exact hL (by simpa [show i≤f.natDegree by omega] using he)

theorem cover_homog (h : ∀ j,f.coeff j∈cover V n) (e : ℕ)
    {x y : K[X]} (hx : x.natDegree≤w) (hy : y.natDegree≤w) :
    (∑ j∈range (e+1), f.coeff j*x^j*y^(e-j))∈cover V (n+e*w) := by
  refine Submodule.sum_mem _ ?_
  intro j hj
  obtain ⟨hd,he⟩ := cover_iff.mp (h j)
  refine cover_iff.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _,?_⟩
  have ht := (natDegree_mul_le (p:=f.coeff j*x^j) (q:=y^(e-j)))
  have hl := natDegree_mul_le (p:=f.coeff j) (q:=x^j)
  have ha := (natDegree_pow_le (p:=x) (n:=j)).trans (Nat.mul_le_mul_left j hx)
  have hb := (natDegree_pow_le (p:=y) (n:=e-j)).trans (Nat.mul_le_mul_left _ hy)
  have hm : j*w + (e-j)*w = e*w := by
    rw [← add_mul,add_tsub_cancel_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  omega

end
section
variable {K : Type} [Field K] {P Q A D f : K[X][X]} {e d n w : ℕ}
    {U V G : K[X]} {a b : K}
open scoped Classical
set_option maxHeartbeats 1400000
theorem resultant_homog (P A D : K[X][X]) (e d : ℕ) (x y : K[X]) :
    resultant P (C x*D - C y*A) e d =
    ∑ j∈range (e+1), (pencil P A D e d).coeff j*x^j*y^(e-j) := by
  by_cases h : y=0
  · rw [h,map_zero,zero_mul,sub_zero,resultant_C_mul_right,sum_eq_single e]
    · rw [pencil_coeff,tsub_self,pow_zero,mul_one,mul_comm]
    · intro j hj hne
      rw [zero_pow (by have := mem_range.mp hj;omega : e-j≠0),mul_zero]
    · simp
  let φ := algebraMap K[X] (FractionRing K[X])
  have hi : Function.Injective φ := IsFractionRing.injective ..
  have hy : φ y ≠ 0 := by rw [Ne,← map_zero φ,hi.eq_iff];exact h
  apply hi
  rw [← resultant_map_map,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,
    ← pencil_scale _ _ _ _ _ _ _ _ hy,eval₂_eq_sum_range' _
      (lt_of_le_of_lt (pencil_bound ..) (Nat.lt_succ_self e)),mul_sum,map_sum]
  refine sum_congr rfl ?_
  intro i hi'
  have he : φ y^i * φ y^(e-i) = φ y^e := by
    rw [← pow_add,add_tsub_cancel_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi'))]
  rw [map_mul,map_mul,map_pow,map_pow,div_pow,← he]
  field_simp

theorem pencil_at (P A D : K[X][X]) (e d : ℕ) (x : K[X]) :
    (pencil P A D e d).eval x = resultant P (C x*D-A) e d := by
  let φ := evalRingHom x
  have he : φ.comp C=RingHom.id _ := by apply RingHom.ext;intro y;exact eval_C
  change φ (resultant _ _ _ _) = _
  rw [← resultant_map_map,Polynomial.map_sub,Polynomial.map_mul,map_C,Polynomial.map_map,
    Polynomial.map_map,Polynomial.map_map,he]
  rw [Polynomial.map_id,Polynomial.map_id,Polynomial.map_id,show φ «X»=x from eval_X]

theorem parcel (h : ∀ j,(pencil P A D e d).coeff j∈cover G n)
    (hu : U.natDegree≤w) (hv : V.natDegree≤w) :
    resultant P (C U*D-C V*A) e d ∈ cover G (n+e*w) := by
  rw [resultant_homog]
  exact cover_homog h _ hu hv

theorem parcel_pencil [Infinite K] (h : ∀ j,(pencil P A D e d).coeff j∈cover G n)
    (hu : U.natDegree≤w) (hv : V.natDegree≤w) :
    ∀ j,(pencil P A (C U*D-C V*A) e d).coeff j∈cover G (n+e*w) := by
  apply coeff_space _ (Set.infinite_univ (α:=K))
  intro x _
  rw [pencil_at]
  have h₁ : (C x*U).natDegree≤w := (natDegree_C_mul_le ..).trans hu
  have h₂ : (C x*V+1).natDegree≤w := (natDegree_add_le ..).trans
    (max_le ((natDegree_C_mul_le ..).trans hv) (by simp))
  have he : C (C x)*(C U*D-C V*A)-A =
      C (C x*U)*D-C (C x*V+1)*A := by rw [map_mul,map_add,map_mul,map_one];ring
  rw [he]
  exact parcel h h₁ h₂

end
end
section
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Koala29.Contact.Syl
open QuadTaylor.Singular.Fine.Arrow.Origin
section
variable {k : Type} [Field k] {P A : (Frozen k)[X][X]} {e d n w : ℕ}
    {V : (Frozen k)[X]} {a b : k}
open scoped Classical
local notation "mc" => MvPolynomial.C
local notation "mx" => MvPolynomial.X
set_option maxHeartbeats 1500000
def slide (k : Type) [Field k] (a : k) : MvPolynomial (Fin 4) k →+* MvPolynomial (Fin 4) k :=
  MvPolynomial.eval₂Hom mc ![mx 0,mx 1,mx 2+mc (-a),mx 3]

theorem slide_lift (a : k) :
    ∃ σ : Frozen k →+* Frozen k, (∀x,σ (incl k x)=incl k x) ∧
      ∀F : MvPolynomial (Fin 4) k,(polar k F).map (mapRingHom σ) = polar k (slide k a F) := by
  let move : Salt k →+* Salt k := MvPolynomial.eval₂Hom mc ![mx 0+mc (-a),mx 1]
  let undo' : Salt k →+* Salt k := MvPolynomial.eval₂Hom mc ![mx 0+mc a,mx 1]
  have h : undo'.comp move = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
    · simp [move,undo',sub_eq_add_neg]
    · fin_cases i <;>simp [move,undo',sub_eq_add_neg]
  have hi : Function.Injective move := Function.LeftInverse.injective
    (show Function.LeftInverse undo' move from fun f => DFunLike.congr_fun h f)
  let φ := algebraMap (Salt k) (Frozen k)
  have hi' : Function.Injective (φ.comp move) :=
    (IsFractionRing.injective (Salt k) (Frozen k)).comp hi
  let σ : Frozen k →+* Frozen k := IsFractionRing.lift hi'
  have hm (f : Salt k) : σ (φ f)=φ (move f) := IsFractionRing.lift_algebraMap hi' f
  have hx (x : k) : σ (incl k x)=incl k x := by
    change σ (φ (mc x)) = φ (mc x)
    rw [hm];simp [move]
  have h₀ : σ (φ (mx 0)) = φ (mx 0)+incl k (-a) := by rw [hm];simp [move,φ,incl]
  have h₁ : σ (φ (mx 1)) = φ (mx 1) := by rw [hm];simp [move]
  refine ⟨σ,hx,?_⟩
  have he : (mapRingHom (mapRingHom σ)).comp (polar k) = (polar k).comp (slide k a) := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
    · simp [polar,slide,hx]
    · unfold φ at h₀ h₁
      fin_cases i <;>simp [polar,slide,h₀,h₁,MvPolynomial.eval₂_sub]
      change _=polar k (-mc a)
      rw [map_neg]; simp [polar]
  exact fun F => DFunLike.congr_fun he F

def drift (k : Type) [Field k] (F : MvPolynomial (Fin 4) k) : (Frozen k)[X][X] :=
  polar k (nudge k F)-polar k F

theorem slide_affine (a : k) (F : MvPolynomial (Fin 4) k) (h : MvPolynomial.degreeOf 2 F ≤ 1) :
    polar k (slide k a F) = polar k F-C (C (incl k a))*drift k F := by
  have hs : slide k a F = F - mc a * (nudge k F-F) := by
    rw [MvPolynomial.as_sum F,map_sum,map_sum,← sum_sub_distrib,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hk := (MvPolynomial.monomial_le_degreeOf 2 hm).trans h
    rcases (by omega : m 2=0 ∨ m 2=1) with hh|hh <;>
      simp [MvPolynomial.monomial_eq,nudge,slide,MvPolynomial.eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four,hh] <;> ring
  rw [hs,map_sub,map_mul,map_sub,drift]
  simp [polar]

end
section
variable {k : Type} [Field k] {P A : (Frozen k)[X][X]} {e d n w : ℕ}
    {V U : (Frozen k)[X]} {a b : k}
open scoped Classical
set_option maxHeartbeats 1500000
def fixedPlane (k : Type) [Field k] (P₀ : k[X][X]) : (Frozen k)[X][X] :=
  P₀.map (mapRingHom (incl k))

theorem fixed_map {σ : Frozen k →+* Frozen k} (hσ : ∀x,σ (incl k x)=incl k x) (G : k[X]) :
    (G.map (incl k)).map σ = G.map (incl k) := by
  rw [Polynomial.map_map]
  exact congrArg (fun f => G.map f) (RingHom.ext hσ)

theorem fixed_plane_map {σ : Frozen k →+* Frozen k} (hσ : ∀x,σ (incl k x)=incl k x)
    (P₀ : k[X][X]) : (fixedPlane k P₀).map (mapRingHom σ) = fixedPlane k P₀ := by
  apply Polynomial.ext; intro j
  simp only [fixedPlane,coeff_map]
  exact fixed_map hσ _

theorem axis_cover (σ : Frozen k →+* Frozen k) (hσ : ∀x,σ (incl k x)=incl k x)
    (P₀ : k[X][X]) (G : k[X]) (A : (Frozen k)[X][X])
    (hg : G.map (incl k) ∣ resultant (fixedPlane k P₀) A e d) :
    resultant (fixedPlane k P₀) (A.map (mapRingHom σ)) e d ∈
      cover (G.map (incl k)) (resultant (fixedPlane k P₀) A e d).natDegree := by
  rw [← fixed_plane_map hσ P₀,resultant_map_map,fixed_plane_map hσ]
  refine cover_iff.mpr ⟨?_,natDegree_map_le⟩
  have h := map_dvd (mapRingHom σ) hg
  rw [show mapRingHom σ (G.map (incl k))=G.map (incl k) from fixed_map hσ G] at h
  exact h

theorem axis_coeff [Infinite k] (P₀ : k[X][X]) (G : k[X]) (F : MvPolynomial (Fin 4) k)
    (h : MvPolynomial.degreeOf 2 F ≤ 1)
    (hg : G.map (incl k) ∣ resultant (fixedPlane k P₀) (polar k F) e d) :
    ∀ j,(pencil (fixedPlane k P₀) (polar k F) (drift k F) e d).coeff j ∈
      cover (G.map (incl k)) (resultant (fixedPlane k P₀) (polar k F) e d).natDegree := by
  apply coeff_space _ (Set.infinite_range_of_injective (incl k).injective)
  rintro x ⟨a,rfl⟩
  obtain ⟨σ,hσ,hmap⟩ := slide_lift a
  have he := axis_cover σ hσ P₀ G _ hg
  rw [hmap,slide_affine _ _ h] at he
  rw [pencil_at]
  have hz : C (C (incl k a))*drift k F - polar k F =
      C (-1) * (polar k F-C (C (incl k a))*drift k F) := by rw [map_neg,map_one];ring
  rw [hz,resultant_C_mul_right]
  have hh := Submodule.smul_mem _
    ((-1:Frozen k)^e) he
  rwa [smul_eq_C_mul,map_pow,map_neg,map_one] at hh

end
end
section
open Polynomial Finset Koala29.Contact.Syl
variable {K : Type} [Field K] {P A D E : K[X][X]} {e d n w : ℕ}
    {U V G : K[X]} {a b : K}
open scoped Classical
set_option maxHeartbeats 1400000
theorem ordinary_wedge
    (hA : Koala29.Contact.Syl.ordinary (C «X» * A-«X»*(C U * P)) (n+1))
    (hD : Koala29.Contact.Syl.ordinary (C «X» * D-«X»*(C V * P)) (n+1)) :
    Koala29.Contact.Syl.ordinary (C U * D-C V * A) n := by
  have he : C «X»*(C U*D-C V*A) =
      C U*(C «X»*D-«X»*(C V*P))-C V*(C «X»*A-«X»*(C U*P)) := by ring
  have hc : Koala29.Contact.Syl.ordinary (C «X»*(C U*D-C V*A)) (n+1) := by
    rw [he]
    intro j
    rw [coeff_sub,coeff_C_mul,coeff_C_mul]
    exact dvd_sub (dvd_mul_of_dvd_right (hD j) _) (dvd_mul_of_dvd_right (hA j) _)
  intro j
  by_cases hh : j≤n
  · have h := hc j
    rw [show n+1-j=n-j+1 by omega,pow_succ',coeff_C_mul,mul_dvd_mul_iff_left X_ne_zero] at h
    exact h
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact one_dvd _

theorem axis_moved {σ : K →+* K} (ha : σ a=a) (hb : σ b=b)
    (hP : P.map (mapRingHom σ)=P) (hG : G.map σ=G)
    (h : Koala29.Contact.Syl.ordinary (C «X» * moved a b A-«X»*moved a b (C (G*U)*P)) (n+1)) :
    Koala29.Contact.Syl.ordinary (moved a b (C U*A.map (mapRingHom σ)-C (U.map σ)*A)) n := by
  have hv := Directions.crossed_map σ ha hb h
  rw [Polynomial.map_mul,map_C,hP] at hv
  have hi : (mapRingHom σ) (G*U) = G*U.map σ := by
    change (G*U).map σ=_
    rw [Polynomial.map_mul,hG]
  rw [hi] at hv
  have he (L : K[X]) : moved a b (C (G*L)*P) =
      C (taylor a L)*moved a b (C G*P) := by
    rw [show C (G*L)*P=C L*(C G*P) by rw [map_mul];ring,map_mul,moved_cast]
  rw [he] at h hv
  rw [map_sub,map_mul,map_mul,moved_cast,moved_cast]
  exact ordinary_wedge h hv

theorem axis_toll_base [Infinite K] {ι : Type*} {I : Finset ι}
    {site value : ι → K} {μ : ι → ℕ}
    (he : e≠0) (hp : P.natDegree≤e) (hf : P.IsPrimitive)
    (ha : A.natDegree≤d) (hd : D.natDegree≤d) (hn : resultant P D e d ≠ 0)
    (hg : ∀ j,(pencil P A D e d).coeff j∈cover G n)
    (hU : U≠0) (hi : Set.InjOn site ↑I)
    (hm : ∀ i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) A) (μ i-1) ∧
      (0<μ i → Koala29.Contact.Syl.ordinary (C «X»*moved (site i) (value i) A-«X»*moved (site i) (value i) (C U * P)) (μ i+1)) ∧
      Koala29.Contact.Syl.ordinary (moved (site i) (value i) D) (μ i)) :
    (I.filter fun i => eligible P U (site i) (value i) (μ i)).card + G.natDegree ≤ n := by
  refine (pencil_toll he hp hf ha hd hn ?_ hU hi hm).trans ?_
  · rw [C_dvd_iff_dvd_coeff]
    exact fun j => (cover_iff.mp (hg j)).1
  rw [← pencil_coeff P A D e d]
  exact (cover_iff.mp (hg e)).2

end
section
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Koala29.Contact.Syl
section
open QuadTaylor.Singular.Fine.Arrow.Origin
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {e d n w : ℕ}
    {U : (Frozen k)[X]} {G F : k[X]} {A B : MvPolynomial (Fin 4) k}
open scoped Classical
set_option maxHeartbeats 1700000
def angular (k : Type) [Field k] (A B : MvPolynomial (Fin 4) k) (e : ℕ) :
    (Frozen k)[X][X] :=
  C ((polar k B).coeff e) * polar k (nudge k A) -
    C ((polar k (nudge k B)).coeff e) * polar k A

theorem angular_factor (hB : polar k B=C (F.map (incl k)*U)*fixedPlane k P₀)
    {σ : Frozen k →+* Frozen k} (hσ : ∀x,σ (incl k x)=incl k x)
    (hm : ∀L : MvPolynomial (Fin 4) k, (polar k L).map (mapRingHom σ)=polar k (nudge k L))
    (e : ℕ) :
    C U*polar k (nudge k A)-C (U.map σ)*polar k A ∣ angular k A B e := by
  refine ⟨C (F.map (incl k))*C ((fixedPlane k P₀).coeff e),?_⟩
  have hv : (mapRingHom σ) (F.map (incl k)*U)=F.map (incl k)*U.map σ := by
    change (F.map (incl k)*U).map σ=_
    rw [Polynomial.map_mul,fixed_map hσ]
  rw [angular,← hm B,hB,Polynomial.map_mul,map_C,fixed_plane_map hσ,hv,
    coeff_C_mul,coeff_C_mul,map_mul,map_mul,map_mul,map_mul]
  ring

variable {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}


end
section
variable {k : Type} [Field k] {P : (Frozen k)[X][X]} {e c N : ℕ}
    {U : (Frozen k)[X]} {G F : k[X]} {A B : MvPolynomial (Fin 4) k}
open scoped Classical
set_option maxHeartbeats 1500000
theorem axis_weight (A : MvPolynomial (Fin 4) k) (N : ℕ)
    (ha : U≠0) (hp : P.natDegree=e+1) (hB : polar k B=C U*P) :
    ∃ z : ℕ, altitude N (law A B) = (e+2)*N+U.natDegree+z ∧ weighted P N ((e+1)*N+z) := by
  have h (j : ℕ) (hj : P.coeff j≠0) :
      U.natDegree+(P.coeff j).natDegree+(j+1)*N ≤ altitude N (law A B) := by
    have hl : (velocity k (law A B)).coeff 1=B := by simp [law]
    have hv := polar_height (law A B) N 1 j
    rw [hl,hB,coeff_C_mul,natDegree_mul ha hj] at hv
    exact hv (mul_ne_zero ha hj)
  have he : P.coeff (e+1) ≠ 0 := by
    rw [← hp,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<P.natDegree))
  have hu := h (e+1) he
  rw [show e+1+1=e+2 from rfl] at hu
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le
    (show (e+2)*N+U.natDegree≤altitude N (law A B) by omega)
  refine ⟨z,hz,fun j hj => ?_⟩
  have hh := h j hj
  rw [hz,add_mul j,one_mul,show e+2=e+1+1 from rfl,add_mul (e+1),one_mul] at hh
  omega

variable {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}

theorem scalar_places (hF : F.map (incl k)*U≠0) (hi : Set.InjOn site ↑I)
    (hu : ∀i∈I, U.eval (incl k (site i))≠0) :
    ∑ i∈I,(F.map (incl k)*U).rootMultiplicity (incl k (site i)) ≤ F.natDegree := by
  have hs : Set.InjOn (fun i => incl k (site i)) ↑I :=
    fun _ hx _ hy h => hi hx hy ((incl k).injective h)
  rw [← natDegree_map_eq_of_injective (incl k).injective (p:=F)]
  refine charge_length (left_ne_zero_of_mul hF) hs ?_
  intro i h
  rw [rootMultiplicity_mul hF,rootMultiplicity_eq_zero (show ¬U.IsRoot (incl k (site i))
    from hu i h),add_zero]
  exact pow_rootMultiplicity_dvd ..

theorem axis_disc (N : ℕ) (hc : 2*e≤c)
    (he : ((e+1:ℕ):Frozen k)≠0) (hp : P.natDegree=e+1) (hf : P.IsPrimitive)
    (hB : polar k B=C (F.map (incl k)*U)*P)
    (hn : polarDisc (e+1) P≠0)
    (hF : F.map (incl k)*U≠0) (hi : Set.InjOn site ↑I)
    (hu : ∀i∈I, U.eval (incl k (site i))≠0)
    (hμ : ∀i∈I, μ i ≤ e+3)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let H := altitude N (law A B)
    let «Y» := I.filter fun i => eligible P (F.map (incl k)*U) (incl k (site i)) (incl k (value i)) (μ i)
    (∑ i∈I,ridge c (μ i)) + c*((e+2)*N+U.natDegree) ≤ e*((e+1)*N)+c*H+3*«Y».card := by
  obtain ⟨z,hz,hw⟩ := axis_weight A N hF hp hB
  have hs : Set.InjOn (fun i => incl k (site i)) ↑I :=
    fun _ hx _ hy h => hi hx hy ((incl k).injective h)
  have hd := ridge_total (μ:=μ) (value:=fun i => incl k (value i)) hc hF hp hf he hw hn hs
    (fun i h => by
      obtain ⟨_,hb,hh⟩ := center_contact_pow (ht i h)
      rw [hB] at hb hh
      exact ⟨hμ i h,hb,vertical_contact hh⟩)
  have hv := Nat.mul_le_mul_left c (scalar_places hF hi hu)
  have hh := Nat.mul_le_mul_right z hc
  rw [natDegree_mul (left_ne_zero_of_mul hF) (right_ne_zero_of_mul hF),natDegree_map] at hz
  dsimp only
  rw [hz]
  linarith only [hd,hv,hh]

end
end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e c N : ℕ}
    {U : (Frozen k)[X]} {G F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
set_option maxHeartbeats 1500000
end
end
section
open Polynomial Finset Koala29.Contact.Syl UniqueFactorizationMonoid
variable {K k : Type} [Field K] [Field k] {P Q U V G H : K[X]} {m e d : ℕ}
open scoped Classical
set_option maxHeartbeats 1500000
theorem peel_fixed (H : K[X]) (hp : P≠0) :
    ∃ G V : K[X], P=G*V ∧ IsRelPrime V H ∧ ∃ n : ℕ,G∣H^n := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit a hu => exact ⟨1,a,by simp,hu.isRelPrime_left,0,by simp⟩
  | mul a i ha hi ih =>
    obtain ⟨G,V,rfl,hv,n,hn⟩ := ih ha
    by_cases h : i∣H
    · exact ⟨i*G,V,by ring,hv,n+1,by rw [pow_succ']; exact mul_dvd_mul h hn⟩
    have hx : IsRelPrime i H := hi.isRelPrime_iff_not_dvd.mpr h
    exact ⟨G,i*V,by ring,hx.mul_left hv,n,hn⟩

theorem repeated_dvd [Infinite k] (hH : H≠0)
    (g : k → K[X]) (hd : ∀ x,g x∣H) :
    ∃ V : K[X], ∃ M : Set k, M.Infinite ∧
      ∀ x∈M,V∣g x ∧ V.natDegree=(g x).natDegree := by
  let T := (normalizedFactors H).powerset.toFinset
  have hg (x : k) : g x≠0 := ne_zero_of_dvd_ne_zero hH (hd x)
  have hv (x : k) : normalizedFactors (g x) ∈ T := by
    rw [show T=(normalizedFactors H).powerset.toFinset by rfl,Multiset.mem_toFinset,
      Multiset.mem_powerset]
    exact (dvd_iff_normalizedFactors_le_normalizedFactors (hg x) hH).mp (hd x)
  let f (x : k) : ↥T := ⟨_,hv x⟩
  obtain ⟨y,hy⟩ := Finite.exists_infinite_fiber f
  refine ⟨y.val.prod, f ⁻¹' {y},Set.infinite_coe_iff.mp hy,?_⟩
  intro x hx
  change f x=y at hx
  rw [← hx]
  obtain ⟨h₁,h₂⟩ := (prod_normalizedFactors (hg x)).dvd_dvd
  exact ⟨h₁,le_antisymm (natDegree_le_of_dvd h₁ (hg x))
    (natDegree_le_of_dvd h₂ (ne_zero_of_dvd_ne_zero (hg x) h₁))⟩

theorem red_dvd {P A D : K[X][X]} (hp : Q∣U) (hr : Q∣resultant P A e d) :
    Q ∣ resultant P (C U*D - C V*A) e d := by
  let φ := Ideal.Quotient.mk (Ideal.span ({Q} : Set K[X]))
  have h (R : K[X]) : Q∣R ↔ φ R=0 := by
    rw [show φ = Ideal.Quotient.mk (Ideal.span ({Q} : Set K[X])) by rfl,
      Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  rw [h,← resultant_map_map,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,map_C,
    map_C,(h _).mp hp,map_zero,zero_mul,zero_sub,← neg_mul,← map_neg,resultant_C_mul_right,
    resultant_map_map,(h _).mp hr,mul_zero]

end
section
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Koala29.Contact.Syl
open QuadTaylor.Singular.Fine.Arrow.Origin
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {a : k}
    {σ : Frozen k →+* Frozen k} {A B : MvPolynomial (Fin 4) k}
    {H G : (Frozen k)[X]} {e d n : ℕ}
open scoped Classical
set_option maxHeartbeats 1500000
def Slides (σ : Frozen k →+* Frozen k) (a : k) : Prop :=
  (∀x,σ (incl k x)=incl k x) ∧
  ∀F : MvPolynomial (Fin 4) k,(polar k F).map (mapRingHom σ) = polar k (slide k a F)

theorem slide_nudge (a : k) (F : MvPolynomial (Fin 4) k) :
    slide k a (nudge k F) = slide k (a-1) F := by
  have he : (slide k a).comp (nudge k) = slide k (a-1) := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_)
    · simp [slide,nudge]
    · fin_cases i <;> simp [slide,nudge] <;> ring
  exact DFunLike.congr_fun he F

theorem drift_invariant (hσ : Slides σ a) (h : MvPolynomial.degreeOf 2 A ≤ 1) :
    (drift k A).map (mapRingHom σ)=drift k A := by
  conv => lhs; arg 2; unfold drift
  rw [Polynomial.map_sub,hσ.2,hσ.2,slide_nudge,slide_affine _ _ h,slide_affine _ _ h,
    map_sub,map_one,map_sub,map_one,map_sub,map_one]
  ring

theorem angular_drift (k : Type) [Field k] (A B : MvPolynomial (Fin 4) k) (e : ℕ) :
    angular k A B e = C ((polar k B).coeff e)*drift k A-C ((drift k B).coeff e)*polar k A := by
  rw [angular,drift,drift,coeff_sub,map_sub]
  ring

theorem angular_invariant (hσ : Slides σ a)
    (ha : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1) (e : ℕ) :
    (angular k A B e).map (mapRingHom σ)=angular k A B e := by
  rw [angular_drift,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,
    ← coeff_map (mapRingHom σ),← coeff_map (mapRingHom σ),drift_invariant hσ ha,drift_invariant hσ hb,hσ.2,hσ.2,
    slide_affine _ _ ha,slide_affine _ _ hb,coeff_sub,coeff_C_mul,map_sub,map_mul]
  ring

theorem stable_axis_coeff [Infinite k] (P₀ : k[X][X]) (A : MvPolynomial (Fin 4) k)
    (h : MvPolynomial.degreeOf 2 A ≤ 1)
    (hg : G ∣ resultant (fixedPlane k P₀) (polar k A) e d)
    (hn : H≠0) (hH : ∀ (a : k) (σ), Slides σ a → H.map σ=H)
    (hv : G∣H^n) :
    ∃ V : (Frozen k)[X], V.natDegree=G.natDegree ∧
      ∀ j,(pencil (fixedPlane k P₀) (polar k A) (drift k A) e d).coeff j ∈
        cover V (resultant (fixedPlane k P₀) (polar k A) e d).natDegree := by
  have hs (a : k) : ∃ σ, Slides σ a := slide_lift a
  choose s hs using hs
  have hd (x : k) : G.map (s x) ∣ H^n := by
    have ht := map_dvd (mapRingHom (s x)) hv
    rw [map_pow,show (mapRingHom (s x)) H=H from hH x _ (hs x)] at ht
    exact ht
  obtain ⟨V,M,hM,hm⟩ := repeated_dvd (pow_ne_zero n hn) _ hd
  obtain ⟨x,hx⟩ := hM.nonempty
  refine ⟨V,(hm x hx).2.trans (natDegree_map _),?_⟩
  apply coeff_space _ (hM.image (incl k).injective.injOn)
  rintro t ⟨a,ha,rfl⟩
  have h₀ := map_dvd (mapRingHom (s a)) hg
  rw [← resultant_map_map,fixed_plane_map (hs a).1,(hs a).2,slide_affine _ _ h] at h₀
  have h₁ := natDegree_map_le (f:=s a) (p:=resultant (fixedPlane k P₀) (polar k A) e d)
  change ((mapRingHom (s a)) _).natDegree ≤ _ at h₁
  rw [← resultant_map_map,fixed_plane_map (hs a).1,(hs a).2,slide_affine _ _ h] at h₁
  have hh := Submodule.smul_mem _ ((-1:Frozen k)^e)
    (cover_iff.mpr ⟨(hm a ha).1.trans h₀,h₁⟩)
  rw [pencil_at]
  have hz : C (C (incl k a))*drift k A - polar k A =
      C (-1) * (polar k A-C (C (incl k a))*drift k A) := by rw [map_neg,map_one];ring
  rw [hz,resultant_C_mul_right]
  rwa [smul_eq_C_mul,map_pow,map_neg,map_one] at hh

end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {e d n w : ℕ}
    {U : (Frozen k)[X]} {F : k[X]} {G H : (Frozen k)[X]} {A B : MvPolynomial (Fin 4) k}
open scoped Classical
variable {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
set_option maxHeartbeats 1700000
theorem stable_toll [Infinite k] (he : e≠0) (hp : (fixedPlane k P₀).natDegree=e)
    (hf : (fixedPlane k P₀).IsPrimitive) (ha : (polar k A).natDegree≤d)
    (h : MvPolynomial.degreeOf 2 A ≤ 1)
    (hB : polar k B=C (F.map (incl k)*U)*fixedPlane k P₀)
    (hn : IsRelPrime (fixedPlane k P₀) (angular k A B e))
    (hH : H≠0) (hS₀ : ∀ (a : k) (σ), Slides σ a → H.map σ=H)
    (hw : G∣H^n) (hg : G ∣ resultant (fixedPlane k P₀) (polar k A) e d)
    (hu : F.map (incl k)*U ≠ 0) (hi : Set.InjOn site ↑I)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    (I.filter fun i => eligible (fixedPlane k P₀) (F.map (incl k)*U)
      (incl k (site i)) (incl k (value i)) (μ i)).card + G.natDegree ≤
      (resultant (fixedPlane k P₀) (polar k A) e d).natDegree + e*U.natDegree := by
  letI : Infinite (Frozen k) := Infinite.of_injective _ (incl k).injective
  obtain ⟨σ,hσ,hm⟩ := nudge_lift k
  let D := C U*polar k (nudge k A)-C (U.map σ)*polar k A
  have hd : D.natDegree≤d := by
    unfold D
    rw [← hm]
    exact (natDegree_sub_le ..).trans (max_le
      ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha))
      ((natDegree_C_mul_le ..).trans ha))
  have hfree : IsRelPrime (fixedPlane k P₀) D :=
    fun _ hx hy => hn hx (hy.trans (angular_factor hB hσ hm e))
  have hv : resultant (fixedPlane k P₀) D e d ≠ 0 := by
    rw [← hp]
    exact Koala29.Contact.resultant_ne_of_isRelPrime (by omega) hd hfree
  have hW : (U.map σ-U).natDegree ≤ U.natDegree :=
    (natDegree_sub_le ..).trans (max_le natDegree_map_le le_rfl)
  obtain ⟨V,hv',hG⟩ := stable_axis_coeff P₀ A h hg hH hS₀ hw
  have hg' := parcel_pencil hG le_rfl hW (U:=U)
  have he' : C U*drift k A-C (U.map σ-U)*polar k A=D := by
    rw [Tensor.drift,map_sub]
    unfold D
    ring
  rw [he'] at hg'
  have hS : Set.InjOn (fun i => incl k (site i)) ↑I :=
    fun _ hx _ hy h => hi hx hy ((incl k).injective h)
  rw [← hv']
  apply axis_toll_base he hp.le hf ha hd hv hg' hu hS
  intro i hI
  obtain ⟨h₀,_,h₁⟩ := center_contact_pow (ht i hI)
  rw [hB] at h₁
  refine ⟨h₀,fun hx => by simpa [show μ i-1+2=μ i+1 by omega] using h₁ hx,?_⟩
  by_cases ht₀ : μ i=0
  · rw [ht₀]
    exact ordinary_zero _
  have hc := h₁ (by omega)
  rw [show μ i-1+2=μ i+1 by omega] at hc
  unfold D
  rw [← hm A]
  exact axis_moved (hσ _) (hσ _) (fixed_plane_map hσ _) (fixed_map hσ _) hc

end
end
section
open Polynomial Finset Koala29.Contact.Syl
section
variable {K : Type} [Field K] {P Q : K[X][X]} {e u w t c : ℕ}
    {U V : K[X]} {a b : K}
open scoped Classical
set_option maxHeartbeats 1400000
private theorem fixed_active (hc : 2*e≤c) (hg : w≤e+2) (ht : t≠0) :
    c+(w-2)*(w-1) ≤ c*t+(w-t-1)*(w-t) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  clear ht
  induction s with
  | zero => rw [Nat.succ_eq_add_one,zero_add,mul_one,show w-1-1=w-2 by omega]
  | succ s ih =>
    apply ih.trans
    simp only [Nat.succ_eq_add_one]
    rw [mul_add c (s+1),mul_one]
    have he : w-(s+1)-1=w-(s+1+1) := by omega
    rw [he]
    by_cases ha : w-(s+1)=0
    · rw [ha,mul_zero]
      omega
    by_cases hb : w-(s+1+1)=0
    · rw [hb,zero_mul,mul_zero]
      omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hb
    have h₁ : w-(s+1)=j+2 := by omega
    rw [hj,h₁,Nat.succ_eq_add_one,Nat.add_sub_cancel]
    have hh : j+1 ≤ e := by omega
    nlinarith


def peak (e u : ℕ) : ℕ :=
  if e<u then 3*e+(u-3)*(u-2) else ridge (3*e) u+(if u=e then 2 else 0)

theorem peak_fixed (e u : ℕ) (he : 2≤e) :
    peak e u ≤ 3*e+(u-1-2)*(u-1-1) := by
  unfold peak
  split
  · rw [show u-1-2=u-3 by omega,show u-1-1=u-2 by omega]
  split
  · rename_i hu
    subst u
    unfold ridge
    dsimp only
    have h : (e-1-1)*(e-1)+6≤3*e+(e-1-2)*(e-1-1) := by
      by_cases h : e=2
      · subst e
        decide
      have h₀ : e-1=e-1-2+2 := by omega
      have h₁ : e-1-1=e-2 := by omega
      rw [h₁,h₀,show e-1-2+2-2=e-1-2 by omega]
      nlinarith [show e-2+2=e by omega]
    omega
  unfold ridge
  dsimp only
  omega

def summit (U : K[X]) (a : K) (e u : ℕ) : Prop :=
  U.rootMultiplicity a=0 ∧ u=e

theorem local_peak (he : 1≤e) (hu : u≤e+4)
    (hU : U≠0) (hd : P.natDegree=e+1) (hf : P.IsPrimitive)
    (ho : Koala29.Contact.Syl.ordinary (moved a b (C U * P)) (u-1)) (hv : vertical_order (moved a b (C U * P)) u) :
    («X» : K[X])^(peak (e+1) u - (3*(e+1)*U.rootMultiplicity a+
      (if eligible P U a b u then 3 else 0)+(if summit U a (e+1) u then 2 else 0))) ∣
      polarDisc (e+1) (moved a b P) := by
  rw [map_mul,moved_cast] at ho hv
  have h := ordinary_scalar hU ho
  have hd' : (moved a b P).natDegree≤e+1 := by rw [moved_natDegree,hd]
  by_cases hz : U.rootMultiplicity a=0
  · rw [hz,Nat.sub_zero] at h
    have hh := vertical_scalar hU hv hz
    have hle := vertical_cap hd' (prim_moved hf a b) hh
    have dx := free_disc (3*(e+1)) hd' (prim_moved hf a b) h hh
    refine dvd_trans (pow_dvd_pow _ ?_) dx
    simp only [eligible,summit,hz,true_and,mul_zero,zero_add,peak,if_neg (not_lt.mpr hle)]
    omega
  have hw := ordinary_cap hd' (prim_moved hf a b) h
  have hx := polarDisc_order (e:=e) (t:=u-1-U.rootMultiplicity a) le_rfl hw
    (by omega) h (fun i hi => (dvd_pow_self _ (by omega : u-1-U.rootMultiplicity a-i≠0)).trans (h i))
  refine dvd_trans (pow_dvd_pow _ ?_) hx
  have hl := fixed_active (w:=u-1) (e:=e+1) (c:=3*(e+1)) (by omega) (by omega) hz
  have hm := peak_fixed (e+1) u (by omega)
  omega

variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι → ℕ} {N z : ℕ}

theorem peak_total (he1 : 1≤e)
    (hU : U≠0) (hd : P.natDegree=e+1) (hf : P.IsPrimitive)
    (he : ((e+1:ℕ):K)≠0) (hw : weighted P N ((e+1)*N+z))
    (hn : polarDisc (e+1) P ≠ 0) (hi : Set.InjOn site ↑I)
    (hm : ∀ i∈I, μ i≤e+4 ∧ Koala29.Contact.Syl.ordinary (moved (site i) (value i) (C U * P)) (μ i-1) ∧
      vertical_order (moved (site i) (value i) (C U * P)) (μ i)) :
    (∑ i∈I,peak (e+1) (μ i)) ≤ e*((e+1)*N+2*z) +
      3*(e+1)*(∑ i∈I,U.rootMultiplicity (site i)) +
      3*(I.filter fun i => eligible P U (site i) (value i) (μ i)).card +
      2*(I.filter fun i => summit U (site i) (e+1) (μ i)).card := by
  let r (i : ι) := peak (e+1) (μ i)
  let s (i : ι) := 3*(e+1)*U.rootMultiplicity (site i)
  let t (i : ι) := if eligible P U (site i) (value i) (μ i) then 3 else 0
  let j (i : ι) := if summit U (site i) (e+1) (μ i) then 2 else 0
  let d (i : ι) := r i-(s i+t i+j i)
  have hx : ∑ i∈I,d i ≤ e*((e+1)*N+2*z) := by
    refine (charge_length hn hi ?_).trans (polarDisc_height hw)
    intro i h
    obtain ⟨hu,ho,hv⟩ := hm i h
    rw [← xd_taylor,← polarDisc_moved (site i) (value i) hd he]
    exact local_peak he1 hu hU hd hf ho hv
  have hs : ∑ i∈I,s i = 3*(e+1)*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = 3*(I.filter fun i => eligible P U (site i) (value i) (μ i)).card := by
    unfold t
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  have hj : ∑ i∈I,j i = 2*(I.filter fun i => summit U (site i) (e+1) (μ i)).card := by
    unfold j
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  rw [← hs,← ht,←hj]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hx _) _) _)
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold d r;omega

end
section
variable {K : Type} [Field K] {P Q R : K[X][X]} {e d u N z H : ℕ}
  {U : K[X]} {a b : K}
open scoped Classical
set_option maxHeartbeats 1500000
theorem center_line (hp : P.natDegree=e+1) (he : ((e+1:ℕ):K)≠0) :
    (hasseDeriv e P).natDegree=1 := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_hasseDeriv_le P e).trans (by omega)) ?_
  rw [hasseDeriv_coeff,add_comm 1,Nat.choose_succ_self_right,← C_eq_natCast]
  apply mul_ne_zero (C_ne_zero.mpr he)
  rw [←hp,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<P.natDegree))

theorem center_weight (hw : weighted P N ((e+1)*N+z)) :
    weighted (hasseDeriv e P) N (1*N+z) := by
  intro j hj
  rw [hasseDeriv_coeff] at hj ⊢
  have hh := hw (j+e) (right_ne_zero_of_mul hj)
  apply le_trans (Nat.add_le_add_right natDegree_mul_le _)
  rw [natDegree_natCast,zero_add]
  rw [add_mul e,add_mul j] at hh
  omega

theorem center_pass (hv : vertical_order (moved a b P) (e+1)) :
    Koala29.Contact.Syl.ordinary (moved a b (hasseDeriv e P)) 1 := by
  intro j
  by_cases hj : j=0
  · rw [hj,Nat.sub_zero,pow_one,moved_def,taylor_coeff_zero,← hasseDeriv_map,← taylor_coeff]
    exact hv e (by omega)
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact one_dvd _

theorem line_prim_irred (hr : R.natDegree=1) (hp : R.IsPrimitive) : Irreducible R := by
  have hn := ne_zero_of_natDegree_gt (by omega : 0<R.natDegree)
  have hd (P : K[X][X]) (h : P∣R) (he : P.natDegree=0) : IsUnit P := by
    rw [eq_C_of_natDegree_eq_zero he] at h ⊢
    exact isUnit_C.mpr (hp _ h)
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu;omega,?_⟩
  intro A B hab
  have h₀ : A*B≠0 := hab ▸ hn
  have hw := natDegree_mul (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)
  rw [← hab] at hw
  by_cases ha : A.natDegree=0
  · exact Or.inl (hd A (by rw [hab];exact dvd_mul_right ..) ha)
  exact Or.inr (hd B (by rw [hab];exact dvd_mul_left ..) (by omega))

theorem line_pair (hr : R.natDegree=1) (hp : P.natDegree≤e) (hq : Q.natDegree≤d)
    (hc : IsRelPrime P Q) :
    resultant R P R.natDegree e≠0 ∨ resultant R Q R.natDegree d≠0 := by
  have hn := ne_zero_of_natDegree_gt (by omega : 0<R.natDegree)
  have hs : R.primPart.natDegree=1 := by rw [natDegree_primPart,hr]
  have hi := line_prim_irred hs (isPrimitive_primPart R)
  have ok {T : K[X][X]} {m : ℕ} (ht : T.natDegree≤m) (hf : ¬R.primPart∣T) :
      resultant R T R.natDegree m≠0 := by
    have hh := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<R.primPart.natDegree)
      ht (hi.isRelPrime_iff_not_dvd.mpr hf)
    rw [natDegree_primPart] at hh
    nth_rw 1 [eq_C_content_mul_primPart R]
    rw [resultant_C_mul_left]
    exact mul_ne_zero (pow_ne_zero _ (mt content_eq_zero_iff.mp hn)) hh
  by_cases h : R.primPart ∣ P
  · exact Or.inr (ok hq fun hv => hi.not_isUnit (hc h hv))
  exact Or.inl (ok hp h)

variable {ι : Type*} {I : Finset ι} {site value : ι → K}

theorem line_charge (hr : R.natDegree=1) (hq : Q.natDegree≤d)
    (hn : resultant R Q R.natDegree d≠0)
    (hw : weighted R N (1*N+z)) (hx : weighted Q N (d*N+H))
    (hi : Set.InjOn site ↑I)
    (hm : ∀i∈I,Koala29.Contact.Syl.ordinary (moved (site i) (value i) R) 1 ∧ Koala29.Contact.Syl.ordinary (moved (site i) (value i) Q) u) :
    u*I.card ≤ d*N+H+d*z := by
  have hj : (∑ _i∈I,u) ≤ (resultant R Q R.natDegree d).natDegree := by
    refine charge_length hn hi ?_
    intro i h
    rw [← xd_taylor,← moved_resultant (site i) (value i) hq]
    have hd := order_resultant (show 1≤R.natDegree by omega) (hm i h).1 (hm i h).2 (q:=d)
    rwa [one_mul] at hd
  rw [sum_const,smul_eq_mul,mul_comm,hr] at hj
  have h := degree_resultant hw hx
  rw [one_mul] at h
  exact hj.trans h

end
end
section
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Koala29.Contact.Syl
section
open QuadTaylor.Singular.Fine.Arrow.Origin
variable {k : Type} [Field k] {P₀ : k[X][X]} {e d n w : ℕ}
    {U : (Frozen k)[X]} {F X₀ : k[X]} {A B : MvPolynomial (Fin 4) k}
open scoped Classical
set_option maxHeartbeats 1500000
def barrier (P₀ : k[X][X]) (A B : MvPolynomial (Fin 4) k) (X₀ : k[X]) (e d : ℕ) :
    (Frozen k)[X] :=
  let P := fixedPlane k P₀
  P.leadingCoeff * resultant P P.derivative e (e-1) * X₀.map (incl k) *
    resultant P (angular k A B e) e d

theorem barrier_stable (ha : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (P₀ : k[X][X]) (X₀ : k[X]) (e d : ℕ)
    (a : k) (σ : Frozen k →+* Frozen k) (hσ : Slides σ a) :
    (barrier P₀ A B X₀ e d).map σ=barrier P₀ A B X₀ e d := by
  have hP := fixed_plane_map hσ.1 P₀
  have hL : (mapRingHom σ) (fixedPlane k P₀).leadingCoeff=(fixedPlane k P₀).leadingCoeff := by
    rw [← leadingCoeff_map_of_injective (show Function.Injective (mapRingHom σ) from
      Polynomial.map_injective _ σ.injective),hP]
  have h₁ (D : (Frozen k)[X][X]) (n : ℕ) (hD : D.map (mapRingHom σ)=D) :
      (resultant (fixedPlane k P₀) D e n).map σ=resultant (fixedPlane k P₀) D e n := by
    change mapRingHom σ (resultant _ _ _ _) = _
    rw [← resultant_map_map,hP,hD]
  unfold barrier
  dsimp only
  rw [Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,fixed_map hσ.1,
    h₁ _ _ (angular_invariant hσ ha hb e),
    h₁ _ _ (show (derivative (fixedPlane k P₀)).map (mapRingHom σ)=_ by
      rw [← derivative_map,hP])]
  rw [show ((fixedPlane k P₀).leadingCoeff).map σ=_ from hL]

theorem angular_degree (B : MvPolynomial (Fin 4) k) (e : ℕ)
    (ha : (polar k A).natDegree≤d) : (angular k A B e).natDegree≤d := by
  obtain ⟨σ,_,hm⟩ := nudge_lift k
  rw [angular,← hm A]
  exact (natDegree_sub_le ..).trans (max_le
    ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha))
    ((natDegree_C_mul_le ..).trans ha))

theorem barrier_ne (he : e≠0) (hp : (fixedPlane k P₀).natDegree=e)
    (ha : (polar k A).natDegree≤d) (hn : IsRelPrime (fixedPlane k P₀) (angular k A B e))
    (hd : resultant (fixedPlane k P₀) (fixedPlane k P₀).derivative e (e-1) ≠ 0)
    (hx : X₀≠0) : barrier P₀ A B X₀ e d≠0 := by
  have hn' : resultant (fixedPlane k P₀) (angular k A B e) e d ≠ 0 := by
    have h := Koala29.Contact.resultant_ne_of_isRelPrime
      (show 0<(fixedPlane k P₀).natDegree by omega) (angular_degree B e ha) hn
    rwa [hp] at h
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<(fixedPlane k P₀).natDegree))) hd)
    (Polynomial.map_ne_zero hx)) hn'

theorem barrier_release {q : (Frozen k)[X]}
    (hB : polar k B=C U*fixedPlane k P₀)
    (hr : q∣resultant (fixedPlane k P₀) (polar k A) e d)
    (hh : IsRelPrime q (barrier P₀ A B X₀ e d)) :
    IsCoprime (fixedPlane k P₀).leadingCoeff q ∧
    IsCoprime (resultant (fixedPlane k P₀) (fixedPlane k P₀).derivative e (e-1)) q ∧
    IsCoprime U q ∧ IsCoprime (X₀.map (incl k)) q := by
  let P := fixedPlane k P₀
  have hG := hh.symm.isCoprime
  have h : IsRelPrime q U := by
    intro f hf hu
    refine hh hf (dvd_mul_of_dvd_right ?_ _)
    apply red_dvd _ (hf.trans hr)
    rw [hB,coeff_C_mul]
    exact dvd_mul_of_dvd_left hu _
  refine ⟨hG.of_isCoprime_of_dvd_left ?_,hG.of_isCoprime_of_dvd_left ?_,
    h.symm.isCoprime,hG.of_isCoprime_of_dvd_left ?_⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e c N : ℕ}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
set_option maxHeartbeats 1500000
section
theorem protected_axis [Infinite k] (N : ℕ)
    (he : e≠0) (hp : (fixedPlane k P₀).natDegree=e)
    (hf : (fixedPlane k P₀).IsPrimitive) (ha : (polar k A).natDegree≤d)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C (F.map (incl k)*U)*fixedPlane k P₀)
    (hn : IsRelPrime (fixedPlane k P₀) (angular k A B e))
    (hr : resultant (fixedPlane k P₀) (polar k A) e d ≠ 0)
    (hk : resultant (fixedPlane k P₀) (fixedPlane k P₀).derivative e (e-1) ≠ 0)
    (hx : X₀≠0) (hF : F.map (incl k)*U ≠ 0)
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    let «Z» := F.map (incl k)*U
    let «Y» := I.filter fun i => eligible P «Z» (incl k (site i)) (incl k (value i)) (μ i)
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) e d ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative e (e-1)) q ∧
      IsCoprime «Z» q ∧ IsCoprime (X₀.map (incl k)) q ∧
      «Y».card≤min q.natDegree (2*N) + e*U.natDegree := by
  have ho := barrier_ne he hp ha hn hk hx
  obtain ⟨G,q,hq,hH,n,hG⟩ := peel_fixed (barrier P₀ A B X₀ e d) hr
  have hv := stable_toll he hp hf ha h hB hn ho (barrier_stable h hb _ _ _ _) hG
    (show G∣resultant (fixedPlane k P₀) (polar k A) e d by rw [hq];exact dvd_mul_right ..) hF hi ht
  have hq' : q∣resultant (fixedPlane k P₀) (polar k A) e d := by
    rw [hq];exact dvd_mul_left ..
  obtain ⟨hu,hw,hz,hx'⟩ := barrier_release hB hq' hH
  refine ⟨q,ne_zero_of_dvd_ne_zero hr hq',hq',hu,hw,hz,hx',?_⟩
  rw [hq] at hr hv
  rw [natDegree_mul (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr)] at hv
  have ht := (Finset.card_filter_le I (fun i =>
    eligible (fixedPlane k P₀) (F.map (incl k)*U) (incl k (site i)) (incl k (value i)) (μ i))).trans hs
  omega

theorem protected_ridge [Infinite k] (N : ℕ)
    (he : (e:Frozen k)≠0) (hc : 3*e≤c)
    (hp : (fixedPlane k P₀).natDegree=e)
    (hf : (fixedPlane k P₀).IsPrimitive) (ha : (polar k A).natDegree≤d)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C (F.map (incl k)*U)*fixedPlane k P₀)
    (hn : IsRelPrime (fixedPlane k P₀) (angular k A B e))
    (hd : polarDisc e (fixedPlane k P₀)≠0)
    (hr : resultant (fixedPlane k P₀) (polar k A) e d ≠ 0)
    (hk : resultant (fixedPlane k P₀) (fixedPlane k P₀).derivative e (e-1) ≠ 0)
    (hx : X₀≠0) (hF : F.map (incl k)*U ≠ 0)
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hu : ∀i∈I, U.eval (incl k (site i))≠0)
    (hμ : ∀i∈I, μ i ≤ e+2)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    let «Z» := F.map (incl k)*U
    let H := altitude N (law A B)
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) e d ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative e (e-1)) q ∧
      IsCoprime «Z» q ∧ IsCoprime (X₀.map (incl k)) q ∧
      (∑ i∈I,ridge c (μ i)) + c*((e+1)*N) ≤
      (e-1)*(e*N)+c*H+3*min q.natDegree (2*N) := by
  have he₀ : e≠0 := by intro hz;rw [hz,Nat.cast_zero] at he;contradiction
  obtain ⟨q,hq,hq',h₁,h₂,h₃,h₄,h₅⟩ := protected_axis N he₀ hp hf ha h hb hB hn hr hk hx
    hF hi hs ht
  refine ⟨q,hq,hq',h₁,h₂,h₃,h₄,?_⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he₀
  have hy := axis_disc N (c:=c) (by omega) he hp hf hB hd hF hi hu hμ ht
  have h₆ := Nat.mul_le_mul_right U.natDegree hc
  rw [mul_assoc] at h₆
  dsimp only at hy ⊢
  rw [mul_add c] at hy
  rw [Nat.succ_sub_one,show a.succ+1=a+2 by rfl,show a.succ*N=(a+1)*N from rfl]
  omega

end
section
theorem extract_constants (U : (Frozen k)[X]) (hu : U≠0) :
    ∃ F : k[X], ∃ V : (Frozen k)[X], U=F.map (incl k)*V ∧
      ∀ a : k, V.eval (incl k a)≠0 := by
  let p (i : ℕ) := ∃ F : k[X], F.natDegree=i ∧ F.map (incl k)∣U
  have hz : p 0 := ⟨1,by simp,by simp⟩
  obtain ⟨F,hF,V,hV⟩ := Nat.findGreatest_spec (Nat.zero_le U.natDegree) hz
  refine ⟨F,V,hV,fun a h => ?_⟩
  let W := F*(«X»-C a)
  have hw : W.map (incl k)∣U := by
    rw [hV,show W=F*(«X»-C a) by rfl,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr h)
  have hd := natDegree_le_of_dvd hw hu
  rw [natDegree_map] at hd
  have hg := Nat.le_findGreatest (P:=p) hd ⟨W,rfl,hw⟩
  have hf : F≠0 := fun h => by simp [h] at hV;contradiction
  rw [show W=F*(«X»-C a) by rfl,natDegree_mul hf (X_sub_C_ne_zero a),
    natDegree_X_sub_C,hF] at hg
  omega

theorem protected_single [Infinite k] (N : ℕ)
    (he : (e:Frozen k)≠0) (hc : 3*e≤c)
    (hp : (fixedPlane k P₀).natDegree=e)
    (hf : (fixedPlane k P₀).IsPrimitive) (ha : (polar k A).natDegree≤d)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime (fixedPlane k P₀) (angular k A B e))
    (hd : polarDisc e (fixedPlane k P₀)≠0)
    (hr : resultant (fixedPlane k P₀) (polar k A) e d ≠ 0)
    (hk : resultant (fixedPlane k P₀) (fixedPlane k P₀).derivative e (e-1) ≠ 0)
    (hx : X₀≠0) (hF : U≠0)
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hμ : ∀i∈I, μ i ≤ e+2)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    let «Z» := U
    let H := altitude N (law A B)
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) e d ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative e (e-1)) q ∧
      IsCoprime «Z» q ∧ IsCoprime (X₀.map (incl k)) q ∧
      (∑ i∈I,ridge c (μ i)) + c*((e+1)*N) ≤
      (e-1)*(e*N)+c*H+3*min q.natDegree (2*N) := by
  obtain ⟨F,V,rfl,hV⟩ := extract_constants U hF
  exact protected_ridge N he hc hp hf ha h hb hB hn hd hr hk hx hF hi hs (fun i _ => hV _) hμ ht

end
end
end
end Aster71.Plane.Cramer.Tensor
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
section
open Polynomial Finset Koala29.Contact.Syl
section
open QuadTaylor.Singular.Fine.Arrow.Origin
open scoped Classical
set_option maxHeartbeats 1800000
theorem wedge_weight {K : Type} [Field K] {T : K[X][X]} {N H : ℕ}
    (σ : K →+* K) (U : K[X]) (hw : weighted T N H) :
    weighted (C U*T.map (mapRingHom σ)-C (U.map σ)*T) N (H+U.natDegree) := by
  intro j hj
  rw [coeff_sub,coeff_C_mul,coeff_C_mul,coeff_map] at hj ⊢
  have hn : T.coeff j≠0 := by intro hz;simp [hz] at hj
  have h := hw j hn
  change (U*(T.coeff j).map σ-U.map σ*T.coeff j).natDegree+j*N≤_
  apply le_trans (Nat.add_le_add_right (natDegree_sub_le ..) _)
  rw [← max_add_add_right]
  apply max_le
  · exact (Nat.add_le_add_right (natDegree_mul_le.trans (Nat.add_le_add_left natDegree_map_le _)) _).trans (by omega)
  exact (Nat.add_le_add_right (natDegree_mul_le.trans (Nat.add_le_add_right natDegree_map_le _)) _).trans (by omega)

variable {k : Type} [Field k] {P₀ : k[X][X]} {e d N z : ℕ}
    {U : (Frozen k)[X]} {F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}

theorem numerator_weight (A B : MvPolynomial (Fin 4) k) (N : ℕ) :
    weighted (polar k A) N (altitude N (law A B)) := by
  intro j hj
  have hl : (velocity k (law A B)).coeff 0 = -A := by simp [law]
  have hv := polar_height (law A B) N 0 j
  rw [hl,map_neg,coeff_neg,natDegree_neg,add_zero] at hv
  exact hv (neg_ne_zero.mpr hj)

theorem summit_budget [Infinite k]
    (he : ((e+1:ℕ):Frozen k)≠0) (hp : (fixedPlane k P₀).natDegree=e+1)
    (hw : weighted (fixedPlane k P₀) N ((e+1)*N+z))
    (ha : (polar k A).natDegree≤d)
    (hB : polar k B=C (F.map (incl k)*U)*fixedPlane k P₀)
    (hn : IsRelPrime (fixedPlane k P₀) (angular k A B (e+1)))
    (hF : F.map (incl k)*U≠0) (hi : Set.InjOn site ↑I)
    (hH : d*N≤altitude N (law A B))
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let J := I.filter fun i => summit (F.map (incl k)*U) (incl k (site i)) (e+1) (μ i)
    e*J.card ≤ (e+1)*N+z+(e+1)*z ∨
    (e+1)*J.card ≤ altitude N (law A B)+U.natDegree+d*z := by
  let J := I.filter fun i => summit (F.map (incl k)*U) (incl k (site i)) (e+1) (μ i)
  obtain ⟨σ,hσ,hm⟩ := nudge_lift k
  let D := C U*(polar k A).map (mapRingHom σ)-C (U.map σ)*polar k A
  have hd : D.natDegree≤d :=
    (natDegree_sub_le ..).trans (max_le
      ((natDegree_C_mul_le ..).trans (natDegree_map_le.trans ha))
      ((natDegree_C_mul_le ..).trans ha))
  have hfree : IsRelPrime (fixedPlane k P₀) D := by
    unfold D
    rw [hm A]
    exact fun _ hx hy => hn hx (hy.trans (angular_factor hB hσ hm (e+1)))
  have hS : Set.InjOn (fun i => incl k (site i)) ↑J := by
    have hy : Set.InjOn site ↑J := hi.mono (fun i h => (mem_filter.mp h).1)
    exact fun _ hx _ hy' h => hy hx hy' ((incl k).injective h)
  let R := hasseDeriv e (fixedPlane k P₀)
  have hj (i : ι) (h : i∈J) :
      Koala29.Contact.Syl.ordinary (moved (incl k (site i)) (incl k (value i)) R) 1 ∧
      Koala29.Contact.Syl.ordinary (moved (incl k (site i)) (incl k (value i)) (fixedPlane k P₀)) e ∧
      Koala29.Contact.Syl.ordinary (moved (incl k (site i)) (incl k (value i)) D) (e+1) := by
    obtain ⟨hi,hz,hu⟩ := mem_filter.mp h
    have hT := ht i hi
    rw [hu] at hT
    obtain ⟨_,hb,ht'⟩ := center_contact_pow hT
    rw [hB] at hb ht'
    have hv := vertical_contact ht'
    rw [map_mul,moved_cast] at hb hv
    have ho := ordinary_scalar hF hb
    rw [hz,Nat.sub_zero,Nat.add_sub_cancel] at ho
    have hx := ht' (by omega)
    rw [Nat.add_sub_cancel] at hx
    exact ⟨center_pass (vertical_scalar hF hv hz),ho,
      axis_moved (hσ _) (hσ _) (fixed_plane_map hσ _) (fixed_map hσ _) hx⟩
  have hR := center_line hp he
  rcases line_pair hR hp.le hd hfree with h₁|h₂
  · exact Or.inl (line_charge hR hp.le h₁ (center_weight hw) hw hS
      (value:=fun i => incl k (value i)) (fun i hi => ⟨(hj i hi).1,(hj i hi).2.1⟩))
  have hdw := wedge_weight σ U (numerator_weight A B N)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show d*N≤altitude N (law A B)+U.natDegree by omega)
  rw [hv] at hdw
  right
  rw [hv]
  exact line_charge hR hd h₂ (center_weight hw) hdw hS
    (value:=fun i => incl k (value i)) (fun i hi => ⟨(hj i hi).1,(hj i hi).2.2⟩)

end
section
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e c N : ℕ}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
set_option maxHeartbeats 1800000
theorem summit_peak [Infinite k] (N : ℕ) (he₁ : 1≤e)
    (he : ((e+1:ℕ):Frozen k)≠0) (hp : (fixedPlane k P₀).natDegree=e+1)
    (hf : (fixedPlane k P₀).IsPrimitive) (ha : (polar k A).natDegree≤d)
    (hB : polar k B=C (F.map (incl k)*U)*fixedPlane k P₀)
    (hn : IsRelPrime (fixedPlane k P₀) (angular k A B (e+1)))
    (hd : polarDisc (e+1) (fixedPlane k P₀)≠0)
    (hF : F.map (incl k)*U≠0) (hi : Set.InjOn site ↑I)
    (hu : ∀i∈I, U.eval (incl k (site i))≠0)
    (hH : d*N≤altitude N (law A B))
    (hμ : ∀i∈I, μ i ≤ e+4)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    let «Z» := F.map (incl k)*U
    let H := altitude N (law A B)
    let «Y» := I.filter fun i => eligible P «Z» (incl k (site i)) (incl k (value i)) (μ i)
    let J := I.filter fun i => summit «Z» (incl k (site i)) (e+1) (μ i)
    ∃ z : ℕ, H = (e+2)*N+(F.natDegree+U.natDegree)+z ∧
      (e*J.card ≤ (e+1)*N+z+(e+1)*z ∨ (e+1)*J.card ≤ H+U.natDegree+d*z) ∧
      (∑ i∈I,peak (e+1) (μ i)) ≤
       e*((e+1)*N+2*z)+3*(e+1)*F.natDegree+3*«Y».card+2*J.card := by
  obtain ⟨z,hz,hw⟩ := axis_weight A N hF hp hB
  rw [natDegree_mul (left_ne_zero_of_mul hF) (right_ne_zero_of_mul hF),natDegree_map] at hz
  refine ⟨z,hz,summit_budget he hp hw ha hB hn hF hi hH ht,?_⟩
  have hs : Set.InjOn (fun i => incl k (site i)) ↑I :=
    fun _ hx _ hy h => hi hx hy ((incl k).injective h)
  have hx := peak_total (μ:=μ) (value:=fun i => incl k (value i)) he₁ hF hp hf he hw hd hs
    (fun i h => by
      obtain ⟨_,hb,hh⟩ := center_contact_pow (ht i h)
      rw [hB] at hb hh
      exact ⟨hμ i h,hb,vertical_contact hh⟩)
  exact hx.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (scalar_places hF hi hu)) _) _) _)

theorem protected_peak [Infinite k] (N : ℕ) (he₁ : 2≤e)
    (he : (e:Frozen k)≠0) (hp : (fixedPlane k P₀).natDegree=e)
    (hf : (fixedPlane k P₀).IsPrimitive) (ha : (polar k A).natDegree≤d)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime (fixedPlane k P₀) (angular k A B e))
    (hd : polarDisc e (fixedPlane k P₀)≠0)
    (hr : resultant (fixedPlane k P₀) (polar k A) e d ≠ 0)
    (hk : resultant (fixedPlane k P₀) (fixedPlane k P₀).derivative e (e-1) ≠ 0)
    (hx : X₀≠0) (hF : U≠0)
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hH : d*N≤altitude N (law A B))
    (hμ : ∀i∈I, μ i ≤ e+3)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    let H := altitude N (law A B)
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) e d ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative e (e-1)) q ∧
      IsCoprime U q ∧ IsCoprime (X₀.map (incl k)) q ∧
      ∃ z c f J «Y» : ℕ, H = (e+1)*N+(f+c)+z ∧
        ( (e-1)*J ≤ e*N+z+e*z ∨ e*J ≤ H+c+d*z ) ∧
        «Y» ≤ min q.natDegree (2*N) + e*c ∧
        (∑ i∈I,peak e (μ i)) ≤ (e-1)*(e*N+2*z)+3*e*f+3*«Y»+2*J := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
  obtain ⟨F,V,rfl,hV⟩ := extract_constants U hF
  obtain ⟨q,hq,hq',h₁,h₂,h₃,h₄,h₅⟩ := protected_axis N (by omega) hp hf ha h hb hB hn hr hk hx
    hF hi hs ht
  obtain ⟨z,hz,hw,hp'⟩ := summit_peak N (by omega) he hp hf ha hB hn hd hF hi
    (fun i _ => hV _) hH hμ ht
  exact ⟨q,hq,hq',h₁,h₂,h₃,h₄,z,V.natDegree,F.natDegree,_,_,hz,hw,h₅,hp'⟩

end
section
open scoped Classical
set_option maxHeartbeats 1700000
theorem simple_axis {K : Type} [Field K] {P : K[X][X]} {e : ℕ}
    (he₁ : 2≤e) (hp : P.natDegree=e) (he : (e:K)≠0)
    (hs : IsRelPrime P P.derivative) :
    P.IsPrimitive ∧ polarDisc e P ≠ 0 ∧ resultant P P.derivative e (e-1)≠0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
  have hx := diff_degree hp he
  have hu : IsUnit (C ((n+1:ℕ):K[X]) : K[X][X]) := by
    rw [isUnit_C,← map_natCast (C : K →+* K[X]),isUnit_C]
    exact isUnit_iff_ne_zero.mpr he
  have ht : IsRelPrime P.derivative (polarTail (n+1) P) := by
    intro T hT hP
    apply (hu.isRelPrime_right.mul_right hs.symm) hT
    exact (dvd_sub_left (dvd_mul_of_dvd_right hT «X»)).mp hP
  have hm := Koala29.Contact.resultant_ne_of_isRelPrime
    (by omega : 0<P.derivative.natDegree) (tail_degree hp) ht
  have hn := Koala29.Contact.resultant_ne_of_isRelPrime
    (by omega : 0<P.natDegree) hx.le hs
  rw [hp] at hn
  rw [hx] at hm
  refine ⟨?_,hm,hn⟩
  intro f h
  apply isUnit_C.mp
  refine hs h ?_
  obtain ⟨L,hL⟩ := h
  rw [hL,derivative_C_mul]
  exact dvd_mul_right ..

variable {k : Type} [Field k] {P₀ : k[X][X]} {d e c N : ℕ}
    {U : (Frozen k)[X]} {X₀ : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}

theorem protected_iron [Infinite k]
    (he₁ : 2≤e) (he : (e:Frozen k)≠0) (hp : (fixedPlane k P₀).natDegree=e)
    (ha : (polar k A).natDegree≤d)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime (fixedPlane k P₀) (angular k A B e))
    (hr : IsRelPrime (polar k A) (polar k B))
    (hk : IsRelPrime (fixedPlane k P₀) (fixedPlane k P₀).derivative)
    (hx : X₀≠0) (hF : U≠0)
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*132162)
    (hH : d*132162≤altitude 132162 (law A B))
    (hμ : ∀i∈I, μ i ≤ e+2)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    let H := altitude 132162 (law A B)
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) e d ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative e (e-1)) q ∧
      IsCoprime U q ∧ IsCoprime (X₀.map (incl k)) q ∧
      (e=4 → d=5 → (∑ i∈I,peak 4 (μ i)) + 8590530 ≤
        1938376+13*H+3*min q.natDegree (2*132162)) ∧
      (e≠4 → (∑ i∈I,ridge (3*e) (μ i)) + 3*e*((e+1)*132162) ≤
        (e-1)*(e*132162)+3*e*H+3*min q.natDegree (2*132162)) := by
  obtain ⟨hf,hd,hm⟩ := simple_axis he₁ hp he hk
  have hr' := Koala29.Contact.resultant_ne_of_isRelPrime
    (by omega : 0<(fixedPlane k P₀).natDegree) ha
    (hr.symm.of_dvd_left (by rw [hB];exact dvd_mul_left ..))
  rw [hp] at hr'
  by_cases he' : e=4
  · obtain ⟨q,hq,hq',h₁,h₂,h₃,h₄,z,c,f,J,«Y»,hz,hw,hy,hp'⟩ :=
      protected_peak 132162 he₁ he hp hf ha h hb hB hn hd hr' hm hx hF hi hs hH
        (fun i h => (hμ i h).trans (by omega)) ht
    refine ⟨q,hq,hq',h₁,h₂,h₃,h₄,?_,fun h => (h he').elim⟩
    intro _ hd'
    rw [he',hd'] at hw
    rw [he'] at hz hy hp'
    rcases hw with hw|hw <;> omega
  obtain ⟨q,hq,hq',h₁,h₂,h₃,h₄,hh⟩ :=
    protected_single 132162 he le_rfl hp hf ha h hb hB hn hd hr' hm hx hF hi hs hμ ht
  exact ⟨q,hq,hq',h₁,h₂,h₃,h₄,fun h => (he' h).elim,fun _ => hh⟩

end
end
section
open Polynomial Finset
open scoped Classical
variable {k : Type} [Field k] {H : MvPolynomial (Fin 4) k}
set_option maxHeartbeats 1400000
theorem untagged_plane (h₂ : MvPolynomial.degreeOf 2 H=0) (h₃ : MvPolynomial.degreeOf 3 H=0) :
    ∃ P₀ : k[X][X], polar k H=fixedPlane k P₀ := by
  refine ⟨∑ u∈H.support,C (C (H.coeff u)*«X»^u 0)*«X»^u 1,?_⟩
  conv_lhs => rw [H.as_sum,map_sum]
  rw [fixedPlane,Polynomial.map_sum]
  refine sum_congr rfl (fun u hu => ?_)
  have h₂' : u 2=0 := Nat.eq_zero_of_le_zero (h₂ ▸ MvPolynomial.le_degreeOf_of_mem_support 2 hu)
  have h₃' : u 3=0 := Nat.eq_zero_of_le_zero (h₃ ▸ MvPolynomial.le_degreeOf_of_mem_support 3 hu)
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by intro i;simp),Fin.prod_univ_four,h₂',h₃']
  simp only [polar,map_mul,map_pow,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X,
    pow_zero,mul_one, RingHom.comp_apply,Polynomial.map_mul,Polynomial.map_pow,
    map_X,map_C,coe_mapRingHom]
  simp
  ring

theorem small_degree [CharP k 2130706433] {e : ℕ} (h₁ : 1≤e) (h₂ : e≤132162) :
    (e:Frozen k)≠0 := by
  rw [← map_natCast (incl k)]
  intro hv
  have hz : (e:k)=0 := (incl k).injective (hv.trans (map_zero _).symm)
  have h := Nat.le_of_dvd h₁ ((CharP.cast_eq_zero_iff k 2130706433 _).mp hz)
  omega
end
section
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
section
variable {K : Type} [Field K] {U V P : K[X][X]} {a b : K}
  {i d e u r q w z H N : ℕ} {g : K[X]}
section
set_option maxHeartbeats 1600000
def share (j u w : ℕ) := floorShare j (floorOrd u w) (floorVert u 1 w)

theorem share_step (j u w : ℕ) : share j u w ≤ share (j+1) u w + 1 := by
  unfold share floorShare
  split_ifs <;> omega

theorem share_order (hv : Koala29.Contact.Syl.ordinary V (floorOrd u w))
    (hk : vertical_order V (floorVert u 1 w)) (j : ℕ) :
    «X»^(share j u w) ∣ V.coeff j := by
  unfold share floorShare
  by_cases hh : j<floorVert u 1 w
  · rw [if_pos hh]
    rcases le_total 1 (floorOrd u w-j) with h|h
    · rw [max_eq_left h]
      exact hv j
    rw [max_eq_right h,pow_one]
    exact hk j hh
  rw [if_neg hh,max_eq_left (Nat.zero_le _)]
  exact hv j

theorem top_shift (hp : V.natDegree=r) (a b : K) :
    (moved a b V).coeff r=taylor a V.leadingCoeff := by
  have hh : (V.map (taylorAlgHom a).toRingHom).natDegree = V.natDegree :=
    natDegree_map_eq_of_injective (f:=(taylorAlgHom a).toRingHom) (taylor_injective a) V
  rw [←hp,moved_def,←hh,coeff_taylor_natDegree,leadingCoeff,hh,coeff_map]
  rfl

theorem center_eval (V:K[X][X]) (a b:K) (g:K[X]) :
    (moved a b V).eval (taylor a g-C b) = taylor a (V.eval g) := by
  rw [moved_def,taylor_eval_sub,eval_map]
  exact eval₂_at_apply (p:=V) (taylorAlgHom a).toRingHom g

theorem center_paid (hp : V.natDegree=r+1) (he : ((r+1:ℕ):K)≠0)
    (hv : Koala29.Contact.Syl.ordinary (moved a b V) (floorOrd u w))
    (hk : vertical_order (moved a b V) (floorVert u 1 w))
    (g : K[X]) :
    («X»-C a)^(share r u w - if g.eval a=b then 0 else 1) ∣ (hasseDeriv r V).eval g := by
  rw [← xd_taylor,← center_eval _ _ b,eval_eq_sum_range (p:=moved a b (hasseDeriv r V)),moved_natDegree,center_line hp he]
  refine Finset.dvd_sum ?_
  intro j hj
  have hj' : j<2 := mem_range.mp hj
  interval_cases j
  · rw [moved_def,taylor_coeff_zero,←hasseDeriv_map,←taylor_coeff,pow_zero,mul_one]
    exact (pow_dvd_pow _ (Nat.sub_le ..)).trans (share_order hv hk r)
  have h : «X»^(share (r+1) u w) ∣ (moved a b (hasseDeriv r V)).coeff 1 := by
    rw [top_shift (center_line hp he),leadingCoeff,center_line hp he,hasseDeriv_coeff,add_comm 1,
      ← hp,coeff_natDegree,taylor_mul,hp]
    have h' := share_order hv hk (r+1)
    rw [top_shift hp] at h'
    exact dvd_mul_of_dvd_right h' _
  rw [pow_one]
  have ht := share_step r u w
  split
  · rename_i hg
    have hx : «X» ∣ taylor a g-C b := by rw [X_dvd_iff,coeff_sub,taylor_coeff_zero,hg,coeff_C_zero,sub_self]
    exact (pow_dvd_pow _ (by omega : share r u w-0≤share (r+1) u w+1)).trans
      (by rw [pow_succ];exact mul_dvd_mul h hx)
  exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans h) _

theorem center_free (hp : V.natDegree=1) {g h : K[X]} (hg : g≠h)
    (hz : V.eval g=0) : V.eval h≠0 := by
  intro hh
  obtain ⟨a,ha,b,rfl⟩ := natDegree_eq_one.mp hp
  simp only [eval_add,eval_mul,eval_C,eval_X] at hz hh
  exact hg (mul_left_cancel₀ ha (add_right_cancel (hz.trans hh.symm)))

theorem center_bound (hw : weighted V N H) (hg : g.natDegree≤N) :
    (V.eval g).natDegree≤H := by
  rw [eval_eq_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact natDegree_mul_le.trans ((Nat.add_le_add_left
    ((natDegree_pow_le ..).trans (Nat.mul_le_mul_left i hg)) _).trans
      (hw i (mem_support_iff.mp hi)))

end
section
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ ρ : ι→ℕ}
set_option maxHeartbeats 1600000
def spring (d u : ℕ) :=
  let e := d-1
  (if u=e-2 then 3 else 0) + (if e-1≤u then 2*u else 0) +
  (if e=u ∨ e+2≤u then 3 else 0) + (if e+1≤u then 2*e else 0)

theorem spring_le (hr : 1≤r) (hr' : r≤2) (hu : u≤r+5) (hw : w≤1) :
    spring (r+4) u ≤ 2*floorPole 1 u w 0 +
      (2*r+3)*share (r+1) u w + 3*share r u w := by
  have ht : u≤7 := by omega
  interval_cases r <;> interval_cases u <;> interval_cases w <;> decide +kernel

theorem share_budget (hp : V.natDegree=r+1) (he : ((r+1:ℕ):K)≠0)
    (hV : weighted V N ((r+1)*N+z)) (hi : Set.InjOn site ↑I)
    (hv : ∀i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) V) (floorOrd (μ i) (ρ i)) ∧
      vertical_order (moved (site i) (value i) V) (floorVert (μ i) 1 (ρ i)))
    (hg : g.natDegree≤N) (hg' : (hasseDeriv r V).eval g ≠0)
    (hit : 178305≤(I.filter fun i => g.eval (site i)=value i).card)
    (hs : I.card≤262144) :
    (∑ i∈I,share (r+1) (μ i) (ρ i))≤z ∧
    (∑ i∈I,share r (μ i) (ρ i)) ≤ N+z+83839 := by
  constructor
  · have hn : V.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr
      (ne_zero_of_natDegree_gt (by omega : 0<V.natDegree))
    have hu := hV V.natDegree (by rwa [coeff_natDegree])
    rw [coeff_natDegree,hp] at hu
    refine (charge_length hn hi ?_).trans (by omega)
    intro i h
    have h' := share_order (hv i h).1 (hv i h).2 (r+1)
    rwa [top_shift hp,xd_taylor] at h'
  let m (i : ι) := if g.eval (site i)=value i then 0 else 1
  have hd : (∑ i∈I, (share r (μ i) (ρ i)-m i)) ≤ 1*N+z :=
    (charge_length hg' hi (fun i h => center_paid hp he (hv i h).1 (hv i h).2 g)).trans
      (center_bound (center_weight hV) hg)
  have ht : (∑ i∈I,m i)+(I.filter fun i => g.eval (site i)=value i).card=I.card := by
    have h₀ : (I.filter fun i => g.eval (site i)=value i).card = ∑ i∈I, if g.eval (site i)=value i then 1 else 0 := by rw [←sum_filter];simp
    rw [h₀,←sum_add_distrib]
    exact (sum_congr rfl (fun i _ => show m i+(if g.eval (site i)=value i then 1 else 0)=1
      by unfold m;split <;> decide)).trans (by simp)
  have hl := sum_le_sum (s:=I) fun i _ =>
    show share r (μ i) (ρ i) ≤ (share r (μ i) (ρ i)-m i)+m i by omega
  rw [sum_add_distrib] at hl
  omega

theorem pole_budget (hu : U.natDegree=1) (hv : V.natDegree=r+1)
    (hU : weighted U N (1*N+z)) (hP : weighted P N H)
    (ha : P.natDegree≤r+4) (hh : (r+4)*N≤H)
    (hr : IsRelPrime U P) (hi : Set.InjOn site ↑I)
    (hw : ∀i∈I, ρ i≤1 ∧ Koala29.Contact.Syl.ordinary (moved (site i) (value i) U) (ρ i))
    (hc : ∀i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) P) (μ i-1) ∧
      (0<μ i → Koala29.Contact.Syl.ordinary (C «X»*moved (site i) (value i) P -
       «X»*(moved (site i) (value i) U^2*moved (site i) (value i) V)) (μ i-1+2))) :
    (∑ i∈I,floorPole 1 (μ i) (ρ i) 0)≤H+(r+4)*z := by
  have hn := Koala29.Contact.resultant_ne_of_isRelPrime (by omega : 0<U.natDegree) ha hr
  obtain ⟨v,hv'⟩ := Nat.exists_eq_add_of_le hh
  rw [hv'] at hP ⊢
  have hx := degree_resultant hU hP
  rw [one_mul] at hx
  refine (charge_length hn hi ?_).trans (by rwa [hu])
  intro i h
  have hd := floor_pole (by rw [moved_natDegree,hu]) (by rw [moved_natDegree,hv])
    (show 2*1+(r+1)+1≤r+4 by omega) (hw i h).1 (hc i h).1 (hw i h).2 (hc i h).2
    (show C («X»^0)∣moved (site i) (value i) V by simp)
  rw [←xd_taylor,←moved_resultant (site i) (value i) ha,hu,resultant_comm]
  exact dvd_mul_of_dvd_right hd _

end
end
section
variable {K : Type} [Field K] {U V P : K[X][X]} {a b : K}
  {i d e u r q w z v H N : ℕ} {g : K[X]}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ ρ : ι→ℕ}
set_option maxHeartbeats 1600000
def samples (I : Finset ι) (site value : ι→K) (N : ℕ) : Prop :=
  ∀ L : K[X][X], L.natDegree=1 → ∃g : K[X],g.natDegree≤N ∧ L.eval g≠0 ∧
    178305≤(I.filter fun i => g.eval (site i)=value i).card

theorem spring_budget (hr : 1≤r) (hr' : r≤2)
    (hu : U.natDegree=1) (hv : V.natDegree=r+1)
    (he : ((r+1:ℕ):K)≠0) (hprim : U.IsPrimitive)
    (hU : weighted U N (1*N+z)) (hV : weighted V N ((r+1)*N+v))
    (hP : weighted P N H) (ha : P.natDegree≤r+4)
    (hh : (r+4)*N+2*z+v≤H)
    (hrel : IsRelPrime U P) (hi : Set.InjOn site ↑I)
    (hc : ∀i∈I, Koala29.Contact.Syl.ordinary (moved (site i) (value i) P) (μ i-1) ∧
       Koala29.Contact.Syl.ordinary (moved (site i) (value i) (U^2*V)) (μ i-1) ∧
       (0<μ i → Koala29.Contact.Syl.ordinary (C «X»*moved (site i) (value i) P -
         «X»*moved (site i) (value i) (U^2*V)) (μ i-1+2)))
    (hμ : ∀i∈I,μ i≤r+5) (hs : samples I site value N) (hsize : I.card≤262144) :
    (∑ i∈I,spring (r+4) (μ i)) + 2*(r+4)*((r+4)*N) ≤
      2*(r+4)*N+3*(N+83839)+2*(r+4)*H := by
  obtain ⟨g,hg,hg',hit⟩ := hs _ (center_line hv he)
  choose w hw hw' using fun i : ι => pick_exact (moved_full (site i) (value i) hprim)
  simp only [moved_natDegree,hu] at hw'
  simp only [_root_.map_mul,_root_.map_pow] at hc
  have hq (i) (hi' : i∈I) := floor_orders (by rw [moved_natDegree,hu])
    (moved_full (site i) (value i) hprim) (hw i) (hc i hi').2.1
    (vertical_contact (hc i hi').2.2)
  obtain ⟨h₁,h₂⟩ := share_budget hv he hV hi hq hg hg' hit hsize
  have h₃ := pole_budget hu hv hU hP ha (by omega) hrel hi
    (value:=value) (ρ:=w) (μ:=μ) (fun i _ => ⟨hw' i,(hw i).low⟩)
    (fun i h => ⟨(hc i h).1,(hc i h).2.2⟩)
  have h₄ := sum_le_sum (s:=I) (fun i h => spring_le hr hr' (hμ i h) (hw' i))
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum] at h₄
  interval_cases r <;> omega

theorem sample_pair {g f : K[X]} (h : f ≠ g)
    (hg : g.natDegree≤N) (hf : f.natDegree≤N)
    (hg' : 178305≤(I.filter fun i => g.eval (site i)=value i).card)
    (hf' : 178305≤(I.filter fun i => f.eval (site i)=value i).card) :
    samples I site value N := by
  intro L hL
  by_cases he : L.eval f=0
  · exact ⟨g,hg,center_free hL h he,hg'⟩
  exact ⟨f,hf,he,hf'⟩

end
end
end Aster71.Plane.Cramer.Tensor
end
set_option maxHeartbeats 1800000
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
open Polynomial Finset Koala29.Contact.Syl
open scoped Classical
variable {K : Type} [Field K] {U V P : K[X][X]} {a b : K}
  {i d e u r q w z v H N : ℕ} {g : K[X]}
variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ ρ : ι→ℕ}
theorem vertical_equiv : vertical_order P u ↔ «X»^u ∣ fiber P := by
  rw [X_pow_dvd_iff,vertical_order]
  simp only [fiber_coeff,X_dvd_iff]

theorem twin_vertical (hu : U.natDegree=2) (hv : V.natDegree=r)
    (hf : fiber U≠0) (hV : ¬«X»∣V.coeff r) (ho : vertical_order (U^2*V) u) :
    u≤r+4 ∧ (r+2<u → vertical_order U 2) := by
  have hg : fiber V≠0 := by
    intro hz
    apply hV
    rw [X_dvd_iff,←fiber_coeff,hz,coeff_zero]
  rw [vertical_equiv,pow_two,fiber_mul,fiber_mul] at ho
  have hr {T : K[X][X]} (hx : fiber T≠0) :
      (fiber T).rootMultiplicity 0 ≤ T.natDegree := by
    have hh := natDegree_le_of_dvd (pow_rootMultiplicity_dvd (fiber T) 0) hx
    rw [map_zero,sub_zero,natDegree_X_pow] at hh
    exact hh.trans natDegree_map_le
  have ht := (le_rootMultiplicity_iff (a:=0) (n:=u)
    (mul_ne_zero (mul_ne_zero hf hf) hg)).mpr (by rwa [map_zero,sub_zero])
  rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hf hf) hg),rootMultiplicity_mul (mul_ne_zero hf hf)] at ht
  have h₁ := hr hf
  have h₂ := hr hg
  refine ⟨by omega,fun h => ?_⟩
  rw [vertical_equiv]
  simpa using (le_rootMultiplicity_iff (a:=0) hf).mp (by omega : 2≤(fiber U).rootMultiplicity 0)

theorem twin_disc (hu : U.natDegree=2) (hv : V.natDegree=r)
    (hf : fiber U≠0) (hw : ExactAt U w) (hw' : w≤2) (hs : u≤r+6)
    (ho : Koala29.Contact.Syl.ordinary (U^2*V) (u-1)) (hk : vertical_order (U^2*V) u) :
    let s := max (floorShare r (floorOrd u w) (floorVert u 2 w)) (if «X»∣V.coeff r then 1 else 0)
    «X»^(u-(r+2)-2*s) ∣ polarDisc 2 U := by
  let s := max (floorShare r (floorOrd u w) (floorVert u 2 w)) (if «X»∣V.coeff r then 1 else 0)
  have hₛ : u-1-2*w-r≤s := (le_max_left ..).trans (le_max_left ..) 
  by_cases hz : «X» ∣ V.coeff r
  · have hs' : 1≤s := by unfold s;rw [if_pos hz];exact le_max_right ..
    have h := floor_disc (e:=1) hw.low (t:=w) (vertical_equiv.mpr (ordinary_fiber hw.low))
    refine dvd_trans (pow_dvd_pow _ ?_) h
    change u-(r+2)-2*s≤_
    interval_cases w <;> norm_num [floorDisc] <;> omega
  have ht := twin_vertical hu hv hf hz hk
  by_cases hl : u≤r+2
  · simp [Nat.sub_eq_zero_of_le hl]
  have hk' := ht.2 (by omega)
  have hh : 0<w := by
    by_contra! hg
    apply hw.high
    rw [show w=0 by omega]
    intro j
    by_cases hj : j=0
    · rw [hj,Nat.sub_zero,pow_one]
      exact hk' 0 (by decide)
    rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
    exact one_dvd _
  have h := floor_disc (e:=1) hw.low hk'
  refine dvd_trans (pow_dvd_pow _ ?_) h
  change u-(r+2)-2*s≤_
  interval_cases w <;> norm_num [floorDisc] <;> omega

end Aster71.Plane.Cramer.Tensor
end
