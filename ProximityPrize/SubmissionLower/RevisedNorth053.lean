import ProximityPrize.SubmissionLower.RevisedLegacyPart181
import ProximityPrize.SubmissionLower.RevisedScreen
import ProximityPrize.SubmissionLower.North055

set_option linter.all false
set_option Elab.async false

section UnitRevisedNorth053
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzCaps -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
def strip (B w S : ℕ) : Submodule L Panel :=
  restrictSupport L {d | d 0+d 1 ≤ B ∧ d 1 ≤ w ∧ d 3 < S}
def box (B w S h : ℕ) : Submodule L Panel :=
  restrictSupport L (Set.range (Slot.jet : Global B w S h → Exp))
def globalBasis (B w S h : ℕ) : Basis (Global B w S h) L (box B w S h) :=
  (basisRestrictSupport L (Set.range (Slot.jet : Global B w S h → Exp))).reindex
    (Equiv.ofInjective _ Slot.jet_inj).symm
instance (B w S h : ℕ) : Module.Finite L (box B w S h) := .of_basis (globalBasis B w S h)
theorem box_rank (B w S h : ℕ) : finrank L (box B w S h) = S*layers B w h :=
  (finrank_eq_card_basis (globalBasis B w S h)).trans (Slot.global_card ..)
variable {B w S h : ℕ} {P Q : Panel} {d : Exp}
theorem mem_strip :
    P ∈ strip B w S ↔ ∀ d ∈ P.support, d 0+d 1 ≤ B ∧ d 1 ≤ w ∧ d 3 < S := by
  rw [strip,mem_restrictSupport_iff]
  rfl
theorem mem_box :
    P ∈ box B w S h ↔ ∀ d ∈ P.support, d 0+d 1 ≤ B ∧ d 1 ≤ w ∧ d 3 < S ∧ grade d < h := by
  rw [box,mem_restrictSupport_iff]
  exact ⟨fun hp d hd => Slot.mem_global.mp (hp hd),fun hp d hd => Slot.mem_global.mpr (hp d hd)⟩
theorem box_strip : box B w S h ≤ strip B w S := by
  intro P hp
  exact mem_strip.mpr fun d hd =>
    let ⟨hu,hv,hz,_⟩ := mem_box.mp hp d hd
    ⟨hu,hv,hz⟩
theorem strip_of (hu : jdeg P ≤ B) (hv : degreeOf 1 P ≤ w) (hz : degreeOf 3 P < S) :
    P ∈ strip B w S :=
  mem_strip.mpr fun d hd => ⟨jdeg_le.mp hu d hd,degreeOf_le_iff.mp hv d hd,
    (le_degreeOf_of_mem_support 3 hd).trans_lt hz⟩
theorem box_of (hu : jdeg P ≤ B) (hv : degreeOf 1 P ≤ w) (hz : degreeOf 3 P < S)
    (hx : ht P < h) : P ∈ box B w S h :=
  mem_box.mpr fun d hd => ⟨jdeg_le.mp hu d hd,degreeOf_le_iff.mp hv d hd,
    (le_degreeOf_of_mem_support 3 hd).trans_lt hz,(height_index hd).trans_lt hx⟩
theorem strip_caps (hp : P ∈ strip B w S) (hn : P ≠ 0) :
    jdeg P ≤ B ∧ degreeOf 1 P ≤ w ∧ degreeOf 3 P < S := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  have hs := (mem_strip.mp hp d hd).2.2
  exact ⟨jdeg_le.mpr (fun e he => (mem_strip.mp hp e he).1),
    degreeOf_le_iff.mpr (fun e he => (mem_strip.mp hp e he).2.1),
    (degreeOf_lt_iff (Nat.zero_lt_of_lt hs)).mpr (fun e he => (mem_strip.mp hp e he).2.2)⟩
theorem box_caps (hp : P ∈ box B w S h) (hn : P ≠ 0) :
    jdeg P ≤ B ∧ degreeOf 1 P ≤ w ∧ degreeOf 3 P < S ∧ ht P < h := by
  obtain ⟨hu,hv,hz⟩ := strip_caps (box_strip hp) hn
  refine ⟨hu,hv,hz,?_⟩
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  have hh := (mem_box.mp hp d hd).2.2.2
  have he : ht P ≤ h - 1 :=
    ht_le.mpr fun e he => (Nat.le_sub_one_of_lt (mem_box.mp hp e he).2.2.2)
  omega
theorem Frame.move_strip (A : Frame) (hp : P ∈ strip B w S) : A.move P ∈ strip B w (S+B) := by
  by_cases hn : P = 0
  · rw [hn,map_zero]; exact Submodule.zero_mem _
  obtain ⟨hu,hv,hz⟩ := strip_caps hp hn
  exact strip_of ((A.move_jdeg P).trans hu) ((A.move_slope P).trans hv)
    ((A.move_seed P).trans_lt (Nat.add_lt_add_of_lt_of_le hz hu))
theorem box_factor (hp : P*Q ∈ box B w S h) (hn : P ≠ 0) :
    Q ∈ box (B-jdeg P) (w-degreeOf 1 P) (S-degreeOf 3 P) (h-ht P) := by
  by_cases hm : Q = 0
  · rw [hm]; exact Submodule.zero_mem _
  obtain ⟨hu,hv,hz,hx⟩ := box_caps hp (mul_ne_zero hn hm)
  have hj : jdeg (P*Q) = jdeg P + jdeg Q := weightedTotalDegree_mul _ P Q hn hm
  have ht' : ht (P*Q) = ht P + ht Q := weightedTotalDegree_mul _ P Q hn hm
  rw [degreeOf_mul_eq hn hm] at hv hz
  rw [hj] at hu
  rw [ht'] at hx
  exact box_of (by omega) (by omega) (by omega) (by omega)
theorem box_multiples {W : Submodule L Panel} (hw : W ≤ box B w S h)
    (hn : P ≠ 0) (hd : ∀ Q ∈ W, P ∣ Q) :
    finrank L W ≤ (S-degreeOf 3 P)*layers (B-jdeg P) (w-degreeOf 1 P) (h-ht P) := by
  rw [← box_rank]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le (LinearMap.mulLeft L P) _)
  intro Q hQ
  obtain ⟨R,rfl⟩ := hd Q hQ
  exact ⟨R,box_factor (hw hQ) hn,rfl⟩
end Pressure
end Quartz72
end
end

/- QuartzWave -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def origin (l r j a k : ℕ) : Panel :=
  xVar^a * zVar^k * (xVar*vVar-uVar)^j * uVar^(l-r) * vVar^(r-j)
def wave (l r j a k : ℕ) : Panel :=
  xVar^(a+(l-r)+2*j) * zVar^k * vVar^j * uVar^(l-r) * (uVar+xVar*vVar)^(r-j)
theorem scale_origin (l r j a k : ℕ) : scale (origin l r j a k) = wave l r j a k := by
  have he : xVar*(uVar+xVar*vVar)-xVar*uVar = xVar^2*vVar := by ring
  rw [origin,wave,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,map_pow,
    map_sub,map_mul,scale_x,scale_u,scale_v,scale_z,he,pow_add,pow_add,pow_mul,mul_pow,mul_pow]
  ring
theorem wt_sub (w : Fin 4 → ℕ) (P Q : Panel) :
    weightedTotalDegree w (P-Q) ≤ max (weightedTotalDegree w P) (weightedTotalDegree w Q) := by
  refine Finset.sup_le_iff.mpr fun d hd => ?_
  by_cases h : d ∈ P.support
  · exact le_max_of_le_left (Finset.le_sup h)
  have he : d ∈ Q.support := by
    rw [mem_support_iff] at *
    intro hz
    rw [coeff_sub,not_not.mp h,hz,sub_zero] at hd
    exact hd rfl
  exact le_max_of_le_right (Finset.le_sup he)
theorem origin_wt (w : Fin 4 → ℕ) (l r j a k : ℕ) :
    weightedTotalDegree w (origin l r j a k) ≤
      a*w 2+k*w 3+j*(max (w 2+w 1) (w 0))+(l-r)*w 0+(r-j)*w 1 := by
  have hm (i : Fin 4) (n : ℕ) : weightedTotalDegree w (MvPolynomial.X i ^ n : Panel) ≤ n*w i := by
    refine (weightedTotalDegree_pow_le ..).trans ?_
    rw [wt_var]
  have hs : weightedTotalDegree w ((xVar*vVar-uVar)^j) ≤ j*max (w 2+w 1) (w 0) := by
    refine (weightedTotalDegree_pow_le ..).trans (Nat.mul_le_mul_left _ ((wt_sub ..).trans
      (max_le_max ((weightedTotalDegree_mul_le ..).trans ?_) ?_)))
    · rw [wt_var,wt_var]
    · rw [wt_var]
  exact (weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
    ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
      ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add
        ((weightedTotalDegree_mul_le ..).trans (Nat.add_le_add (hm ..) (hm ..))) hs))
      (hm ..))) (hm ..))
namespace Slot
variable {B w S m : ℕ} (i : Local B w S m)
def r := min i.l w
def ord := i.a+(i.l-i.r)+2*i.j
def base := origin i.l i.r i.j i.a i.k
def out := wave i.l i.r i.j i.a i.k
theorem scale_base : scale i.base = i.out := scale_origin ..
theorem ord_lt : i.ord < m := by
  have hh := i.ha
  unfold spanAt at hh
  unfold ord r
  omega
theorem base_mem : i.base ∈ strip B w S := by
  have hr : i.j ≤ i.r := i.hj
  have hl : i.r ≤ i.l := min_le_left ..
  have hw : i.r ≤ w := min_le_right ..
  apply strip_of
  · refine (origin_wt ..).trans ?_
    simp
    have := i.hl
    omega
  · rw [← weightedTotalDegree_piSingle]
    refine (origin_wt ..).trans ?_
    simp
    omega
  · rw [← weightedTotalDegree_piSingle]
    refine (origin_wt ..).trans_lt ?_
    simpa using i.hk
end Slot
end Pressure
end Quartz72
end
end

/- QuartzCrest -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Slot
variable {B w S m : ℕ} (i : Local B w S m)
def peak := vector (i.l-i.j) i.j i.ord i.k
theorem peak_inj : Function.Injective (peak (B := B) (w := w) (S := S) (m := m)) := by
  intro i j he
  have h₀ := DFunLike.congr_fun he 0
  have h₁ := DFunLike.congr_fun he 1
  have h₂ := DFunLike.congr_fun he 2
  simp only [peak,vector₀,vector₁,vector₂,ord,r] at h₀ h₁ h₂
  have := i.jl
  have := j.jl
  exact Slot.ext (by omega) h₁ (by omega) (DFunLike.congr_fun he 3)
def crest := monomial i.peak (1 : L)
theorem crest_order : xVar^(i.ord+1) ∣ i.out-i.crest := by
  have hd : i.l-i.j = i.l-i.r+(i.r-i.j) := by
    have : i.r ≤ i.l := min_le_left ..
    have : i.j ≤ i.r := i.hj
    omega
  have he : xVar ∣ (uVar+xVar*vVar)^(i.r-i.j)-uVar^(i.r-i.j) := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
    rw [add_sub_cancel_left]
    exact dvd_mul_right ..
  have hf : i.out-i.crest =
      xVar^i.ord * ((zVar^i.k*vVar^i.j*uVar^(i.l-i.r)) *
        ((uVar+xVar*vVar)^(i.r-i.j)-uVar^(i.r-i.j))) := by
    rw [out,wave,crest,monomial4,peak,vector₀,vector₁,vector₂,vector₃,hd,map_one]
    rw [pow_add uVar]
    unfold ord
    ring
  rw [hf,pow_succ]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right he _)
theorem crest_coeff (f : Local B w S m → L) :
    (∑ j, f j • j.crest).coeff i.peak = f i := by
  rw [coeff_sum,sum_eq_single_of_mem i (mem_univ _),coeff_smul,crest,coeff_monomial,
    ite_eq_left rfl,smul_eq_mul,mul_one]
  intro j _ hji
  rw [coeff_smul,crest,coeff_monomial,ite_eq_right (peak_inj.ne hji),smul_zero]
theorem out_test {f : Local B w S m → L} (h : xVar^m ∣ (∑ j, f j • j.out)) :
    ∀ i, f i = 0 := by
  intro i
  by_contra hi
  let s := univ.filter fun j => f j ≠ 0
  have hs : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image Slot.ord hs
  have he : xVar^(j.ord+1) ∣ (∑ k, f k • k.out)-(∑ k, f k • k.crest) := by
    rw [← sum_sub_distrib]
    refine Finset.dvd_sum fun k _ => ?_
    rw [← smul_sub]
    by_cases hk : f k = 0
    · rw [hk,zero_smul]; exact dvd_zero _
    have hle := hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩)
    rw [smul_eq_C_mul]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (Nat.succ_le_succ hle)).trans k.crest_order) _
  have hb : xVar^(j.ord+1) ∣ (∑ k, f k • k.crest) := by
    have hd := dvd_sub ((pow_dvd_pow _ j.ord_lt).trans h) he
    rwa [sub_sub_cancel] at hd
  have hz := coeff_zero_of_divide (d := j.peak) hb (Nat.lt_succ_self j.ord)
  rw [j.crest_coeff] at hz
  exact (mem_filter.mp hj).2 hz
end Slot
end Pressure
end Quartz72
end
end

/- QuartzHub -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
def mix {M ι : Type} [AddCommGroup M] [Module L M] [Fintype ι]
    (b : ι → M) : (ι → L) →ₗ[L] M where
  toFun f := ∑ i, f i • b i
  map_add' f g := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' c f := by simp only [Pi.smul_apply,smul_smul,smul_eq_mul,RingHom.id_apply,Finset.smul_sum]
theorem mix_apply {M ι : Type} [AddCommGroup M] [Module L M] [Fintype ι]
    (b : ι → M) (f : ι → L) : mix b f = ∑ i, f i • b i := rfl
theorem in_mix {M ι : Type} [AddCommGroup M] [Module L M] [Fintype ι]
    (b : ι → M) (i : ι) : b i ∈ LinearMap.range (mix b) := by
  refine ⟨fun j => if j = i then 1 else 0,?_⟩
  rw [mix_apply,sum_eq_single_of_mem i (mem_univ _),ite_eq_left rfl,one_smul]
  intro j _ hji
  rw [ite_eq_right hji,zero_smul]
def hub (B w S m : ℕ) : Submodule L (Panel ⧸ curtain m) :=
  LinearMap.range (mix fun i : Local B w S m => trim m i.out)
instance (B w S m : ℕ) : Module.Finite L (hub B w S m) := by
  unfold hub
  infer_instance
theorem hub_rank (B w S m : ℕ) : finrank L (hub B w S m) ≤ S*area B w m := by
  refine (LinearMap.finrank_range_le _).trans ?_
  rw [finrank_pi,Slot.local_card]
theorem wave_step {l r j : ℕ} (hj : j ≤ r) (hr : r < l) (a k : ℕ) :
    wave l r j a k = wave l (r+1) j (a+1) k - wave l (r+1) (j+1) a k := by
  have h₁ : a+1+(l-(r+1))+2*j = a+(l-r)+2*j := by omega
  have h₂ : a+(l-(r+1))+2*(j+1) = a+(l-r)+2*j+1 := by omega
  have h₃ : uVar^(l-r) = uVar^(l-(r+1))*uVar := by rw [← pow_succ]; congr 1; omega
  unfold wave
  rw [h₁,h₂,h₃,pow_succ vVar,pow_succ xVar,show r+1-j=r-j+1 by omega,
    show r+1-(j+1)=r-j by omega,pow_succ (uVar+xVar*vVar)]
  ring
variable {B w S m l r j a k : ℕ}
theorem wave_mem (hl : l ≤ B) (hj : j ≤ min l w) (hk : k < S) (a : ℕ) :
    trim m (wave l (min l w) j a k) ∈ hub B w S m := by
  by_cases ha : a < spanAt w m l j
  · exact in_mix _ (⟨l,j,a,k,hl,hj,ha,hk⟩ : Local B w S m)
  · have hx : m ≤ a+(l-min l w)+2*j := by unfold spanAt at ha; omega
    have he : xVar^m ∣ wave l (min l w) j a k :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (pow_dvd_pow _ hx) _) _) _) _
    rw [trim_zero.mpr he]
    exact Submodule.zero_mem _
theorem wave_hub (hl : l ≤ B) (hj : j ≤ r) (hr : r ≤ min l w) (hk : k < S) (a : ℕ) :
    trim m (wave l r j a k) ∈ hub B w S m := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le hr
  clear hr
  induction n generalizing j r a with
  | zero =>
    simp only [add_zero] at hn
    subst r
    exact wave_mem hl hj hk a
  | succ n ih =>
    have hb : r < l := by omega
    rw [wave_step hj hb,map_sub]
    exact Submodule.sub_mem _ (ih (by omega : j ≤ r+1) _ (by omega))
      (ih (by omega : j+1 ≤ r+1) _ (by omega))
end Pressure
end Quartz72
end
end

/- QuartzRoom -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {B w S h m n : ℕ} {P Q : Panel}
theorem scale_unit (d : Exp) (c : L) :
    scale (monomial d c) = c • wave (d 0+d 1) (d 1) 0 (d 2) (d 3) := by
  rw [monomial4,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    scale_C,scale_x,scale_z,scale_v,scale_u,smul_eq_C_mul,wave,Nat.add_sub_cancel,
    Nat.sub_zero,mul_zero,add_zero,pow_zero,pow_add,mul_pow]
  ring
theorem scale_room (hp : P ∈ strip B w S) (m : ℕ) :
    trim m (scale P) ∈ hub B w S m := by
  rw [P.as_sum,map_sum,map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  obtain ⟨hu,hv,hz⟩ := mem_strip.mp hp d hd
  rw [scale_unit,map_smul]
  exact Submodule.smul_mem _ _
    (wave_hub hu (Nat.zero_le _) (le_min (Nat.le_add_left ..) hv) hz _)
theorem Frame.shift_room (A : Frame) (hp : P ∈ strip B w S) (m : ℕ) :
    trim m (A.shift P) ∈ hub B w (S+B) m := by
  rw [A.shift_scale]
  exact scale_room (A.move_strip hp) _
theorem strip_product (hu : jdeg P ≤ 3) (hv : degreeOf 1 P ≤ 1) (hl : 3 ≤ B)
    (hw : 1 ≤ w) (hq : Q ∈ strip (B-3) (w-1) (S-degreeOf 3 P-B+(B-3)))
    (hs : degreeOf 3 P + B ≤ S) : P*Q ∈ strip B w S := by
  by_cases hn : Q = 0
  · rw [hn,mul_zero]; exact Submodule.zero_mem _
  obtain ⟨h₀,h₁,h₃⟩ := strip_caps hq hn
  exact strip_of ((weightedTotalDegree_mul_le ..).trans
      (show jdeg P+jdeg Q ≤ B by omega))
    ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans_lt (by omega))
namespace Frame
variable (A : Frame)
def restore (i : Local B w S m) := A.reverse.move i.base
theorem shift_restore (i : Local B w S m) : A.shift (A.restore i) = i.out := by
  have he : A.move (A.reverse.move i.base) = i.base := by
    simpa only [reverse_reverse] using A.reverse.move_back i.base
  rw [A.shift_scale,restore,he,i.scale_base]
abbrev Small (P : Panel) (B w S m n : ℕ) :=
  Local (B-3) (w-1) (S-degreeOf 3 P-B) (m-n)
def multiplier (P : Panel) (B w S m n : ℕ) : (Small P B w S m n → L) →ₗ[L] Panel :=
  mix A.restore
theorem multiplier_room (hu : jdeg P ≤ 3) (hv : degreeOf 1 P ≤ 1) (hl : 3 ≤ B)
    (hw : 1 ≤ w) (f : Small P B w S m n → L) :
    P*A.multiplier P B w S m n f ∈ strip B w S := by
  rw [multiplier,mix_apply,Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_smul_comm]
  have hi := i.hk
  exact Submodule.smul_mem _ _ (strip_product hu hv hl hw
    (A.reverse.move_strip i.base_mem) (by omega))
theorem multiplier_test (h : xVar^n ∣ A.shift P) (hn : ¬xVar^(n+1) ∣ A.shift P)
    {f : Small P B w S m n → L}
    (hz : trim m (A.shift (P*A.multiplier P B w S m n f)) = 0) : f = 0 := by
  rw [map_mul,trim_zero] at hz
  have hd := divide_product h hn hz
  simp only [multiplier,mix_apply,map_sum,map_smul,A.shift_restore] at hd
  exact funext (Slot.out_test hd)
end Frame
end Pressure
end Quartz72
end
end

/- QuartzEscape -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
theorem escape {B w S h : ℕ} {P : Panel} {M N : Type} [AddCommGroup M] [Module L M]
    [Module.Finite L M] [AddCommGroup N] [Module L N] [Module.Finite L N]
    (T : (box B w S h) × M →ₗ[L] N) (hn : P ≠ 0)
    (htest : ∀ f : M, T (0,f) = 0 → f = 0)
    (hc : (S-degreeOf 3 P)*layers (B-jdeg P) (w-degreeOf 1 P) (h-ht P) +
      finrank L N < S*layers B w h + finrank L M) :
    ∃ Q : box B w S h, ∃ f : M, T (Q,f) = 0 ∧ ¬P ∣ Q.val := by
  by_contra! he
  let pick : T.ker →ₗ[L] Panel :=
    ((box B w S h).subtype.comp (LinearMap.fst L _ M)).domRestrict T.ker
  have h₀ (x : T.ker) : pick x = x.val.1.val := rfl
  have h₁ (x : T.ker) : T (x.val.1,x.val.2) = 0 := x.property
  have hk (x : T.ker) (hx : pick x = 0) : x = 0 := by
    have hx₁ : x.val.1 = 0 := Subtype.ext ((h₀ x).symm.trans hx)
    have hz := h₁ x
    rw [hx₁] at hz
    exact Subtype.ext (Prod.ext hx₁ (htest _ hz))
  have hi : Function.Injective pick := by
    intro x y he
    exact sub_eq_zero.mp (hk (x-y) (show pick x - pick y = 0 from sub_eq_zero.mpr he))
  have hsub : pick.range ≤ box B w S h := by
    rintro _ ⟨x,rfl⟩
    exact x.val.1.property
  have hd : ∀ Q ∈ pick.range, P ∣ Q := by
    rintro _ ⟨x,rfl⟩
    exact he x.val.1 x.val.2 (h₁ x)
  have hb := box_multiples hsub hn hd
  rw [LinearMap.finrank_range_of_inj hi] at hb
  have hr := T.finrank_range_add_finrank_ker
  rw [finrank_prod,box_rank] at hr
  have hu := T.range.finrank_le
  omega
namespace Plan
variable (p : Plan) (P : Panel) (A : I → Frame) (q : I → ℕ) (S : ℕ)
abbrev Extra := (i : I) → Frame.Small P p.B p.w S (p.need (q i)) (q i) → L
abbrev Report := (i : I) → hub p.B p.w (S+p.B) (p.need (q i))
theorem extra_rank : finrank L (p.Extra P q S) = (S-degreeOf 3 P-p.B)*p.subFee q := by
  rw [finrank_pi_fintype,subFee,mul_sum]
  exact sum_congr rfl fun i _ => (finrank_pi L).trans (Slot.local_card ..)
theorem report_rank : finrank L (p.Report q S) ≤ (S+p.B)*p.fullFee q := by
  let _ : ∀ i : I, Module.Free L (hub p.B p.w (S+p.B) (p.need (q i))) := fun _ => by infer_instance
  rw [finrank_pi_fintype,fullFee,mul_sum]
  exact sum_le_sum fun i _ => hub_rank ..
end Plan
end Pressure
end Quartz72
end
end

/- QuartzGate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Plan
variable (p : Plan) (P : Panel) (A : I → Frame) (q : I → ℕ) (S h : ℕ)
abbrev Grid := (box p.B p.w S h) × (p.Extra P q S)
def adjust (i : I) : p.Grid P q S h →ₗ[L] Panel :=
  ((box p.B p.w S h).subtype.comp (LinearMap.fst L _ _)) -
    (LinearMap.mulLeft L P).comp
      (((A i).multiplier P p.B p.w S (p.need (q i)) (q i)).comp
        ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def gate (i : I) : p.Grid P q S h →ₗ[L] Panel ⧸ curtain (p.need (q i)) :=
  (trim _).comp ((A i).shift.toLinearMap.comp (p.adjust P A q S h i))
theorem gate_value (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x =
      trim (p.need (q i)) ((A i).shift
        (x.1.val-P*(A i).multiplier P p.B p.w S (p.need (q i)) (q i) (x.2 i))) := rfl
variable {p P q A S h}
theorem gate_room (hp : p.regular) (hu : jdeg P ≤ 3) (hv : degreeOf 1 P ≤ 1)
    (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x ∈ hub p.B p.w (S+p.B) (p.need (q i)) := by
  rw [gate_value]
  exact (A i).shift_room (Submodule.sub_mem _ (box_strip x.1.property)
    ((A i).multiplier_room hu hv hp.1 hp.2.2.1 (x.2 i))) _
def gridMap (hp : p.regular) (hu : jdeg P ≤ 3) (hv : degreeOf 1 P ≤ 1) (A : I → Frame)
    (q : I → ℕ) (S h : ℕ) : p.Grid P q S h →ₗ[L] p.Report q S :=
  LinearMap.pi fun i => (p.gate P A q S h i).codRestrict _ (gate_room hp hu hv i)
theorem gate_zero {hp : p.regular} {hu : jdeg P ≤ 3} {hv : degreeOf 1 P ≤ 1}
    {x : p.Grid P q S h} (hx : gridMap hp hu hv A q S h x = 0) (i : I) :
    p.gate P A q S h i x = 0 := congrArg Subtype.val (congrFun hx i)
theorem gate_test (hh : Profile A P q) {hp : p.regular} {hu : jdeg P ≤ 3}
    {hv : degreeOf 1 P ≤ 1} (f : p.Extra P q S)
    (hx : gridMap hp hu hv A q S h (0,f) = 0) : f = 0 := by
  funext i
  have he := gate_zero hx i
  rw [gate_value] at he
  apply (A i).multiplier_test (hh.vanish i) (hh.exactOrder i)
  simpa only [Submodule.coe_zero,zero_sub,map_neg,neg_eq_zero] using he
end Plan
end Pressure
end Quartz72
end
end

/- QuartzFit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
variable {P Q : Panel} {B w S h E : ℕ} {p : Plan} {A : I → Frame} {q : I → ℕ}
instance (p : Plan) (q : I → ℕ) (S : ℕ) : Module.Finite L (p.Report q S) := by
  unfold Plan.Report
  infer_instance
instance (P : Panel) (p : Plan) (q : I → ℕ) (S : ℕ) : Module.Finite L (p.Extra P q S) := by
  unfold Plan.Extra
  infer_instance
theorem fit_rank (hu : jdeg P = 3) (hv : degreeOf 1 P = 1)
    (hc : (S-degreeOf 3 P)*layers (p.B-3) (p.w-1) (h-ht P) + (S+p.B)*p.fullFee q <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    (S-degreeOf 3 P)*layers (p.B-jdeg P) (p.w-degreeOf 1 P) (h-ht P) +
      finrank L (p.Report q S) < S*layers p.B p.w h + finrank L (p.Extra P q S) := by
  rw [hu,hv,p.extra_rank]
  exact lt_of_le_of_lt (Nat.add_le_add_left (p.report_rank q S) _) hc
theorem fit_grid (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = 3) (hv : degreeOf 1 P = 1)
    (hh : Profile A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-3) (p.w-1) (h-ht P) + (S+p.B)*p.fullFee q <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q : box p.B p.w S h, ∃ f : p.Extra P q S,
      Plan.gridMap hp hu.le hv.le A q S h (Q,f) = 0 ∧ ¬P ∣ Q.val :=
  escape (B := p.B) (w := p.w) (S := S) (h := h)
    (M := p.Extra P q S) (N := p.Report q S) (Plan.gridMap hp hu.le hv.le A q S h) hn
    (Plan.gate_test hh (hp := hp) (hu := hu.le) (hv := hv.le)) (fit_rank hu hv hc)
end Pressure
end Quartz72
end
end

/- QuartzInterpolate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Module
variable {P Q : Panel} {B w S h E : ℕ} {p : Plan} {A : I → Frame} {q : I → ℕ}
theorem cubic_ht (hu : jdeg P = 3) : 3*d₀ ≤ ht P := by
  by_contra! he
  have hx : jdeg P ≤ 2 := by
    refine jdeg_le.mpr fun d hd => ?_
    have hm := height_index hd
    unfold grade at hm
    unfold d₀ at *
    omega
  omega
def trained (A : I → Frame) (q : I → ℕ) (p : Plan) (P Q : Panel) : Prop :=
  ∀ i, ∃ M : Panel, xVar^(p.need (q i)) ∣ (A i).shift (Q-P*M)
theorem train (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = 3) (hv : degreeOf 1 P = 1)
    (hh : Profile A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-3) (p.w-1) (h-ht P) + (S+p.B)*p.fullFee q <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q ∈ box p.B p.w S h, ¬P ∣ Q ∧ trained A q p P Q := by
  obtain ⟨Q,f,hf,hnd⟩ := fit_grid hp hn hu hv hh hc
  refine ⟨Q,Q.property,hnd,fun i => ?_⟩
  have hz := Plan.gate_zero (x := (Q,f)) (hp := hp) (hu := hu.le) (hv := hv.le) hf i
  rw [Plan.gate_value,trim_zero] at hz
  exact ⟨(A i).multiplier P p.B p.w S (p.need (q i)) (q i) (f i),hz⟩
theorem trained.zero (ht : trained A q p P Q)
    (ha : Function.Injective fun i => (A i).α) (hx : Pressure.ht Q < p.timeNat (cnt q 4))
    {f : Polynomial L} {z : L} (hf : f.natDegree ≤ d₀) (hs : target ≤ score A f z)
    (hl : lost A f z q ≤ misses) (he : sample f z P = 0) : sample f z Q = 0 := by
  by_contra hn
  apply hx.not_ge
  refine (need_floor hs hl p).trans (degree_floor ha hf hn _ ?_)
  intro i
  split
  · rename_i hh
    obtain ⟨M,hM⟩ := ht i
    have hh' := (A i).contact_at hh hM
    rwa [map_sub,map_mul,he,zero_mul,sub_zero] at hh'
  · rw [pow_zero]; exact one_dvd _
theorem auxiliary (hE : 42614129160 ≤ E) (he : degreeOf 3 P ≤ E)
    (hn : P ≠ 0) (hu : jdeg P = 3) (hv : degreeOf 1 P = 1)
    (hh : Profile A P q) (ha : Function.Injective fun i => (A i).α)
    (h₂ : cnt q 2 + cnt q 4 ≤ far + (ht P - 3*d₀)) (h₃ : cnt q 3 ≤ ht P - 3*d₀) :
    ∃ (p : Plan) (Q : Panel), p.regular ∧ ¬P ∣ Q ∧ jdeg Q ≤ p.B ∧ degreeOf 1 Q ≤ p.w ∧
      degreeOf 3 Q < p.k*E ∧
      ∀ (f : Polynomial L) (z : L), f.natDegree ≤ d₀ → target ≤ score A f z →
        lost A f z q ≤ misses → sample f z P = 0 → sample f z Q = 0 := by
  obtain ⟨p,hp,hc⟩ := admissible_plan hE he hh.cap h₂ h₃
  dsimp only at hc
  rw [Nat.add_sub_of_le (cubic_ht hu)] at hc
  obtain ⟨Q,hQ,hnd,hq⟩ := train hp hn hu hv hh hc
  have hne : Q ≠ 0 := fun hz => hnd (hz ▸ dvd_zero _)
  obtain ⟨h₀,h₁,hz,hx⟩ := box_caps hQ hne
  exact ⟨p,Q,hp,hnd,h₀,h₁,hz,fun _ _ => hq.zero ha hx⟩
end Pressure
end Quartz72
end
end

/- QuartzCancel -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P Q : Panel} {d : Exp} {i : Fin 4} {n w : ℕ}
def slope (P : Panel) := pderiv 1 P
def negBias (P : Panel) := vVar * slope P - P
theorem slope_low (hv : degreeOf 1 P ≤ 1) : degreeOf 1 (slope P) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one 1 P).trans (by omega))
theorem slope_deg (P : Panel) : degreeOf 0 (slope P) ≤ jdeg P - 1 :=
  (degree0 _).trans (jdeg_partial 1 (.inr rfl) P)
theorem slope_seed (P : Panel) : degreeOf 3 (slope P) ≤ degreeOf 3 P :=
  degreeOf_pderiv_le ..
theorem slope_ne (hv : degreeOf 1 P = 1) : slope P ≠ 0 := by
  apply pderiv_ne_zero_of_natCast_ne_zero
  rw [hv,Nat.cast_one]
  exact one_ne_zero
theorem bias_low (hv : degreeOf 1 P ≤ 1) : degreeOf 1 (negBias P) = 0 := by
  have he : degreeOf 1 (negBias P) ≤ 1 := by
    refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) hv)
    rw [slope_low hv,vVar,degreeOf_X_self]
  by_contra hn
  apply slope_ne (show degreeOf 1 (negBias P) = 1 by omega)
  rw [slope,negBias,map_sub,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero (slope_low hv)]
  simp [slope,vVar]
theorem bias_degree (hi : i ≠ 1) (P : Panel) : degreeOf i (negBias P) ≤ degreeOf i P := by
  refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) le_rfl)
  rw [vVar,degreeOf_X_of_ne hi,zero_add]
  exact degreeOf_pderiv_le ..
def term (P : Panel) (w : ℕ) (d : Exp) (c : L) : Panel :=
  MvPolynomial.C c * uVar^(d 0) * xVar^(d 2) * zVar^(d 3) *
    negBias P^(d 1) * slope P^(w-d 1)
def cancel (P Q : Panel) (w : ℕ) :=
  ∑ d ∈ Q.support, term P w d (Q.coeff d)
theorem term_divide (P : Panel) (c : L) (hw : d 1 ≤ w) :
    P ∣ slope P^w * monomial d c - term P w d c := by
  have hp : P ∣ (vVar * slope P)^(d 1)-negBias P^(d 1) := by
    refine dvd_trans ?_ (sub_dvd_pow_sub_pow ..)
    rw [negBias,sub_sub_cancel]
  have he : slope P^w * monomial d c - term P w d c =
      (MvPolynomial.C c * uVar^(d 0) * xVar^(d 2) * zVar^(d 3) * slope P^(w-d 1)) *
      ((vVar * slope P)^(d 1)-negBias P^(d 1)) := by
    have hh : slope P^w = slope P^(d 1)*slope P^(w-d 1) := by
      rw [← pow_add,Nat.add_sub_of_le hw]
    rw [hh,monomial4,term,mul_pow]
    ring
  rw [he]
  exact dvd_mul_of_dvd_right hp _
theorem cancel_divide (P : Panel) (hw : degreeOf 1 Q ≤ w) :
    P ∣ slope P^w * Q - cancel P Q w := by
  unfold cancel
  conv_rhs => lhs; rhs; rw [Q.as_sum]
  rw [mul_sum,← sum_sub_distrib]
  exact Finset.dvd_sum fun d hd => term_divide P _ (degreeOf_le_iff.mp hw _ hd)
theorem cancel_ne (hi : Irreducible P) (hv : degreeOf 1 P = 1) (hw : degreeOf 1 Q ≤ w)
    (hd : ¬P ∣ Q) : cancel P Q w ≠ 0 := by
  intro hz
  have hh := cancel_divide P hw
  rw [hz,sub_zero] at hh
  have ht := hi.prime.dvd_of_dvd_pow ((hi.prime.dvd_or_dvd hh).resolve_right hd)
  have he := deg_dvd 1 ht (slope_ne hv)
  rw [hv,slope_low hv.le] at he
  exact (by decide : ¬(1 ≤ (0 : ℕ))) he
theorem cancel_zero {f : Polynomial L} {z : L} (hw : degreeOf 1 Q ≤ w)
    (hp : sample f z P = 0) (hq : sample f z Q = 0) : sample f z (cancel P Q w) = 0 := by
  have hh := map_dvd (sample f z) (cancel_divide P hw)
  rw [map_sub,map_mul,hp,hq,mul_zero,zero_dvd_iff,zero_sub,neg_eq_zero] at hh
  exact hh
end Pressure
end Quartz72
end
end

/- QuartzCancelDegree -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P Q : Panel} {d : Exp} {i : Fin 4} {a b w B : ℕ}
theorem term_degree (h₀ : degreeOf i (negBias P) ≤ b) (h₁ : degreeOf i (slope P) ≤ a)
    (w : ℕ) (d : Exp) (c : L) :
    degreeOf i (term P w d c) ≤
      d 0 * degreeOf i uVar + d 2 * degreeOf i xVar + d 3 * degreeOf i zVar +
      d 1 * b + (w-d 1)*a := by
  refine (degreeOf_mul_le ..).trans (Nat.add_le_add ?_
    ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ h₁)))
  refine (degreeOf_mul_le ..).trans (Nat.add_le_add ?_
    ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ h₀)))
  refine (degreeOf_mul_le ..).trans (Nat.add_le_add ?_ (degreeOf_pow_le ..))
  refine (degreeOf_mul_le ..).trans (Nat.add_le_add ?_ (degreeOf_pow_le ..))
  refine (degreeOf_mul_le ..).trans ?_
  rw [degreeOf_C,zero_add]
  exact degreeOf_pow_le ..
theorem cancel_low (hv : degreeOf 1 P ≤ 1) (Q : Panel) (w : ℕ) : degreeOf 1 (cancel P Q w) = 0 := by
  refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d _ => ?_))
  simpa [uVar,zVar,xVar,degreeOf_X] using term_degree (bias_low hv).le (slope_low hv).le
    w d (Q.coeff d)
theorem cancel_degree (hu : jdeg P ≤ 3) (hj : jdeg Q ≤ B) (hw : degreeOf 1 Q ≤ w) :
    degreeOf 0 (cancel P Q w) ≤ B+2*w := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd => ?_)
  have h₀ := (bias_degree (i := 0) (by decide) P).trans ((degree0 P).trans hu)
  have h₁ := (slope_deg P).trans (show jdeg P-1 ≤ 2 by omega)
  refine (term_degree h₀ h₁ w d _).trans ?_
  have hc := jdeg_le.mp hj d hd
  have he := degreeOf_le_iff.mp hw d hd
  simp [uVar,zVar,xVar,degreeOf_X]
  omega
theorem cancel_seed (P : Panel) (hw : degreeOf 1 Q ≤ w) :
    degreeOf 3 (cancel P Q w) ≤ degreeOf 3 Q + w * degreeOf 3 P := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd => ?_)
  refine (term_degree (bias_degree (i := 3) (by decide) P) (slope_seed P) w d _).trans ?_
  have he := degreeOf_le_iff.mp hw d hd
  simp [uVar,zVar,xVar,degreeOf_X]
  rw [add_assoc,← Nat.add_mul,Nat.add_sub_of_le he]
  exact Nat.add_le_add_right (le_degreeOf_of_mem_support 3 hd) _
end Pressure
end Quartz72
end
end

/- QuartzHard -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def Solves (f : K → Polynomial L) (Γ : Finset K) (P : Panel) : Prop :=
  ∀ z ∈ Γ, sample (f z) (label z) P = 0
def ValuePrices (f : K → Polynomial L) (Γ : Finset K) : Prop :=
  ∀ {Δ : Finset K}, Δ ⊆ Γ → ∀ {P : Panel} {n e : ℕ}, P ≠ 0 → degreeOf 1 P = 0 →
    degreeOf 0 P ≤ n → degreeOf 3 P ≤ e → 2 ≤ n → n ≤ 448 → Solves f Δ P →
    10000*Δ.card ≤ 10000*n + 10000*(e+n) + 89000*(n-1)*(e+n)
structure GridData (A : I → Frame) (f : K → Polynomial L) (Γ : Finset K) : Prop where
  injective : Function.Injective fun i => (A i).α
  degree : ∀ z ∈ Γ, (f z).natDegree ≤ d₀
  hits : ∀ z ∈ Γ, target ≤ score A (f z) (label z)
  values : ValuePrices f Γ
variable {P Q : Panel} {A : I → Frame} {f : K → Polynomial L}
  {Γ Δ : Finset K} {q : I → ℕ} {E : ℕ}
theorem GridData.mono (h : GridData A f Γ) (hd : Δ ⊆ Γ) : GridData A f Δ where
  injective := h.injective
  degree z hz := h.degree z (hd hz)
  hits z hz := h.hits z (hd hz)
  values := fun hs => h.values (hs.trans hd)
theorem ValuePrices.small (h : ValuePrices f Γ) (hE : 42614129160 ≤ E)
    (hn : P ≠ 0) (hv : degreeOf 1 P = 0) (hx : jdeg P ≤ 2) (hz : degreeOf 3 P ≤ E)
    (hf : Solves f Γ P) : Γ.card ≤ 10*E := by
  have he := h (Subset.refl _) hn hv ((degree0 P).trans hx) hz le_rfl (by decide) hf
  omega
theorem ValuePrices.cubic (h : ValuePrices f Γ) (hE : 42614129160 ≤ E)
    (hn : P ≠ 0) (hv : degreeOf 1 P = 0) (hx : jdeg P ≤ 3) (hz : degreeOf 3 P ≤ E)
    (hf : Solves f Γ P) : Γ.card ≤ 19*E := by
  have he := h (Subset.refl _) hn hv ((degree0 P).trans hx) hz (by decide) (by decide) hf
  omega
theorem slope_two (hu : jdeg P ≤ 3) (hb : ¬degreeOf 0 (slope P) ≤ 1) :
    degreeOf 0 (slope P) = 2 ∧ jdeg P = 3 := by
  have hh := slope_deg P
  omega
theorem tip_ne (hb : degreeOf 0 (slope P) = 2) : tip P ≠ 0 := by
  have hh : ∃ d ∈ (slope P).support, d 0 = 2 := by
    by_contra! hn
    have hc : degreeOf 0 (slope P) ≤ 1 := by
      refine degreeOf_le_iff.mpr fun d hd => ?_
      have he := hn d hd
      have hz := le_degreeOf_of_mem_support 0 hd
      omega
    omega
  obtain ⟨d,hd,h₀⟩ := hh
  let e := vector 0 (d 1) (d 2) (d 3)
  have he : e + Finsupp.single 0 1 + Finsupp.single 0 1 = d := by
    ext i
    fin_cases i <;> simp [e,h₀]
  have h₂ : (2 : L) ≠ 0 := by
    change ((2 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  intro hz
  have hc : (pderiv 0 (pderiv 0 (slope P))).coeff e = 0 := by
    change (tip P).coeff e = 0
    rw [hz]; rfl
  rw [coeff_pderiv,coeff_pderiv,he] at hc
  have hh : e 0 = 0 := rfl
  rw [Finsupp.add_apply,Finsupp.single_eq_same,hh,Nat.zero_add,Nat.cast_one,Nat.cast_zero,
    zero_add,mul_one,one_add_one_eq_two] at hc
  exact mul_ne_zero (mem_support_iff.mp hd) h₂ hc
theorem mixed_ne (hb : degreeOf 0 (slope P) = 2) : mixed P ≠ 0 := by
  intro hz
  exact tip_ne hb (by rw [tip,hz,map_zero])
end Pressure
end Quartz72
end
end

/- QuartzPressure -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P Q : Panel} {A : I → Frame} {f : K → Polynomial L}
  {Γ Δ : Finset K} {q : I → ℕ} {E : ℕ}
theorem GridData.filtered (h : GridData A f Γ) (hE : 42614129160 ≤ E)
    (hi : Irreducible P) (hv : degreeOf 1 P = 1) (hu : jdeg P = 3)
    (hb : degreeOf 0 (slope P) = 2) (he : degreeOf 3 P ≤ E) (hf : Solves f Γ P)
    (hh : Profile A P q) (hl : ∀ z ∈ Γ, lost A (f z) (label z) q ≤ misses) :
    Γ.card ≤ 7910*E := by
  have hm : degreeOf 1 (mixed P) = 0 := Nat.eq_zero_of_le_zero
    ((degreeOf_pderiv_le ..).trans (slope_low hv.le).le)
  have hz : degreeOf 3 (mixed P) ≤ E :=
    (degreeOf_pderiv_le ..).trans ((slope_seed P).trans he)
  by_cases h₀ : Solves f Γ (mixed P)
  · have ht := ValuePrices.small h.values hE (mixed_ne hb) hm
      ((mixed_deg P).trans (by omega)) hz h₀
    omega
  by_cases h₁ : Solves f Γ (tip P)
  · have ht := ValuePrices.small h.values hE (tip_ne hb)
      (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ..).trans hm.le))
      ((tip_deg P).trans (by omega)) ((degreeOf_pderiv_le ..).trans hz) h₁
    omega
  unfold Solves at h₀ h₁
  push Not at h₀ h₁
  obtain ⟨z,hz,h₀⟩ := h₀
  obtain ⟨y,hy,h₁⟩ := h₁
  have h₂ := mixed_cap hh h.injective (h.degree z hz) h₀ hv.le (h.hits z hz) (hl z hz)
  have h₃ := tip_cap hh h.injective (h.degree y hy) h₁ hu.le hv.le
  obtain ⟨p,Q,hp,hnd,hj,hw,hd,hq⟩ := auxiliary hE he hi.ne_zero hu hv hh h.injective h₂ h₃
  have he' : degreeOf 3 (cancel P Q p.w) ≤ (p.k+p.w)*E := by
    rw [Nat.add_mul]
    exact (cancel_seed P hw).trans (Nat.add_le_add hd.le (Nat.mul_le_mul_left _ he))
  apply hp.price hE
  refine h.values (Subset.refl _) (cancel_ne hi hv hw hnd) (cancel_low hv.le _ _)
    (cancel_degree hu.le hj hw) he' hp.degree_limits.1 (hp.degree_limits.2.trans (by decide)) ?_
  intro z hz
  exact cancel_zero hw (hf z hz) (hq (f z) (label z) (h.degree z hz) (h.hits z hz) (hl z hz) (hf z hz))
theorem GridData.hard (h : GridData A f Γ) (hE : 42614129160 ≤ E)
    (hi : Irreducible P) (hv : degreeOf 1 P = 1) (hu : jdeg P ≤ 3)
    (hb : ¬degreeOf 0 (slope P) ≤ 1) (he : degreeOf 3 P + 3 ≤ E) (hf : Solves f Γ P) :
    Γ.card ≤ 9269*E := by
  obtain ⟨hb,hu⟩ := slope_two hu hb
  obtain ⟨q,hh⟩ := exists_profile A hi hu.le hv
  have hl := bad_price hh hi hu.le hv he hf
  let Δ := Γ.filter fun z => ¬misses < lost A (f z) (label z) q
  have hs : Δ ⊆ Γ := filter_subset ..
  have hm : ∀ z ∈ Δ, lost A (f z) (label z) q ≤ misses :=
    fun _ hz => le_of_not_gt (mem_filter.mp hz).2
  have hr := (h.mono hs).filtered hE hi hv hu hb (by omega)
    (fun z hz => hf z (hs hz)) hh hm
  have he' : (bad A q f Γ).card + Δ.card = Γ.card := card_filter_add_card_filter_not _
  omega
end Pressure
end Quartz72
end
end

/- QuartzSplit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P Q : Panel} {A : I → Frame} {f : K → Polynomial L}
  {Γ Δ : Finset K} {E : ℕ}
theorem find_slope (hv : degreeOf 1 P = 1) :
    ∃ Q : Panel, Q ∣ P ∧ Irreducible Q ∧ degreeOf 1 Q = 1 := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at hv
  | unit u hu =>
    have he := deg_dvd 1 (hu.dvd : u ∣ (1 : Panel)) one_ne_zero
    simp [hv] at he
  | mul Q J hQ hJ ih =>
    rw [degreeOf_mul_eq hJ.ne_zero hQ] at hv
    by_cases he : degreeOf 1 J = 1
    · exact ⟨J,dvd_mul_right ..,hJ,he⟩
    obtain ⟨R,hR,hi,hr⟩ := ih (by omega)
    exact ⟨R,dvd_mul_of_dvd_right hR _,hi,hr⟩
def WeakPrices (f : K → Polynomial L) (Γ : Finset K) (E : ℕ) : Prop :=
  ∀ {Δ : Finset K}, Δ ⊆ Γ → ∀ {P : Panel}, P ≠ 0 → degreeOf 1 P = 1 →
    jdeg P ≤ 3 → degreeOf 0 (slope P) ≤ 1 → degreeOf 3 P + 3 ≤ E →
    Solves f Δ P → Δ.card ≤ 9639*E+41
theorem GridData.full (h : GridData A f Γ) (hE : 42614129160 ≤ E)
    (hw : WeakPrices f Γ E) (hn : P ≠ 0) (hv : degreeOf 1 P ≤ 1) (hu : jdeg P ≤ 3)
    (he : degreeOf 3 P + 3 ≤ E) (hf : Solves f Γ P) : Γ.card ≤ 9650*E := by
  by_cases hz : degreeOf 1 P = 0
  · have hc := ValuePrices.cubic h.values hE hn hz hu (by omega) hf
    omega
  obtain ⟨Q,⟨R,rfl⟩,hi,hQ⟩ := find_slope (show degreeOf 1 P = 1 by omega)
  have hR := right_ne_zero_of_mul hn
  have hj : jdeg Q + jdeg R ≤ 3 := by
    rw [← show jdeg (Q*R) = jdeg Q + jdeg R from weightedTotalDegree_mul _ Q R hi.ne_zero hR]
    exact hu
  rw [degreeOf_mul_eq hi.ne_zero hR] at he hv
  have hc := degree1 Q
  let Δ := Γ.filter fun z => sample (f z) (label z) Q = 0
  let Ω := Γ.filter fun z => ¬sample (f z) (label z) Q = 0
  have hΔ : Δ ⊆ Γ := filter_subset ..
  have hΩ : Ω ⊆ Γ := filter_subset ..
  have hΔ' : Solves f Δ Q := fun _ hz => (mem_filter.mp hz).2
  have hΩ' : Solves f Ω R := by
    intro z hz
    have hs := hf z (hΩ hz)
    rw [map_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left (mem_filter.mp hz).2
  have hr := ValuePrices.small (h.mono hΩ).values hE hR
    (by omega) (by omega) (by omega) hΩ'
  have hsize : Δ.card + Ω.card = Γ.card := card_filter_add_card_filter_not _
  by_cases hb : degreeOf 0 (slope Q) ≤ 1
  · have hm := hw hΔ hi.ne_zero hQ (by omega) hb (by omega) hΔ'
    omega
  · have hm := (h.mono hΔ).hard hE hi hQ (by omega) hb (by omega) hΔ'
    omega
end Pressure
end Quartz72
end
end

/- QuartzEmbed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
abbrev CoeffPanel := MvPolynomial (Fin 4) (Polynomial L)
def xp : Polynomial L →+* Panel := Polynomial.eval₂RingHom MvPolynomial.C xVar
def gather : Panel →+* CoeffPanel :=
  eval₂Hom (MvPolynomial.C.comp Polynomial.C) ![MvPolynomial.X 0,MvPolynomial.X 1,
    MvPolynomial.C Polynomial.X,MvPolynomial.X 3]
def unpack : CoeffPanel →+* Panel := eval₂Hom xp MvPolynomial.X
def embed : Panel →+* Law := (MvPolynomial.map (algebraMap (Polynomial L) XField)).comp gather
@[simp] theorem xp_C (a : L) : xp (Polynomial.C a) = MvPolynomial.C a :=
  Polynomial.eval₂_C _ _
@[simp] theorem xp_X : xp Polynomial.X = xVar := Polynomial.eval₂_X ..
theorem gather_inj : Function.Injective gather := by
  have hl : Function.LeftInverse unpack gather := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [gather,unpack,eval₂Hom_C,RingHom.comp_apply,eval₂Hom_C,xp_C]
    | add P Q hp hq => rw [map_add,map_add,hp,hq]
    | mul_X P i hp =>
      rw [map_mul,map_mul,hp]
      fin_cases i <;> simp [gather,unpack,xVar]
  exact hl.injective
theorem embed_inj : Function.Injective embed :=
  (MvPolynomial.map_injective _ (RatFunc.algebraMap_injective L)).comp gather_inj
theorem embed_ne {P : Panel} (h : P ≠ 0) : embed P ≠ 0 :=
  fun he => h (embed_inj (he.trans (map_zero embed).symm))
@[simp] theorem embed_C (a : L) : embed (MvPolynomial.C a) = MvPolynomial.C (RatFunc.C a) := by
  rw [embed,RingHom.comp_apply,gather,eval₂Hom_C,RingHom.comp_apply,map_C,RatFunc.algebraMap_C]
@[simp] theorem embed_U : embed uVar = MvPolynomial.X 0 := by
  simp [embed,gather,uVar]
@[simp] theorem embed_V : embed vVar = MvPolynomial.X 1 := by
  simp [embed,gather,vVar]
@[simp] theorem embed_X : embed xVar = MvPolynomial.C RatFunc.X := by
  simp [embed,gather,xVar,RatFunc.algebraMap_X]
@[simp] theorem embed_Z : embed zVar = MvPolynomial.X 3 := by
  simp [embed,gather,zVar]
theorem embed_xp (b : Polynomial L) :
    embed (xp b) = MvPolynomial.C (algebraMap (Polynomial L) XField b) := by
  induction b using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,xp_C,xp_X,map_mul,map_pow,
      embed_C,embed_X,map_mul,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C,map_mul,map_pow]
def lifted (g : Decoders) (z : K) : Fin 4 → XField :=
  ![physical (g z),physical (g z).derivative,0,seed z]
theorem embed_eval (P : Panel) (g : Decoders) (z : K) :
    eval (lifted g z) (embed P) =
      algebraMap (Polynomial L) XField (sample (liftPoly (g z)) (label z) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [embed_C,eval_C,sample,insert_C,RatFunc.algebraMap_C]
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X P i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp]
    congr 1
    fin_cases i <;> simp [lifted,gather,embed,sample,insert,physical,seed,label,
      K1_14.liftPoly,Polynomial.derivative_map,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
end Pressure
end Quartz72
end
end

/- QuartzSupport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def Thin (P : Panel) := ∀ d ∈ P.support, d 1 = 0 ∨ d 0 + d 1 ≤ 2
def reduced (d : Exp) := vector (d 0) (d 1) 0 (d 3)
theorem embed_mono (d : Exp) (a : L) :
    embed (monomial d a) = monomial (reduced d) (RatFunc.C a * RatFunc.X^(d 2)) := by
  rw [monomial4,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
    embed_C,embed_U,embed_V,embed_X,embed_Z,monomial_eq,Finsupp.prod_fintype _ _
    (fun _ => pow_zero _),Fin.prod_univ_four,reduced,vector₀,vector₁,vector₂,vector₃,
    map_mul,map_pow,pow_zero]
  ring
variable {P : Panel} {d : Exp} {i : Fin 4} {B w E : ℕ}
theorem embed_index (hd : d ∈ (embed P).support) :
    ∃ e ∈ P.support, reduced e = d := by
  rw [P.as_sum,map_sum] at hd
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp (support_sum hd)
  refine ⟨e,he,?_⟩
  rw [embed_mono,support_monomial] at hm
  split at hm
  · exact (notMem_empty _ hm).elim
  · exact (mem_singleton.mp hm).symm
theorem embed_jdeg (P : Panel) : jetDegree (embed P) ≤ jdeg P := by
  apply jetDegree_le
  intro d hd
  obtain ⟨e,he,rfl⟩ := embed_index hd
  exact jdeg_index (d := e) he
theorem embed_deg (P : Panel) (i : Fin 4) : degreeOf i (embed P) ≤ degreeOf i P := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨e,he,rfl⟩ := embed_index hd
  refine le_trans ?_ (le_degreeOf_of_mem_support _ he)
  fin_cases i <;> simp [reduced]
theorem embed_deg₂ (P : Panel) : degreeOf 2 (embed P) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨e,he,rfl⟩ := embed_index hd
  exact le_rfl
theorem embed_slope (hp : Thin P) : degreeOf 0 (pderiv 1 (embed P)) ≤ 1 := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨e,he,hd'⟩ := embed_index (pderiv_index hd)
  have he₀ := DFunLike.congr_fun hd' 0
  have he₁ := DFunLike.congr_fun hd' 1
  simp [reduced] at he₀ he₁
  have := hp e he
  omega
theorem thin_of (hv : degreeOf 1 P ≤ 1) (hl : degreeOf 0 (slope P) ≤ 1) : Thin P := by
  intro d hd
  by_cases he : d 1 = 0
  · exact Or.inl he
  have hh := degreeOf_le_iff.mp hv d hd
  have he' : d 1 = 1 := by omega
  let m := d - Finsupp.single 1 1
  have hm : m + Finsupp.single 1 1 = d := by
    ext i
    by_cases hi : i = 1
    · subst i; simp [m,he']
    · simp [m,hi]
  have hₘ : m ∈ (slope P).support := by
    rw [slope,mem_support_iff,coeff_pderiv,hm]
    simpa [m,he'] using mem_support_iff.mp hd
  have ht := degreeOf_le_iff.mp hl m hₘ
  simp [m] at ht
  omega
end Pressure
end Quartz72
end
end

/- QuartzDen -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P : Panel} {H : Law} {i : Fin 4} {d : Exp} {w n : ℕ}
theorem xp_wt (w : Fin 4 → ℕ) (hw : w 2 = 0) (b : Polynomial L) :
    weightedTotalDegree w (xp b) = 0 := by
  induction b using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((wt_add ..).trans (by rw [hP,hQ,max_self]))
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,xp_C,xp_X]
    exact Nat.eq_zero_of_le_zero ((weightedTotalDegree_mul_le ..).trans
      ((Nat.add_le_add_left (weightedTotalDegree_pow_le ..) _).trans
        (by rw [weightedTotalDegree_C,wt_var,hw,mul_zero,zero_add])))
theorem xp_deg (hi : i ≠ 2) (b : Polynomial L) : degreeOf i (xp b) = 0 := by
  rw [← weightedTotalDegree_piSingle]
  exact xp_wt _ (Pi.single_eq_of_ne hi.symm _) _
def clearLaw (H : Law) (v : Exp → Polynomial L) : Panel :=
  ∑ d ∈ H.support, xp (v d) * monomial d 1
theorem clear_jdeg (H : Law) (v : Exp → Polynomial L) :
    jdeg (clearLaw H v) ≤ jetDegree H := by
  refine wt_sum _ _ _ fun d hd => ?_
  refine (weightedTotalDegree_mul_le ..).trans ?_
  rw [xp_wt _ (by decide),zero_add,weightedTotalDegree_monomial _ _ _ one_ne_zero,exp_weight]
  simpa using jet_index hd
theorem clear_deg (hi : i ≠ 2) (H : Law) (v : Exp → Polynomial L) :
    degreeOf i (clearLaw H v) ≤ degreeOf i H := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd => ?_)
  refine (degreeOf_mul_le ..).trans ?_
  rw [xp_deg hi,zero_add,degreeOf_monomial_eq _ _ one_ne_zero]
  exact le_degreeOf_of_mem_support _ hd
theorem embed_clear (hc : degreeOf 2 H = 0) {v : Exp → Polynomial L} {b : XField}
    (hv : ∀ d ∈ H.support, algebraMap (Polynomial L) XField (v d) = b * H.coeff d) :
    embed (clearLaw H v) = MvPolynomial.C b * H := by
  rw [clearLaw,map_sum]
  conv_rhs => rhs; rw [H.as_sum]
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have he : d 2 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hd).trans hc.le)
  have hr : reduced d = d := by ext j; fin_cases j <;> simp [reduced,he]
  rw [map_mul,embed_xp,hv d hd,embed_mono,hr,he,pow_zero,map_one,one_mul,
    map_mul,mul_assoc,C_mul_monomial,mul_one]
theorem clear_exists (H : Law) (hc : degreeOf 2 H = 0) :
    ∃ (P : Panel) (b : XField), b ≠ 0 ∧ embed P = MvPolynomial.C b * H ∧
      jdeg P ≤ jetDegree H ∧ degreeOf 1 P ≤ degreeOf 1 H ∧ degreeOf 3 P ≤ degreeOf 3 H := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (Polynomial L)) H.support (fun d => H.coeff d)
  have hu (d : Exp) : ∃ u : Polynomial L, d ∈ H.support →
      algebraMap (Polynomial L) XField u = algebraMap (Polynomial L) XField b.val * H.coeff d := by
    by_cases hd : d ∈ H.support
    · have hm : ∃ u : Polynomial L, algebraMap (Polynomial L) XField u =
          algebraMap (Polynomial L) XField b.val * H.coeff d := by
        rw [← Algebra.smul_def]
        exact hb d hd
      obtain ⟨u,h⟩ := hm
      exact ⟨u,fun _ => h⟩
    · exact ⟨0,fun h => (hd h).elim⟩
  choose v hv using hu
  exact ⟨clearLaw H v,_,(map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr
    (nonZeroDivisors.ne_zero b.property),embed_clear hc hv,clear_jdeg H v,
    clear_deg (by decide) H v,clear_deg (by decide) H v⟩
end Pressure
end Quartz72
end
end

/- QuartzRaw -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P : Panel} {H : Law} {d : Exp} {E : ℕ}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def raw (g : Decoders) (z : K) := liftPoly (g z)
theorem reindex_index {f : Exp → Exp} (hd : d ∈ (reindex H H.support f).support) :
    ∃ e ∈ H.support, f e = d := by
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp (support_sum hd)
  refine ⟨e,he,?_⟩
  rw [support_monomial] at hm
  split at hm
  · exact (notMem_empty _ hm).elim
  · exact (mem_singleton.mp hm).symm
theorem pack_jdeg (H : Law) : jetDegree (pack H) ≤ jetDegree H := by
  apply jetDegree_le
  intro d hd
  obtain ⟨e,he,rfl⟩ := reindex_index (H := H) (f := packExp) hd
  rw [packExp0,packExp1]
  exact jet_index he
theorem raw_law (hn : H ≠ 0) (hm : degreeOf 2 H < p)
    (hx : jetDegree H ≤ 3) (hv : degreeOf 1 H ≤ 1) (he : seedDegree H ≤ E)
    (hc : Counts g Γ H) :
    ∃ P : Panel, P ≠ 0 ∧ jdeg P ≤ 3 ∧ degreeOf 1 P ≤ 1 ∧ degreeOf 3 P ≤ E ∧
      Solves (raw g) Γ P := by
  obtain ⟨P,b,hb,h₀,h₁,h₂,h₃⟩ := clear_exists (pack H) (pack_degree2 H)
  have hp : P ≠ 0 := by
    intro hz
    rw [hz,map_zero] at h₀
    exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hn) h₀.symm
  refine ⟨P,hp,h₁.trans ((pack_jdeg H).trans hx),h₂.trans ((pack_degree1 H).trans hv),
    h₃.trans ((pack_degree3 H).trans he),?_⟩
  intro z hz
  apply RatFunc.algebraMap_injective L
  rw [raw,← embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
  exact mul_eq_zero_of_right _ (hc z hz)
theorem raw_value (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) :
    ValuePrices (raw g) Γ := by
  intro Δ hs P n e hn hv hu he hlo hhi hf
  refine h.scalar_small (hs.trans hΓ) (embed_ne hn)
    (Nat.eq_zero_of_le_zero ((embed_deg P 1).trans hv.le)) (embed_deg₂ P)
    ((embed_deg P 0).trans hu) ((embed_deg P 3).trans (he.trans (Nat.le_add_right e n))) hlo hhi ?_
  intro z hz
  have hh : eval (Curve.scalarPoint g z) (embed P) = eval (lifted g z) (embed P) := by
    rw [eval_eq',eval_eq']
    refine sum_congr rfl fun d hd => ?_
    have he' := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans
      ((embed_deg P 1).trans hv.le))
    rw [Fin.prod_univ_four,Fin.prod_univ_four,he',pow_zero,pow_zero]
    rfl
  rw [hh,embed_eval]
  exact (congrArg _ (hf z hz)).trans (map_zero _)
end Pressure
end Quartz72
end
end
end UnitRevisedNorth053

section UnitRevisedNorth054
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzHom -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
structure Map2 where
  D : Panel
  U : Panel
  V : Panel
def index (d : Exp) := d 0 + 2*d 1
namespace Map2
variable (M : Map2) {n : ℕ} {P : Panel}
def mono (n : ℕ) (d : Exp) (a : L) :=
  MvPolynomial.C a * M.U^(d 0) * M.V^(d 1) * xVar^(d 2) * zVar^(d 3) * M.D^(n-index d)
def lift (n : ℕ) (P : Panel) := ∑ d ∈ P.support, M.mono n d (P.coeff d)
theorem index_bound {d : Exp} (hx : jdeg P + degreeOf 1 P ≤ n) (hd : d ∈ P.support) :
    index d ≤ n := by
  have h₀ := jdeg_index hd
  have h₁ := le_degreeOf_of_mem_support 1 hd
  unfold index
  omega
variable {R : Type} [CommRing R] (ρ τ : Panel →+* R)
structure Respects : Prop where
  ground : ∀ a, ρ (MvPolynomial.C a) = τ (MvPolynomial.C a)
  x : ρ xVar = τ xVar
  z : ρ zVar = τ zVar
  u : ρ M.U = ρ M.D * τ uVar
  v : ρ M.V = ρ M.D^2 * τ vVar
variable {M ρ τ}
theorem Respects.read_mono (h : M.Respects ρ τ) {d : Exp} (hn : index d ≤ n) (a : L) :
    ρ (M.mono n d a) = ρ M.D^n * τ (monomial d a) := by
  have he : ρ M.D^n = ρ M.D^(d 0) * (ρ M.D^2)^(d 1) * ρ M.D^(n-index d) := by
    rw [← pow_mul,← pow_add,← pow_add,show d 0+2*d 1 = index d by rfl,Nat.add_sub_of_le hn]
  rw [he,mono,monomial4]
  simp only [map_mul,map_pow,h.ground,h.x,h.z,h.u,h.v,mul_pow]
  ring
theorem Respects.read (h : M.Respects ρ τ) (hx : jdeg P + degreeOf 1 P ≤ n) :
    ρ (M.lift n P) = ρ M.D^n * τ P := by
  rw [lift,map_sum]
  conv_rhs => rhs; rw [P.as_sum,map_sum]
  rw [mul_sum]
  exact sum_congr rfl fun d hd => h.read_mono (index_bound hx hd) _
theorem Respects.zero (h : M.Respects ρ τ) (hx : jdeg P + degreeOf 1 P ≤ n)
    (he : τ P = 0) : ρ (M.lift n P) = 0 := by
  rw [h.read hx,he,mul_zero]
theorem mono_wt (M : Map2) (w : Fin 4 → ℕ) (n : ℕ) (d : Exp) (a : L) :
    weightedTotalDegree w (M.mono n d a) ≤
      d 0 * weightedTotalDegree w M.U + d 1 * weightedTotalDegree w M.V +
      d 2*w 2 + d 3*w 3 + (n-index d)*weightedTotalDegree w M.D := by
  refine (weightedTotalDegree_mul_le ..).trans (Nat.add_le_add ?_ (weightedTotalDegree_pow_le ..))
  refine (weightedTotalDegree_mul_le ..).trans (Nat.add_le_add ?_ ?_)
  · refine (weightedTotalDegree_mul_le ..).trans (Nat.add_le_add ?_ ?_)
    · refine (weightedTotalDegree_mul_le ..).trans (Nat.add_le_add ?_ (weightedTotalDegree_pow_le ..))
      refine (weightedTotalDegree_mul_le ..).trans ?_
      rw [weightedTotalDegree_C,zero_add]
      exact weightedTotalDegree_pow_le ..
    · refine (weightedTotalDegree_pow_le ..).trans ?_
      rw [wt_var]
  · refine (weightedTotalDegree_pow_le ..).trans ?_
    rw [wt_var]
theorem mono_deg (M : Map2) (i : Fin 4) (hi : i ≠ 2) (n : ℕ) (d : Exp) (a : L) :
    degreeOf i (M.mono n d a) ≤
      d 0 * degreeOf i M.U + d 1 * degreeOf i M.V + (if i = 3 then d 3 else 0) +
      (n-index d)*degreeOf i M.D := by
  have he := mono_wt M (Pi.single i 1) n d a
  fin_cases i <;> simp at he hi ⊢ <;> exact he
end Map2
end Pressure
end Quartz72
end
end

/- QuartzGauge -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Map2
variable {M : Map2} {d : Exp} {P : Panel} {n : ℕ}
structure Linear (M : Map2) : Prop where
  hd : jdeg M.D = 0
  hu : jdeg M.U ≤ 1
  hv : jdeg M.V ≤ 1
  hs : degreeOf 1 M.U = 0
theorem Linear.mono_jet (h : M.Linear) (n : ℕ) (d : Exp) (a : L) :
    jdeg (M.mono n d a) ≤ d 0+d 1 := by
  refine (mono_wt ..).trans ?_
  have hu := Nat.mul_le_mul_left (d 0) h.hu
  have hv := Nat.mul_le_mul_left (d 1) h.hv
  have hd := h.hd
  unfold jdeg at hu hv hd
  simp [hd]
  omega
theorem Linear.mono_slope (h : M.Linear) (n : ℕ) (d : Exp) (a : L) :
    degreeOf 1 (M.mono n d a) ≤ d 1 := by
  refine (mono_deg M 1 (by decide) ..).trans ?_
  have hd : degreeOf 1 M.D = 0 := Nat.eq_zero_of_le_zero ((degree1 _).trans h.hd.le)
  have hv := Nat.mul_le_mul_left (d 1) ((degree1 M.V).trans h.hv)
  simp [hd,h.hs]
  simpa using hv
theorem Linear.jet (h : M.Linear) (n : ℕ) (P : Panel) :
    jdeg (M.lift n P) ≤ jdeg P :=
  wt_sum _ _ _ fun _ hd => (h.mono_jet ..).trans (jdeg_index hd)
theorem Linear.slope (h : M.Linear) (n : ℕ) (P : Panel) :
    degreeOf 1 (M.lift n P) ≤ degreeOf 1 P :=
  (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun _ hd =>
    (h.mono_slope ..).trans (le_degreeOf_of_mem_support 1 hd))
theorem Linear.thin (h : M.Linear) (n : ℕ) (hp : Thin P) : Thin (M.lift n P) := by
  intro d hd
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp (support_sum hd)
  rcases hp e he with hh|hh
  · exact Or.inl (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hm).trans
      ((h.mono_slope ..).trans hh.le)))
  · exact Or.inr ((jdeg_index hm).trans ((h.mono_jet ..).trans hh))
theorem seed_out (h₀ : degreeOf 3 M.D = 0) (h₁ : degreeOf 3 M.U ≤ 1)
    (h₂ : degreeOf 3 M.V ≤ 1) (n : ℕ) (P : Panel) :
    degreeOf 3 (M.lift n P) ≤ degreeOf 3 P + jdeg P := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd =>
    (mono_deg M 3 (by decide) ..).trans ?_)
  have hu := Nat.mul_le_mul_left (d 0) h₁
  have hv := Nat.mul_le_mul_left (d 1) h₂
  have hz := le_degreeOf_of_mem_support 3 hd
  have hj := jdeg_index hd
  simp only [h₀,↓reduceIte,mul_zero,add_zero]
  omega
theorem seed_in (h₀ : degreeOf 3 M.D ≤ 1) (h₁ : degreeOf 3 M.U ≤ 1)
    (h₂ : degreeOf 3 M.V ≤ 2) (hx : jdeg P + degreeOf 1 P ≤ n) :
    degreeOf 3 (M.lift n P) ≤ degreeOf 3 P + n := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd =>
    (mono_deg M 3 (by decide) ..).trans ?_)
  have hu := Nat.mul_le_mul_left (d 0) h₁
  have hv := Nat.mul_le_mul_left (d 1) h₂
  have hz := le_degreeOf_of_mem_support 3 hd
  have ht := Nat.mul_le_mul_left (n-index d) h₀
  have hh := index_bound hx hd
  simp only [↓reduceIte]
  unfold index at *
  omega
end Map2
end Pressure
end Quartz72
end
end

/- QuartzSwap -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
structure Switch where
  B : Panel
  F : Panel
  G : Panel
namespace Switch
variable (J : Switch) {P : Panel} {n : ℕ}
def rev : Switch := ⟨J.F,J.B,-J.G⟩
def N := J.F * uVar + J.G
def dN := pderiv 2 J.F * uVar + J.F * vVar + pderiv 2 J.G
def map2 : Map2 := ⟨J.B,J.N,J.B*J.dN-pderiv 2 J.B*J.N⟩
structure Base : Prop where
  b : jdeg J.B = 0
  f : jdeg J.F = 0
  g : jdeg J.G = 0
  bn : J.B ≠ 0
  fn : J.F ≠ 0
variable {J}
theorem base_deriv (h : jdeg P = 0) : jdeg (pderiv 2 P) = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine jdeg_le.mpr fun d hd => ?_
  have he := (jdeg_index (derivative_index hd)).trans h.le
  simpa using he
theorem base_slope (h : jdeg P = 0) : degreeOf 1 P = 0 :=
  Nat.eq_zero_of_le_zero ((degree1 P).trans h.le)
theorem Base.revBase (h : J.Base) : J.rev.Base where
  b := h.f
  f := h.b
  g := by
    apply Nat.eq_zero_of_le_zero
    apply jdeg_le.mpr
    intro d hd
    have hd' : d ∈ J.G.support := by
      rw [mem_support_iff] at *
      change (-J.G).coeff d ≠ 0 at hd
      simpa using hd
    exact (jdeg_index hd').trans h.g.le
  bn := h.fn
  fn := h.bn
theorem Base.base_linear (h : J.Base) : J.map2.Linear := by
  have hu : jdeg uVar = 1 := wt_var _ _
  have hv : jdeg vVar = 1 := wt_var _ _
  have hm : jdeg J.N ≤ 1 := by
    refine (wt_add ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_)
      (h.g.le.trans (Nat.zero_le _)))
    change jdeg J.F + jdeg uVar ≤ 1
    rw [h.f,hu]
  have hn : jdeg J.dN ≤ 1 := by
    refine (wt_add ..).trans (max_le ((wt_add ..).trans (max_le
      ((weightedTotalDegree_mul_le ..).trans ?_) ((weightedTotalDegree_mul_le ..).trans ?_)))
      ((base_deriv h.g).le.trans (Nat.zero_le _)))
    · change jdeg (pderiv 2 J.F) + jdeg uVar ≤ 1
      rw [base_deriv h.f,hu]
    · change jdeg J.F + jdeg vVar ≤ 1
      rw [h.f,hv]
  refine ⟨h.b,hm,?_,?_⟩
  · refine (wt_sub ..).trans (max_le ((weightedTotalDegree_mul_le ..).trans ?_)
      ((weightedTotalDegree_mul_le ..).trans ?_))
    · change jdeg J.B + jdeg J.dN ≤ 1
      rwa [h.b,zero_add]
    · change jdeg (pderiv 2 J.B) + jdeg J.N ≤ 1
      rwa [base_deriv h.b,zero_add]
  · apply Nat.eq_zero_of_le_zero
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
      (base_slope h.g).le)
    rw [base_slope h.f,uVar,degreeOf_X_of_ne (by decide : (1 : Fin 4) ≠ 0)]
theorem Base.out_seed (h : J.Base)
    (hb : degreeOf 3 J.B = 0) (hf : degreeOf 3 J.F ≤ 1) (hg : degreeOf 3 J.G ≤ 1)
    (n : ℕ) (P : Panel) :
    degreeOf 3 (J.map2.lift n P) ≤ degreeOf 3 P + jdeg P := by
  have hu : degreeOf 3 J.N ≤ 1 := by
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) hg)
    simpa [uVar,degreeOf_X] using hf
  have hd : degreeOf 3 J.dN ≤ 1 := by
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le
      ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_)))
      ((degreeOf_pderiv_le ..).trans hg))
    · simpa [uVar,degreeOf_X] using (degreeOf_pderiv_le 2 3 J.F).trans hf
    · simpa [vVar,degreeOf_X] using hf
  refine Map2.seed_out hb hu ?_ n P
  refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
    ((degreeOf_mul_le ..).trans ?_))
  · rwa [hb,zero_add]
  · exact (Nat.add_le_add ((degreeOf_pderiv_le ..).trans hb.le) hu).trans (by decide)
theorem Base.in_seed (h : J.Base)
    (hb : degreeOf 3 J.B = 0) (hf : degreeOf 3 J.F ≤ 1) (hg : degreeOf 3 J.G ≤ 1)
    (hx : jdeg P + degreeOf 1 P ≤ n) :
    degreeOf 3 (J.rev.map2.lift n P) ≤ degreeOf 3 P + n := by
  have hg' : degreeOf 3 (-J.G) ≤ 1 := by
    rw [degreeOf_neg]
    exact hg
  have hu : degreeOf 3 J.rev.N ≤ 1 := by
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) hg')
    simp [rev,hb,uVar,degreeOf_X]
  have hd : degreeOf 3 J.rev.dN ≤ 1 := by
    refine (degreeOf_add_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le
      ((degreeOf_mul_le ..).trans ?_) ((degreeOf_mul_le ..).trans ?_)))
      ((degreeOf_pderiv_le ..).trans hg'))
    · have he := (degreeOf_pderiv_le 2 3 J.B).trans hb.le
      simp [rev,uVar,degreeOf_X]
      omega
    · simp [rev,hb,vVar,degreeOf_X]
  refine Map2.seed_in hf hu ?_ hx
  refine (degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
    ((degreeOf_mul_le ..).trans ?_))
  · exact Nat.add_le_add hf hd
  · exact Nat.add_le_add ((degreeOf_pderiv_le ..).trans hf) hu
end Switch
end Pressure
end Quartz72
end
end

/- QuartzInverse -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Switch
abbrev FieldP := FractionRing Panel
abbrev inc := algebraMap Panel FieldP
def backU (J : Switch) := (inc J.B * inc uVar-inc J.G)/inc J.F
def backV (J : Switch) :=
  (inc J.B * inc vVar+inc (pderiv 2 J.B)*inc uVar-
    inc (pderiv 2 J.F)*J.backU-inc (pderiv 2 J.G))/inc J.F
def back (J : Switch) : Panel →+* FieldP :=
  eval₂Hom (inc.comp MvPolynomial.C) ![J.backU,J.backV,inc xVar,inc zVar]
theorem back_u (J : Switch) : J.back uVar = J.backU := eval₂Hom_X' ..
theorem back_v (J : Switch) : J.back vVar = J.backV := eval₂Hom_X' ..
theorem inc_ne {P : Panel} (hn : P ≠ 0) : inc P ≠ 0 :=
  (map_ne_zero_iff inc (IsFractionRing.injective Panel FieldP)).mpr hn
theorem fixed_base (J : Switch) {P : Panel} (hp : jdeg P = 0) : J.back P = inc P := by
  rw [P.as_sum,map_sum,map_sum]
  refine sum_congr rfl fun d hd => ?_
  have hx := (jdeg_index hd).trans hp.le
  rw [monomial4,show d 0 = 0 by omega,show d 1 = 0 by omega,pow_zero,pow_zero]
  simp [back,xVar,zVar]
variable {J : Switch}
theorem Base.back_N (h : J.Base) : J.back J.N = inc J.B * inc uVar := by
  rw [N,map_add,map_mul,fixed_base _ h.f,fixed_base _ h.g]
  rw [back_u]
  rw [backU,mul_div_cancel₀ _ (inc_ne h.fn),sub_add_cancel]
theorem Base.back_dN (h : J.Base) :
    J.back J.dN = inc J.B * inc vVar + inc (pderiv 2 J.B)*inc uVar := by
  rw [dN,map_add,map_add,map_mul,map_mul,fixed_base _ (base_deriv h.f),
    fixed_base _ h.f,fixed_base _ (base_deriv h.g)]
  rw [back_u,back_v]
  rw [backV,mul_div_cancel₀ _ (inc_ne h.fn)]
  ring
theorem Base.back_spec (h : J.Base) : J.map2.Respects J.back inc := by
  refine ⟨fun a => eval₂Hom_C ..,eval₂Hom_X' ..,eval₂Hom_X' ..,?_,?_⟩
  · change J.back J.N = J.back J.B * inc uVar
    rw [h.back_N,fixed_base _ h.b]
  · change J.back (J.B * J.dN - pderiv 2 J.B * J.N) = J.back J.B ^ 2 * inc vVar
    rw [map_sub,map_mul,map_mul,h.back_N,h.back_dN,fixed_base _ h.b,
      fixed_base _ (base_deriv h.b)]
    ring
theorem Base.lift_ne (h : J.Base) {P : Panel} {n : ℕ} (hn : P ≠ 0)
    (hx : jdeg P + degreeOf 1 P ≤ n) : J.map2.lift n P ≠ 0 := by
  intro hz
  have he := h.back_spec.read hx
  rw [hz,map_zero] at he
  have hm : J.back J.map2.D ≠ 0 := (fixed_base J h.b).trans_ne (inc_ne h.bn)
  exact mul_ne_zero (pow_ne_zero _ hm) (inc_ne hn) he.symm
end Switch
end Pressure
end Quartz72
end
end

/- QuartzFitted -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
lemma derivative_static {P : Panel} (hp : jdeg P = 0) (f : Polynomial L) (z : L) :
    sample f z (pderiv 2 P) = (sample f z P).derivative := by
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun d hd => ?_
  have h := (jdeg_index hd).trans hp.le
  have hx : d 0 = 0 := by omega
  have hv : d 1 = 0 := by omega
  rw [monomial4,hx,hv,pow_zero,pow_zero,one_mul,one_mul,pderiv_C_mul,pderiv_mul,
    pderiv_pow,pderiv_pow]
  simp [sample,insert,xVar,zVar,pderiv_X,Polynomial.derivative_pow]
theorem read_u (f : Polynomial L) (z : L) : sample f z uVar = f := insert_U ..
theorem read_v (f : Polynomial L) (z : L) : sample f z vVar = f.derivative := insert_V ..
namespace Switch
variable {J : Switch} {f g : Polynomial L} {z : L}
def Fit (J : Switch) (f g : Polynomial L) (z : L) : Prop :=
  sample f z J.B * g = sample f z J.F * f + sample f z J.G
theorem Base.fit_rev (h : J.Base) (hh : J.Fit f g z) : J.rev.Fit g f z := by
  change sample g z J.F * f = sample g z J.B * g + sample g z (-J.G)
  rw [map_neg,sample_fixed h.f g f,sample_fixed h.b g f,sample_fixed h.g g f,hh]
  ring
theorem Base.fit_spec (h : J.Base) (hh : J.Fit f g z) :
    J.map2.Respects (sample f z) (sample g z) := by
  refine ⟨fun a => by rw [sample,sample,insert_C,insert_C],
    by rw [sample,sample,insert_X,insert_X],
    by rw [sample,sample,insert_Z,insert_Z],?_,?_⟩
  · change sample f z (J.F*uVar+J.G) = sample f z J.B * sample g z uVar
    rw [map_add,map_mul,read_u,read_u]
    exact hh.symm
  · change sample f z (J.B*J.dN-pderiv 2 J.B*J.N) = sample f z J.B ^ 2 * sample g z vVar
    have hd := congrArg Polynomial.derivative hh
    rw [Polynomial.derivative_mul,Polynomial.derivative_add,Polynomial.derivative_mul] at hd
    have hN : sample f z J.N = sample f z J.B * g := by
      rw [N,map_add,map_mul,read_u]
      exact hh.symm
    have hdN : sample f z J.dN = (sample f z J.B).derivative * g +
        sample f z J.B * g.derivative := by
      rw [dN,map_add,map_add,map_mul,map_mul,derivative_static h.f,derivative_static h.g,read_u,read_v]
      exact hd.symm
    rw [map_sub,map_mul,map_mul,hN,hdN,derivative_static h.b,read_v]
    change _ = sample f z J.B ^ 2 * g.derivative
    ring
end Switch
end Pressure
end Quartz72
end
end

/- QuartzPrimitive -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {ι κ : Type} [Fintype ι]
theorem normalize_aux (M : κ → ι → Polynomial L) (x : L)
    (v : ι → Polynomial L) (i : ι) (hn : v i ≠ 0)
    (hv : ∀ z, ∑ j, v j * M z j = 0) :
    ∃ w : ι → Polynomial L, (∃ j, (w j).eval x ≠ 0) ∧ ∀ z, ∑ j, w j * M z j = 0 := by
  by_cases hp : ∃ j, (v j).eval x ≠ 0
  · exact ⟨v,hp,hv⟩
  push Not at hp
  have hd (j : ι) := Polynomial.dvd_iff_isRoot.mpr (show (v j).IsRoot x from hp j)
  choose u hu using hd
  have hn' : u i ≠ 0 := by
    intro h
    exact hn ((hu i).trans (by rw [h,mul_zero]))
  have hv' (z : κ) : ∑ j, u j * M z j = 0 := by
    apply (mul_eq_zero.mp (show (Polynomial.X-Polynomial.C x) * (∑ j, u j * M z j) = 0 from ?_)).resolve_left
      (Polynomial.X_sub_C_ne_zero x)
    rw [mul_sum]
    simpa only [hu,mul_assoc] using hv z
  exact normalize_aux M x u i hn' hv'
termination_by (v i).natDegree
decreasing_by
  rw [hu i,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hn',Polynomial.natDegree_X_sub_C]
  omega
theorem normalize (M : κ → ι → Polynomial L) (x : L)
    (v : ι → XField) (hn : v ≠ 0)
    (hv : ∀ z, ∑ j, v j * algebraMap (Polynomial L) XField (M z j) = 0) :
    ∃ w : ι → Polynomial L, (∃ j, (w j).eval x ≠ 0) ∧ ∀ z, ∑ j, w j * M z j = 0 := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial L)) v
  have hu (j : ι) : ∃ f : Polynomial L, algebraMap (Polynomial L) XField f =
      algebraMap (Polynomial L) XField b.val * v j := by
    rw [← Algebra.smul_def]
    exact hb j
  choose u h using hu
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  refine normalize_aux M x u i ?_ ?_
  · have hb' : b.val ≠ 0 := nonZeroDivisors.ne_zero b.property
    have hb'' := (map_ne_zero_iff _ (RatFunc.algebraMap_injective L)).mpr hb'
    intro hz
    have he := h i
    rw [hz,map_zero] at he
    exact mul_ne_zero hb'' hi he.symm
  · intro z
    apply RatFunc.algebraMap_injective L
    rw [map_sum,map_zero]
    simp only [map_mul,h,mul_assoc,← mul_sum,hv,mul_zero]
end Sheet
end Quartz72
end
end

/- QuartzAxisSix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Six
abbrev Spot (e : ℕ) := Fin 6 × Fin (e+1)
variable {e : ℕ}
section Algebra
variable {R : Type} [CommRing R]
def jets (u v : R) : Fin 6 → R := ![1,u,u^2,v,u*v,u^3]
def entry (e : ℕ) (u v z : R) (i : Spot e) := z^(i.2 : ℕ) * jets u v i.1
def coef (P : Spot e → R) (z : R) (i : Fin 6) := ∑ k : Fin (e+1), P (i,k) * z^(k:ℕ)
def value6 (P : Spot e → R) (u v z : R) :=
  coef P z 0 + coef P z 1 * u + coef P z 2 * u^2 + coef P z 3 * v + coef P z 4 * (u*v) + coef P z 5 * u^3
theorem entry_eq (P : Spot e → R) (u v z : R) :
    ∑ i, P i * entry e u v z i = value6 P u v z := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin 6) :
      (∑ k, P (i,k) * entry e u v z (i,k)) = coef P z i * jets u v i := by
    simp only [entry,coef,sum_mul,mul_assoc]
  simp_rw [h]
  rw [Fin.sum_univ_six]
  change coef P z 0 * 1 + _ + _ + _ + _ + _ = _
  rw [mul_one]
  rfl
theorem entry_map {S : Type} [CommRing S] (j : R →+* S) (u v z : R) (i : Spot e) :
    j (entry e u v z i) = entry e (j u) (j v) (j z) i := by
  have h (a : Fin 6) : j (jets u v a) = jets (j u) (j v) a := by
    fin_cases a <;> simp [jets]
  rw [entry,entry,map_mul,map_pow,h]
def center (P : Spot e → R) (y : R) (i : Spot e) :=
  ![P (0,i.2) + P (1,i.2)*y + P (2,i.2)*y^2 + P (5,i.2)*y^3,
    P (1,i.2) + 2*P (2,i.2)*y + 3*P (5,i.2)*y^2, P (2,i.2) + 3*P (5,i.2)*y,
    P (3,i.2) + P (4,i.2)*y,P (4,i.2),P (5,i.2)] i.1
theorem center_ne {P : Spot e → R} (hn : P ≠ 0) (y : R) : center P y ≠ 0 := by
  intro hz
  apply hn
  funext i
  obtain ⟨a,k⟩ := i
  have h₅ : P (5,k) = 0 := congrFun hz (5,k)
  have h₂ : P (2,k) + 3*P (5,k)*y = 0 := congrFun hz (2,k)
  simp only [h₅,mul_zero,zero_mul,add_zero] at h₂
  have h₄ : P (4,k) = 0 := congrFun hz (4,k)
  have h₁ : P (1,k) + 2*P (2,k)*y + 3*P (5,k)*y^2 = 0 := congrFun hz (1,k)
  have h₃ : P (3,k) + P (4,k)*y = 0 := congrFun hz (3,k)
  simp only [h₂,h₄,h₅,mul_zero,zero_mul,add_zero] at h₁ h₃
  have h₀ : P (0,k) + P (1,k)*y + P (2,k)*y^2 + P (5,k)*y^3 = 0 := congrFun hz (0,k)
  simp only [h₁,h₂,h₅,zero_mul,add_zero] at h₀
  fin_cases a
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
theorem center_eq (P : Spot e → R) (y u v z : R) :
    value6 (center P y) (u-y) v z = value6 P u v z := by
  have h₀ : coef (center P y) z 0 = coef P z 0 + coef P z 1*y + coef P z 2*y^2 + coef P z 5*y^3 := by
    simp only [coef,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (0,i) + P (1,i)*y + P (2,i)*y^2 + P (5,i)*y^3) * z^(i:ℕ) = _
    ring
  have h₁ : coef (center P y) z 1 = coef P z 1 + 2*coef P z 2*y + 3*coef P z 5*y^2 := by
    simp only [coef,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (1,i) + 2*P (2,i)*y + 3*P (5,i)*y^2) * z^(i:ℕ) = _
    ring
  have h₃ : coef (center P y) z 3 = coef P z 3 + coef P z 4*y := by
    simp only [coef,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (3,i) + P (4,i)*y) * z^(i:ℕ) = _
    ring
  have h₂ : coef (center P y) z 2 = coef P z 2 + 3*coef P z 5*y := by
    simp only [coef,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (2,i) + 3*P (5,i)*y) * z^(i:ℕ) = _
    ring
  have h₅ : coef (center P y) z 5 = coef P z 5 := rfl
  have h₄ : coef (center P y) z 4 = coef P z 4 := rfl
  rw [value6,value6,h₀,h₁,h₂,h₃,h₄,h₅]
  ring
end Algebra
theorem produce_primitive {κ : Type} (x y : L)
    (f : κ → Polynomial L) (a : κ → L) (P : Spot e → XField)
    (hn : P ≠ 0) (h : ∀ z, value6 P
      (algebraMap (Polynomial L) XField (f z))
      (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z)) = 0) :
    ∃ Q : Spot e → Polynomial L, (∃ i, (Q i).eval x ≠ 0) ∧
    ∀ z, value6 Q (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z)) = 0 := by
  let M (z : κ) := entry e (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z))
  let P' := center P (RatFunc.C y)
  have hv (z : κ) : ∑ j, P' j * algebraMap (Polynomial L) XField (M z j) = 0 := by
    simp only [M,P',entry_map,map_sub,RatFunc.algebraMap_C]
    rw [entry_eq,center_eq]
    exact h z
  obtain ⟨Q,hQ,hw⟩ := normalize M x P' (center_ne hn _) hv
  refine ⟨Q,hQ,fun z => ?_⟩
  rw [← entry_eq]
  exact hw z
end Six
end Sheet
end Quartz72
end
end

/- QuartzCastSix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Six
def jetsPair : Fin 6 → ℕ × ℕ := ![(0,0),(1,0),(2,0),(0,1),(1,1),(3,0)]
def jetsSmall : Finset (ℕ × ℕ) := {(0,0),(1,0),(2,0),(0,1),(1,1),(3,0)}
variable {e : ℕ} {H : Law}
theorem jetsSmall_index (hx : jetDegree H ≤ 3) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1) :
    ∀ d ∈ H.support, jetIndex d ∈ jetsSmall := by
  intro d hd
  have h₀ := (jet_index hd).trans hx
  have h₁ := (le_degreeOf_of_mem_support 1 hd).trans hv
  have ht : d 1 = 1 → d 0 ≤ 1 := by
    intro he
    let m := d - Finsupp.single 1 1
    have hh : m + Finsupp.single 1 1 = d := by
      ext j
      by_cases hj : j = 1
      · subst j
        simp [m,he]
      · simp [m,hj]
    have hₘ : m ∈ (pderiv 1 H).support := by
      rw [MvPolynomial.mem_support_iff,coeff_pderiv,hh]
      simpa [m,he] using MvPolynomial.mem_support_iff.mp hd
    have hk := (le_degreeOf_of_mem_support 0 hₘ).trans hl
    simpa [m] using hk
  simp only [jetsSmall,jetIndex,mem_insert,mem_singleton,Prod.mk.injEq]
  omega
theorem jetsSmall_exists (d : ℕ × ℕ) (hd : d ∈ jetsSmall) : ∃ i : Fin 6, jetsPair i = d := by
  simp only [jetsSmall,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
def entries (e : ℕ) (H : Law) (j : Spot e) :=
  (slice H (jetsPair j.1).1 (jetsPair j.1).2).coeff j.2
theorem entries_ne (hn : H ≠ 0) (hm : degreeOf 2 H < p) (he : seedDegree H ≤ e)
    (hx : jetDegree H ≤ 3) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1) : entries e H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := jetsSmall_exists _ (jetsSmall_index hx hl hv d hd)
  have hh := slice_ne hm hd
  let P := slice H (d 0) (d 1)
  have ht : P.natDegree < e+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : entries e H (i,⟨P.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [entries,hi,jetIndex] at hv'
  exact hv'
theorem entries_coef (he : seedDegree H ≤ e) (i : Fin 6) (z : K) :
    coef (entries e H) (seed z) i = atom H (jetsPair i).1 (jetsPair i).2 z := by
  rw [atom,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((slice_degree ..).trans he)),
    ← Fin.sum_univ_eq_sum_range]
  rfl
theorem entries_eval (he : seedDegree H ≤ e) (hx : jetDegree H ≤ 3) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1)
    (u v : XField) (z : K) : value6 (entries e H) u v (seed z) =
    eval ![u,v,seed z,seed (σ z)] H := by
  rw [value6,eval_slices _ (jetsSmall_index hx hl hv)]
  simp only [entries_coef he,jetsSmall,sum_insert (by decide : (0,0) ∉
    ({(1,0),(2,0),(0,1),(1,1),(3,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (1,0) ∉ ({(2,0),(0,1),(1,1),(3,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (2,0) ∉ ({(0,1),(1,1),(3,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (0,1) ∉ ({(1,1),(3,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (1,1) ∉ ({(3,0)} : Finset (ℕ × ℕ))),sum_singleton]
  change atom H 0 0 z + atom H 1 0 z * u + atom H 2 0 z * u^2 +
    atom H 0 1 z * v + atom H 1 1 z * (u*v) + atom H 3 0 z * u^3 = _
  unfold atom
  ring
theorem entries_apply (he : seedDegree H ≤ e) (hx : jetDegree H ≤ 3) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1)
    {g : Decoders} {z : K} (hz : eval (point g z) H = 0) :
    value6 (entries e H) (algebraMap (Polynomial L) XField (liftPoly (g z)))
      (algebraMap (Polynomial L) XField (liftPoly (g z)).derivative)
      (RatFunc.C (algebraMap K L z)) = 0 := by
  change value6 (entries e H) _ _ (seed z) = 0
  have hh : (liftPoly (g z)).derivative = liftPoly (g z).derivative := Polynomial.derivative_map ..
  rw [entries_eval he hx hl hv,hh]
  exact hz
end Six
end Sheet
end Quartz72
end
end

/- QuartzForm -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
abbrev Vec (e : ℕ) := Fin (e+1) → L
abbrev Mat (b e : ℕ) := Fin (b+1) → Vec e
variable {b e : ℕ}
def atZ (v : Vec e) (z : L) := ∑ j, v j * z ^ (j : ℕ)
def form (Q : Mat b e) (u z : L) := ∑ i, atZ (Q i) z * u ^ (i : ℕ)
def poly (Q : Mat b e) : Row :=
  ∑ ij : Fin (b+1) × Fin (e+1), monomial (powers (ij.1,ij.2)) (Q ij.1 ij.2)
theorem poly_ne {Q : Mat b e} (h : Q ≠ 0) : poly Q ≠ 0 := by
  intro he
  apply h
  funext i j
  have hh : (poly Q).coeff (powers (i,j)) = (0 : Row).coeff (powers (i,j)) := by rw [he]
  rw [poly,coeff_sum,sum_eq_single_of_mem (i,j) (mem_univ _),coeff_monomial,ite_eq_left rfl] at hh
  · exact hh
  · intro a ha hne
    rw [coeff_monomial]
    apply ite_eq_right
    intro ht
    have hv := powers_inj ht
    exact hne (Prod.ext (Fin.ext (congrArg Prod.fst hv)) (Fin.ext (congrArg Prod.snd hv)))
theorem poly_deg (Q : Mat b e) : degreeOf 0 (poly Q) ≤ b ∧ degreeOf 1 (poly Q) ≤ e := by
  by_cases hz : poly Q = 0
  · simp [hz]
  have hp : poly Q ∈ rect (b+1) (e+1) := by
    refine mem_rect.mpr fun d hd => ?_
    unfold poly at hd
    obtain ⟨a,ha,hh⟩ := mem_biUnion.mp (support_sum hd)
    rw [support_monomial] at hh
    split at hh
    · exact (notMem_empty _ hh).elim
    · rw [mem_singleton] at hh
      subst d
      exact ⟨a.1.isLt,a.2.isLt⟩
  obtain ⟨hu,hv⟩ := degree_of_rect hp hz
  exact ⟨Nat.le_of_lt_succ hu,Nat.le_of_lt_succ hv⟩
theorem poly_eval (Q : Mat b e) (u z : L) : eval ![u,z] (poly Q) = form Q u z := by
  rw [poly,map_sum,Fintype.sum_prod_type,form]
  refine sum_congr rfl fun i _ => ?_
  rw [atZ,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_two]
  change Q i j * (u ^ (i : ℕ) * z ^ (j : ℕ)) = _
  rw [mul_comm (u^_),mul_assoc]
theorem atZ_add (A B : Vec e) (z : L) : atZ (A+B) z = atZ A z + atZ B z := by
  simp only [atZ,Pi.add_apply,add_mul,sum_add_distrib]
theorem atZ_sub (A B : Vec e) (z : L) : atZ (A-B) z = atZ A z - atZ B z := by
  simp only [atZ,Pi.sub_apply,sub_mul,sum_sub_distrib]
theorem atZ_smul (a : L) (A : Vec e) (z : L) : atZ (a • A) z = a * atZ A z := by
  simp only [atZ,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]
@[simp] theorem atZ_zero (z : L) : atZ (0 : Vec e) z = 0 := by simp [atZ]
theorem form2 (A B C : Vec e) (u z : L) :
    form (b := 2) ![A,B,C] u z = atZ A z + atZ B z * u + atZ C z * u^2 := by
  rw [form,Fin.sum_univ_three]
  change atZ A z * u^0 + atZ B z * u^1 + atZ C z * u^2 = _
  rw [pow_zero,pow_one,mul_one]
theorem form1 (A B : Vec e) (u z : L) :
    form (b := 1) ![A,B] u z = atZ A z + atZ B z * u := by
  rw [form,Fin.sum_univ_two]
  change atZ A z * u^0 + atZ B z * u^1 = _
  rw [pow_zero,pow_one,mul_one]
end Sheet
end Quartz72
end
end

/- QuartzLocalSix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Six
variable {e : ℕ}
def sp (Q : Spot e → Polynomial L) (x : L) (i : Fin 6) : Vec e :=
  fun k => (Q (i,k)).eval x
def spD (Q : Spot e → Polynomial L) (x : L) (i : Fin 6) : Vec e :=
  fun k => (Q (i,k)).derivative.eval x
theorem coef_sp (Q : Spot e → Polynomial L) (x z : L) (i : Fin 6) :
    (coef Q (Polynomial.C z) i).eval x = atZ (sp Q x i) z := by
  rw [coef,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,atZ,sp]
theorem coef_spD (Q : Spot e → Polynomial L) (x z : L) (i : Fin 6) :
    (coef Q (Polynomial.C z) i).derivative.eval x = atZ (spD Q x i) z := by
  rw [coef,Polynomial.derivative_sum,Polynomial.eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [← map_pow,Polynomial.derivative_mul,Polynomial.derivative_C,mul_zero,add_zero,
    Polynomial.eval_mul,Polynomial.eval_C]
  rfl
variable {Q : Spot e → Polynomial L} {f : Polynomial L} {x y z : L}
theorem hit₀ (hh : f.eval x = y)
    (he : value6 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![sp Q x 0,sp Q x 3,0] (f.derivative.eval x) z = 0 := by
  have ha : (value6 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).eval x = 0 := by
    rw [he,Polynomial.eval_zero]
  rw [form2,atZ_zero,zero_mul,add_zero]
  simpa only [value6,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,hh,sub_self,mul_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
    coef_sp] using ha
theorem hit₁ (hh : f.eval x = y) (hd : sp Q x 3 = 0)
    (he : value6 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![spD Q x 0,sp Q x 1 + spD Q x 3,sp Q x 4] (f.derivative.eval x) z = 0 := by
  have ha : (value6 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x = 0 := by
    rw [he,map_zero,Polynomial.eval_zero]
  rw [form2,atZ_add]
  simp only [value6,show ∀ a : Polynomial L, a^3 = a^2 * a from fun a => pow_succ a 2,pow_two,map_add,Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
    hh,sub_self,sub_zero,mul_zero,zero_mul,add_zero,zero_add,coef_spD,coef_sp,hd,atZ_zero] at ha
  linear_combination ha
theorem miss₀ (hh : f.eval x ≠ y) (ha : sp Q x 0 = 0) (hd : sp Q x 3 = 0)
    (hr : sp Q x 4 = 0)
    (he : value6 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![sp Q x 1 - y • sp Q x 2 + y^2 • sp Q x 5,
      sp Q x 2 - (2*y) • sp Q x 5,sp Q x 5] (f.eval x) z = 0 := by
  have hv : (value6 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).eval x = 0 := by
    rw [he,Polynomial.eval_zero]
  simp only [value6,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,coef_sp,ha,hd,hr,atZ_zero,zero_mul,zero_add,add_zero] at hv
  rw [form2,atZ_add,atZ_sub,atZ_sub,atZ_smul,atZ_smul,atZ_smul]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hh)
  rw [mul_zero]
  linear_combination hv
end Six
end Sheet
end Quartz72
end
end

/- QuartzGrid -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e s r : ℕ}
variable {ι : Type} [Fintype ι]
def Station.bill (A : Station s r e) (B C D h m v : ℕ) :=
  ∑ j : Fin (A.orders m v), (A.clause B C D h m v j).cost
theorem choose_series (A : ι → Station s r e) (B C D h m v : ℕ)
    (hd : ∑ i, (A i).bill B C D h m v < finrank L (Series B C D h)) :
    ∃ Q : Series B C D h, Q ≠ 0 ∧ ∀ i, (A i).satisfies m v Q := by
  let R : (Σ i : ι, Fin ((A i).orders m v)) → Clause (Series B C D h) :=
    fun p => (A p.1).clause B C D h m v p.2
  have ht : ∑ p, (R p).cost < finrank L (Series B C D h) := by
    rw [Fintype.sum_sigma]
    exact hd
  obtain ⟨Q,hQ,hr⟩ := Clause.select R ht
  exact ⟨Q,hQ,fun i j hj => hr ⟨i,⟨j,hj⟩⟩⟩
theorem read_zero {Q : Series B C D h} (A : ι → Station s r e)
    (ha : Function.Injective fun i => (A i).x) (f : Polynomial L) (z : L)
    (hf : f.natDegree ≤ D) (hw : ∀ i, (A i).covers f z) (hs : ∀ i, (A i).satisfies m v Q)
    (hc : h ≤ ∑ i, (A i).contact m v f) : read Q f z = 0 := by
  let b : ι → Polynomial L := fun i =>
    (Polynomial.X - Polynomial.C (A i).x)^((A i).contact m v f)
  have hd : (∏ i, b i) ∣ read Q f z :=
    Fintype.prod_dvd_of_coprime (fun i j hij =>
      (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) (fun i => Station.vanish (hw i) (hs i))
  have he : (∏ i, b i).natDegree = ∑ i, (A i).contact m v f := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)]
    simp only [b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
  by_contra hn
  have h₁ := Polynomial.natDegree_le_of_dvd hd hn
  rw [he] at h₁
  exact (hc.trans h₁).not_gt ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (read_degree Q z hf))
def score (A : ι → Station s r e) (f : Polynomial L) :=
  (univ.filter fun i => f.eval (A i).x = (A i).y).card
def residue (A : ι → Station s r e) := (univ.filter fun i => (A i).slope ≠ true).card
theorem contact_total (A : ι → Station s r e) (f : Polynomial L) (m v : ℕ) :
    ∑ i, (A i).contact m v f = score A f * m + residue A * v := by
  simp only [Station.contact,Station.extra,sum_add_distrib,score,residue]
  congr 1
  · rw [← sum_filter,sum_const,smul_eq_mul]
  · have hs (i : ι) : (if (A i).slope then 0 else v) =
        (if (A i).slope ≠ true then v else 0) := by cases he : (A i).slope <;> simp
    simp_rw [hs]
    rw [← sum_filter,sum_const,smul_eq_mul]
theorem interpolation (A : ι → Station s r e) (ha : Function.Injective fun i => (A i).x)
    (B C D m v a : ℕ)
    (hd : ∑ i, (A i).bill B C D (a*m + residue A*v) m v <
      finrank L (Series B C D (a*m + residue A*v))) :
    ∃ H : Law, H ≠ 0 ∧ H.degreeOf 0 ≤ B ∧ H.degreeOf 1 = 0 ∧ H.degreeOf 2 = 0 ∧
      H.degreeOf 3 ≤ C ∧ ∀ (g : Decoders) (z : K),
        let f := liftPoly (g z)
        f.natDegree ≤ D → a ≤ score A f → (∀ i, (A i).covers f (algebraMap K L z)) →
        eval (Curve.scalarPoint g z) H = 0 := by
  obtain ⟨Q,hQ,hs⟩ := choose_series A _ _ _ _ _ _ hd
  obtain ⟨h₀,h₁,h₂,h₃⟩ := law_degree Q
  refine ⟨law Q,law_ne hQ,h₀,h₁,h₂,h₃,?_⟩
  intro g z f hf hh hw
  rw [law_eval,read_zero A ha f _ hf hw hs, map_zero]
  rw [contact_total]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hh) _
end Sheet
end Quartz72
end
end

/- QuartzBill -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
theorem cost_estimate (w h u b e : ℕ) :
    w * h - (w-u)*(h-b*e) ≤ (w-(w-u))*h + (w-u)*b*e := by
  have hh := Nat.mul_le_mul_left (w-u) (show h ≤ h-b*e+b*e by omega)
  have he : (w-(w-u))*h + (w-u)*h = w*h := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (Nat.sub_le w u)]
  rw [Nat.mul_add,← Nat.mul_assoc] at hh
  omega
variable {ι : Type} [Fintype ι] {s r e : ℕ}
namespace Station
variable (A : Station s r e)
def fee₀ (B m v : ℕ) :=
  ∑ j ∈ range (A.orders m v), (A.width B j - (A.width B j - A.charge m v j))
def fee₁ (B m v : ℕ) :=
  ∑ j ∈ range (A.orders m v), (A.width B j - A.charge m v j) * A.power m v j
theorem bill_le (B C D h m v : ℕ) :
    A.bill B C D h m v ≤ A.fee₀ B m v * (C+1) + A.fee₁ B m v * e := by
  unfold bill fee₀ fee₁
  rw [sum_mul,sum_mul,← sum_add_distrib,← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum fun j _ => cost_estimate (A.width B j) (C+1)
    (A.charge m v j) (A.power m v j) e
theorem witness_bill (A : Station 2 1 e) (C D h : ℕ) :
    A.bill 23 C D h 13 5 ≤
      65*(C+1) + 50*e + (if A.slope ≠ true then 121*(C+1)+5*e else 0) := by
  refine (A.bill_le ..).trans ?_
  cases hs : A.slope
  · have h₀ : A.fee₀ 23 13 5 = 186 := by
      simp only [fee₀,orders,extra,width,charge,hs,Bool.false_eq_true,ite_false]
      decide
    have h₁ : A.fee₁ 23 13 5 = 55 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,Bool.false_eq_true,ite_false]
      decide
    rw [h₀,h₁,ite_eq_left (by decide)]
    omega
  · have h₀ : A.fee₀ 23 13 5 = 65 := by
      simp only [fee₀,orders,extra,width,charge,hs,ite_true]
      decide
    have h₁ : A.fee₁ 23 13 5 = 50 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,ite_true]
      decide
    rw [h₀,h₁,ite_eq_right (by decide),add_zero]
end Station
end Sheet
end Quartz72
end
end

/- QuartzBudget -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {e : ℕ}
theorem finrank_lower (C D h : ℕ) :
    (C+1) * (24*h) ≤ finrank L (Series 23 C D h) + (C+1) * (D*276) := by
  rw [dimension,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hs : (∑ j : Fin (23+1), (j:ℕ)) = 276 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j)]
    decide
  have h₀ := sum_le_sum (s := (univ : Finset (Fin (23+1))))
    (fun j _ => (show h ≤ h-D*(j:ℕ)+D*(j:ℕ) by omega))
  rw [sum_add_distrib,← mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₀
  exact h₀
theorem slack (e f : ℕ) (hf : f ≤ 262144) :
    262144*(65*(22*e+720*e/1000+1)+50*e) + f*(121*(22*e+720*e/1000+1)+5*e) + (22*e+720*e/1000+1)*(136587*276) <
      (22*e+720*e/1000+1)*(24*(178315*13+f*5)) := by
  have hn := Nat.mul_le_mul_right e hf
  have hm := Nat.mul_le_mul_right (720*e/1000) hf
  have hb : 720*e ≤ (720*e/1000)*1000+999 := by omega
  linarith only [hn,hf,hm,hb,Nat.zero_le e]
theorem budget (A : I → Station 2 1 e) :
    ∑ i, (A i).bill 23 (22*e+720*e/1000) 136587 (178315*13+residue A*5) 13 5 <
      finrank L (Series 23 (22*e+720*e/1000) 136587 (178315*13+residue A*5)) := by
  have hw : residue A ≤ 262144 := by
    unfold residue
    exact (card_filter_le _ _).trans (by rw [card_univ,IRSProfile.card_index])
  refine lt_of_le_of_lt (sum_le_sum fun i _ => Station.witness_bill (A i) _ _ _) ?_
  rw [sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
    ← sum_filter,sum_const,smul_eq_mul]
  exact Nat.lt_of_add_lt_add_right ((slack e (residue A) hw).trans_le (finrank_lower ..))
def anchor (i : I) := algebraMap K L (P1.node i)
def symbol (r : I → K) (i : I) := algebraMap K L (r i)
theorem anch_injective : Function.Injective anchor :=
  (algebraMap K L).injective.comp P1.node.injective
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem score_eq {s q : ℕ} {A : I → Station s q e}
    (hx : ∀ i, (A i).x = anchor i) (hy : ∀ i, (A i).y = symbol r i) (f : Polynomial K) :
    score A (liftPoly f) = (marks r f).card := by
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,marks,mem_univ,true_and,hx,hy,anchor,symbol,liftPoly,
    Polynomial.eval_map_apply,(algebraMap K L).injective.eq_iff]
end Sheet
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {e : ℕ}
theorem Input.station_count (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (A : I → Station 2 1 e) (hx : ∀ i, (A i).x = anchor i) (hy : ∀ i, (A i).y = symbol r i)
    (hw : ∀ z ∈ Γ, ∀ i, (A i).covers (liftPoly (g z)) (algebraMap K L z)) :
    Γ.card ≤ 4472*e+23 := by
  have hinj : Function.Injective (fun i => (A i).x) := by
    exact (fun i j hij => anch_injective ((hx i).symm.trans (hij.trans (hx j))))
  obtain ⟨H,hn,h₀,h₁,h₂,h₃,hh⟩ := interpolation A hinj 23 (22*e+720*e/1000) 136587 13 5 178315 (budget A)
  have he : ∀ z ∈ Γ, eval (Curve.scalarPoint g z) H = 0 := by
    intro z hz
    apply hh g z _ _ (hw z hz)
    · exact Polynomial.natDegree_map_le.trans (h.degree71 (hΓ hz))
    · rw [score_eq hx hy]
      exact h.hits z (hΓ hz)
  have := h.scalar_small hΓ hn h₁ h₂ h₀ h₃ (by decide) (by decide) he
  omega
end Quartz72
end
end

/- QuartzChooseSix -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Six
variable {e : ℕ} {κ : Type}
def Allowed (f : κ → Polynomial L) (a : κ → L) (x y : L) (e : ℕ) : Prop :=
  ∃ A : Station 2 2 e, A.x = x ∧ A.y = y ∧ ∀ z, A.covers (f z) (a z)
variable {f : κ → Polynomial L} {a : κ → L} {x y : L}
theorem of_slope {P : Mat 2 e} (hn : P ≠ 0)
    (hh : ∀ z, (f z).eval x = y → form P ((f z).derivative.eval x) (a z) = 0) :
    Allowed f a x y e := by
  refine ⟨⟨x,y,true,poly P,poly_ne hn,(poly_deg P).1,(poly_deg P).2⟩,rfl,rfl,?_⟩
  intro z hz
  change eval ![(f z).derivative.eval x,a z] (poly P) = 0
  rw [poly_eval]
  exact hh z hz
theorem of_value {P : Mat 2 e} (hn : P ≠ 0)
    (hh : ∀ z, (f z).eval x ≠ y → form P ((f z).eval x) (a z) = 0) :
    Allowed f a x y e := by
  refine ⟨⟨x,y,false,poly P,poly_ne hn,(poly_deg P).1,(poly_deg P).2⟩,rfl,rfl,?_⟩
  intro z hz
  change eval ![(f z).eval x,a z] (poly P) = 0
  rw [poly_eval]
  exact hh z hz
theorem allowed_of_primitive {Q : Spot e → Polynomial L}
    (hn : ∃ i, (Q i).eval x ≠ 0)
    (hq : ∀ z, value6 Q (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z)) = 0) :
    Allowed f a x y e := by
  by_contra hall
  have h₀ : (![sp Q x 0,sp Q x 3,0] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_slope hn' fun z hz => hit₀ hz (hq z))
  have ha : sp Q x 0 = 0 := congrFun h₀ 0
  have hd : sp Q x 3 = 0 := congrFun h₀ 1
  have h₁ : (![spD Q x 0,sp Q x 1 + spD Q x 3,sp Q x 4] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_slope hn' fun z hz => hit₁ hz hd (hq z))
  have hr : sp Q x 4 = 0 := congrFun h₁ 2
  have h₂ : (![sp Q x 1 - y • sp Q x 2 + y^2 • sp Q x 5,
      sp Q x 2 - (2*y) • sp Q x 5,sp Q x 5] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_value hn' fun z hz => miss₀ hz ha hd hr (hq z))
  have hh₅ : sp Q x 5 = 0 := congrFun h₂ 2
  have hc : sp Q x 2 - (2*y) • sp Q x 5 = 0 := congrFun h₂ 1
  have hb : sp Q x 1 - y • sp Q x 2 + y^2 • sp Q x 5 = 0 := congrFun h₂ 0
  rw [hh₅,smul_zero,sub_zero] at hc
  rw [hc,hh₅,smul_zero,sub_zero,smul_zero,add_zero] at hb
  obtain ⟨⟨i,j⟩,hh⟩ := hn
  apply hh
  fin_cases i
  · exact congrFun ha j
  · exact congrFun hb j
  · exact congrFun hc j
  · exact congrFun hd j
  · exact congrFun hr j
  · exact congrFun hh₅ j
theorem allowed_of_value6 {P : Spot e → XField} (hn : P ≠ 0)
    (hp : ∀ z, value6 P (algebraMap (Polynomial L) XField (f z))
      (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z)) = 0)
    (x y : L) : Allowed f a x y e := by
  obtain ⟨Q,hu,hw⟩ := produce_primitive x y f a P hn hp
  exact allowed_of_primitive hu hw
end Six
end Sheet
end Quartz72
end
end

/- QuartzExtra -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e s r : ℕ}
variable {ι : Type} [Fintype ι]
variable {T W : Type} [AddCommGroup T] [AddCommGroup W] [Module L T] [Module L W]
  [Module.Finite L T] [Module.Finite L W]
namespace Clause
theorem select_extra (C : ι → Clause T) (P : T →ₗ[L] W)
    (hc : (∑ i, (C i).cost) + finrank L W < finrank L T) :
    ∃ a : T, a ≠ 0 ∧ P a = 0 ∧ ∀ i, (C i).factor ∣ (C i).lhs a := by
  let E := P.comp (LinearMap.fst L T ((i : ι) → (C i).source))
  let M := (combine C).prod E
  have hd : finrank L (((i : ι) → (C i).target) × W) <
      finrank L (T × ((i : ι) → (C i).source)) := by
    rw [finrank_prod,finrank_prod,finrank_pi_fintype,finrank_pi_fintype]
    simp only [target,source,rect_finrank]
    refine lt_of_le_of_lt ?_ (Nat.add_lt_add_right hc _)
    rw [add_right_comm (∑ i, (C i).cost),← sum_add_distrib]
    exact Nat.add_le_add_right (sum_le_sum fun i _ => by unfold cost; omega) _
  obtain ⟨⟨a,b⟩,hab,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M) hd)
  have ha := congrArg Prod.fst (LinearMap.mem_ker.mp hab)
  have he (i : ι) : (C i).lhs a = (C i).factor * (b i).val := by
    have := congrArg Subtype.val (congrFun ha i)
    exact sub_eq_zero.mp this
  refine ⟨a,?_,congrArg Prod.snd (LinearMap.mem_ker.mp hab),fun i => ⟨(b i).val,he i⟩⟩
  intro ha
  apply hn
  refine Prod.ext ha ?_
  funext i
  apply Subtype.ext
  exact (mul_eq_zero.mp ((he i).symm.trans (ha ▸ map_zero _))).resolve_left (C i).ne
end Clause
theorem choose_extra (A : ι → Station s r e) (m v : ℕ) (P : Series B C D h →ₗ[L] W)
    (hd : (∑ i, (A i).bill B C D h m v) + finrank L W < finrank L (Series B C D h)) :
    ∃ Q : Series B C D h, Q ≠ 0 ∧ P Q = 0 ∧ ∀ i, (A i).satisfies m v Q := by
  let R : (Σ i : ι, Fin ((A i).orders m v)) → Clause (Series B C D h) :=
    fun p => (A p.1).clause B C D h m v p.2
  have ht : (∑ p, (R p).cost) + finrank L W < finrank L (Series B C D h) := by
    rw [Fintype.sum_sigma]
    exact hd
  obtain ⟨Q,hQ,hP,hr⟩ := Clause.select_extra R P ht
  exact ⟨Q,hQ,hP,fun i j hj => hr ⟨i,⟨j,hj⟩⟩⟩
def remainder (q : Polynomial L) (hq : q ≠ 0) :
    Polynomial L →ₗ[L] Polynomial.degreeLT L q.natDegree where
  toFun p := ⟨p % q,Polynomial.mem_degreeLT.mpr
    ((Polynomial.degree_mod_lt p hq).trans_le Polynomial.degree_le_natDegree)⟩
  map_add' _ _ := Subtype.ext (Polynomial.add_mod ..)
  map_smul' a p := by
    apply Subtype.ext
    change a • p % q = a • (p % q)
    rw [Polynomial.mod_def,Polynomial.mod_def,Polynomial.smul_modByMonic]
theorem remainder_dvd {p q : Polynomial L} {hq : q ≠ 0} (h : remainder q hq p = 0) : q ∣ p :=
  EuclideanDomain.mod_eq_zero.mp (congrArg Subtype.val h)
end Sheet
end Quartz72
end
end

/- QuartzPole -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
abbrev Beam := Polynomial (Polynomial L)
abbrev coeffMap (P : Beam) (z : L) := P.eval (Polynomial.C z)
structure Pole (w : ℕ) where
  divisor : Polynomial L
  nz : divisor ≠ 0
  F : Beam
  G : Beam
  smallF : F.natDegree ≤ w
  smallG : G.natDegree ≤ w
namespace Pole
variable {B C D h w : ℕ} (A : Pole w)
def term (i : Ix B C) (j : ℕ) : Beam :=
  if j ≤ (i.1 : ℕ) then
    Polynomial.X^(i.2 : ℕ) * A.F^(B-(i.1 : ℕ)) * (-A.G)^((i.1 : ℕ)-j) *
      ((i.1 : ℕ).choose j : Beam)
  else 0
theorem term_degree (i : Ix B C) (j : ℕ) :
    (A.term i j).natDegree ≤ C + (B-j)*w := by
  unfold term
  split
  · rename_i hj
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_natCast,add_zero]
    have h₀ : B - j = B - (i.1 : ℕ) + ((i.1 : ℕ)-j) := by omega
    rw [h₀,Nat.add_mul,← Nat.add_assoc]
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)) ?_)
    · rw [Polynomial.natDegree_X_pow]
      exact Nat.le_of_lt_succ i.2.isLt
    · rw [Polynomial.natDegree_pow]
      exact Nat.mul_le_mul_left _ A.smallF
    · rw [Polynomial.natDegree_pow,Polynomial.natDegree_neg]
      exact Nat.mul_le_mul_left _ A.smallG
  · simp
def trans (Q : Series B C D h) (j : ℕ) : Beam :=
  ∑ i, Polynomial.C (Q i).val * A.term i j
theorem trans_degree (Q : Series B C D h) (j : ℕ) :
    (A.trans Q j).natDegree ≤ C + (B-j)*w :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_le ..).trans (A.term_degree i j)
def functional (B C D h j k : ℕ) : Series B C D h →ₗ[L] Polynomial L where
  toFun Q := (A.trans Q j).coeff k
  map_add' Q R := by
    simp only [trans,Pi.add_apply,Submodule.coe_add,map_add,add_mul,sum_add_distrib,
      Polynomial.coeff_add]
  map_smul' a Q := by
    simp only [trans,Pi.smul_apply,Submodule.coe_smul,Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul,RingHom.id_apply,Finset.smul_sum,smul_mul_assoc]
abbrev output (B C : ℕ) := (j : Fin (B+1)) →
  Fin (C + (B-(j:ℕ))*w + 1) → ↥(Polynomial.degreeLT L (A.divisor^(B-(j:ℕ))).natDegree)
def project (B C D h : ℕ) : Series B C D h →ₗ[L] A.output B C :=
  LinearMap.pi fun j => LinearMap.pi fun k =>
    (remainder _ (pow_ne_zero _ A.nz)).comp (A.functional B C D h j k)
theorem trans_dvd {Q : Series B C D h} (hq : A.project B C D h Q = 0)
    (z : L) (j : ℕ) (hj : j < B+1) : A.divisor^(B-j) ∣ coeffMap (A.trans Q j) z := by
  rw [coeffMap,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (A.trans_degree Q j))]
  refine Finset.dvd_sum fun k hk => dvd_mul_of_dvd_left ?_ _
  exact remainder_dvd (hq := pow_ne_zero _ A.nz)
    (congrFun (congrFun hq ⟨j,hj⟩) ⟨k,mem_range.mp hk⟩)
def size (B C w n : ℕ) := ∑ j ∈ range (B+1), (C + (B-j)*w + 1)*((B-j)*n)
theorem project_dim (B C : ℕ) : finrank L (A.output B C) = size B C w A.divisor.natDegree := by
  unfold output size
  rw [finrank_pi_fintype,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv L _),finrank_pi,Fintype.card_fin,
    Polynomial.natDegree_pow]
end Pole
end Sheet
end Quartz72
end
end

/- QuartzRestore -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Pole
variable {B C D h w : ℕ} (A : Pole w)
def value (f : Polynomial L) (z : L) := coeffMap A.F z * f + coeffMap A.G z
theorem term_sum (i : Ix B C) (z : L) (f : Polynomial L) :
    (∑ j ∈ range (B+1), coeffMap (A.term i j) z * (A.value f z)^j) =
      (coeffMap A.F z)^B * f^(i.1 : ℕ) * (Polynomial.C z)^(i.2 : ℕ) := by
  have hs := (show range ((i.1 : ℕ)+1) ⊆ range (B+1) from
    range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ i.1.isLt)))
  rw [← sum_subset hs (by
    intro j hj hji
    have ht : ¬j ≤ (i.1 : ℕ) := fun h => hji (mem_range.mpr (Nat.lt_succ_of_le h))
    rw [term,ite_eq_right ht,coeffMap,Polynomial.eval_zero,zero_mul])]
  let pointValue := A.value f z
  have hk : pointValue + -coeffMap A.G z = coeffMap A.F z * f := add_neg_cancel_right ..
  calc
    _ = Polynomial.C z^(i.2 : ℕ) * (coeffMap A.F z)^(B-(i.1 : ℕ)) *
        (pointValue + -coeffMap A.G z)^(i.1 : ℕ) := by
      rw [add_pow,mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [term,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hj))]
      simp only [coeffMap,Polynomial.eval_mul,Polynomial.eval_neg,Polynomial.eval_pow,
        Polynomial.eval_X,Polynomial.eval_natCast]
      unfold pointValue
      ring
    _ = _ := by
      rw [hk,mul_pow]
      calc
        _ = (coeffMap A.F z)^(B-(i.1 : ℕ)) * (coeffMap A.F z)^(i.1 : ℕ) *
              f^(i.1 : ℕ) * (Polynomial.C z)^(i.2 : ℕ) := by ring
        _ = _ := by rw [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ i.1.isLt)]
theorem trans_sum (Q : Series B C D h) (z : L) (f : Polynomial L) :
    (∑ j ∈ range (B+1), coeffMap (A.trans Q j) z * (A.value f z)^j) =
      (coeffMap A.F z)^B * read Q f z := by
  simp only [trans,coeffMap,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,sum_mul]
  rw [sum_comm,read,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc,← mul_sum]
  have ht := A.term_sum i z f
  unfold coeffMap at ht
  rw [ht]
  ring
def works (f : Polynomial L) (z : L) : Prop :=
  IsCoprime A.divisor (coeffMap A.F z) ∧ A.divisor ∣ A.value f z
theorem read_dvd {Q : Series B C D h} (hq : A.project B C D h Q = 0)
    {z : L} {f : Polynomial L} (hw : A.works f z) : A.divisor^B ∣ read Q f z := by
  apply hw.1.pow.dvd_of_dvd_mul_left (y := (coeffMap A.F z)^B)
  rw [← A.trans_sum]
  refine Finset.dvd_sum fun j hj => ?_
  have he := mul_dvd_mul (A.trans_dvd hq z j (mem_range.mp hj)) (pow_dvd_pow_of_dvd hw.2 j)
  rwa [← pow_add,Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))] at he
end Pole
end Sheet
end Quartz72
end
end
end UnitRevisedNorth054

section UnitRevisedNorth055
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzDuo -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e s r w₁ w₂ : ℕ}
variable {ι : Type} [Fintype ι]
def avoids (P : Pole w₁) (A : ι → Station s r e) : Prop :=
  ∀ i, P.divisor.eval (A i).x ≠ 0
theorem coprime_grid {P : Pole w₁} {A : ι → Station s r e} (hp : avoids P A)
    (j : ι → ℕ) :
    IsCoprime (P.divisor ^ B)
      (∏ i, (Polynomial.X - Polynomial.C (A i).x) ^ (j i)) := by
  refine IsCoprime.prod_right fun i _ => IsCoprime.pow ?_
  apply IsCoprime.symm
  exact (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    (fun hh => hp i (Polynomial.dvd_iff_isRoot.mp hh))
theorem read_poles {Q : Series B C D h} {P : Pole w₁} {R : Pole w₂}
    (A : ι → Station s r e) (ha : Function.Injective fun i => (A i).x)
    (hp : avoids P A) (hr : avoids R A) (hpr : IsCoprime P.divisor R.divisor)
    (f : Polynomial L) (z : L) (hf : f.natDegree ≤ D)
    (hw : ∀ i, (A i).covers f z) (hs : ∀ i, (A i).satisfies m v Q)
    (hw₁ : P.works f z) (hw₂ : R.works f z)
    (hx : P.project B C D h Q = 0) (hy : R.project B C D h Q = 0)
    (hc : h ≤ B * P.divisor.natDegree + B * R.divisor.natDegree + ∑ i, (A i).contact m v f) :
    read Q f z = 0 := by
  let j (i : ι) := (A i).contact m v f
  let b (i : ι) := (Polynomial.X - Polynomial.C (A i).x)^j i
  have hd : (∏ i, b i) ∣ read Q f z :=
    Fintype.prod_dvd_of_coprime (fun i k hik =>
      (Polynomial.pairwise_coprime_X_sub_C ha hik).pow) (fun i => Station.vanish (hw i) (hs i))
  have he : (∏ i, b i).natDegree = ∑ i, (A i).contact m v f := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)]
    simp only [b,j,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]
  have h₀ : P.divisor ^ B * R.divisor ^ B ∣ read Q f z :=
    hpr.pow.mul_dvd (P.read_dvd hx hw₁) (R.read_dvd hy hw₂)
  have h₁ := ((coprime_grid (B := B) hp j).mul_left
    (coprime_grid (B := B) hr j)).mul_dvd h₀ hd
  by_contra hn
  have hb : ∏ i, b i ≠ 0 := ne_zero_of_dvd_ne_zero hn hd
  have h₂ := Polynomial.natDegree_le_of_dvd h₁ hn
  change (P.divisor ^ B * R.divisor ^ B * ∏ i, b i).natDegree ≤ _ at h₂
  rw [Polynomial.natDegree_mul (ne_zero_of_dvd_ne_zero hn h₀) hb,
    Polynomial.natDegree_mul (pow_ne_zero _ P.nz) (pow_ne_zero _ R.nz),
    Polynomial.natDegree_pow,Polynomial.natDegree_pow,he] at h₂
  exact (hc.trans h₂).not_gt ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr (read_degree Q z hf))
theorem interpolation_poles (P : Pole w₁) (R : Pole w₂)
    (A : ι → Station s r e) (ha : Function.Injective fun i => (A i).x)
    (hp : avoids P A) (hr : avoids R A) (hpr : IsCoprime P.divisor R.divisor)
    (B C D m v a h : ℕ)
    (hh : h ≤ B * P.divisor.natDegree + B * R.divisor.natDegree + (a*m + residue A*v))
    (hd : (∑ i, (A i).bill B C D h m v) +
      (Pole.size B C w₁ P.divisor.natDegree + Pole.size B C w₂ R.divisor.natDegree) <
      finrank L (Series B C D h)) :
    ∃ H : Law, H ≠ 0 ∧ H.degreeOf 0 ≤ B ∧ H.degreeOf 1 = 0 ∧ H.degreeOf 2 = 0 ∧
      H.degreeOf 3 ≤ C ∧ ∀ (g : Decoders) (z : K),
        let f := liftPoly (g z)
        let l := algebraMap K L z
        f.natDegree ≤ D → a ≤ score A f → (∀ i, (A i).covers f l) →
        P.works f l → R.works f l → eval (Curve.scalarPoint g z) H = 0 := by
  let M := (P.project B C D h).prod (R.project B C D h)
  rw [← P.project_dim,← R.project_dim,← finrank_prod] at hd
  obtain ⟨Q,hQ,hM,hs⟩ := choose_extra A m v M hd
  obtain ⟨h₀,h₁,h₂,h₃⟩ := law_degree Q
  refine ⟨law Q,law_ne hQ,h₀,h₁,h₂,h₃,?_⟩
  intro g z f l hf hh' hw hw₁ hw₂
  rw [law_eval,read_poles A ha hp hr hpr f l hf hw hs hw₁ hw₂ (congrArg Prod.fst hM)
    (congrArg Prod.snd hM),map_zero]
  rw [contact_total]
  exact hh.trans (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ hh') _) _)
end Sheet
end Quartz72
end
end

/- QuartzPost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def lift : Polynomial K →+* Polynomial L := Polynomial.mapRingHom (algebraMap K L)
theorem lift_C (z : K) : lift (Polynomial.C z) = Polynomial.C (algebraMap K L z) :=
  Polynomial.map_C ..
theorem lift_inj : Function.Injective lift := Polynomial.map_injective _ (algebraMap K L).injective
theorem lift_degree (U : Polynomial K) : (lift U).natDegree = U.natDegree :=
  Polynomial.natDegree_map _
theorem lift_clean {U : Polynomial K} (hu : NoSites U) (i : I) :
    (lift U).eval (anchor i) ≠ 0 := by
  change (U.map (algebraMap K L)).eval (algebraMap K L (P1.node i)) ≠ 0
  rw [Polynomial.eval_map_apply]
  exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr (hu i)
def post (m : ℕ) (φ : Polynomial K →+* Polynomial L) (B V : Polynomial K)
    (F : Decoders) (w : K) (hn : φ B ≠ 0) : Pole m where
  divisor := φ B
  nz := hn
  F := Polynomial.C (φ (F 0)) + Polynomial.C (φ (F 1 - F 0)) * Polynomial.X ^ m
  G := (Polynomial.X ^ m - Polynomial.C (φ (Polynomial.C w))) * Polynomial.C (φ V)
  smallF := by
    refine (Polynomial.natDegree_add_le ..).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le ..).trans ?_))
    exact (Polynomial.natDegree_X_pow _).le
  smallG := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C,add_zero]
    exact (Polynomial.natDegree_sub_le ..).trans
      (max_le (Polynomial.natDegree_X_pow _).le (by simp))
theorem post_works (h : Input r g t B V F a w) (m : ℕ) (φ : Polynomial K →+* Polynomial L)
    (hn : φ B ≠ 0) {z : K} (hz : z ∈ t)
    (hs : φ (Polynomial.C z) = Polynomial.C ((algebraMap K L z)^m))
    (hf : φ (g z) = liftPoly (g z)) :
    (post m φ B V F w hn).works (liftPoly (g z)) (algebraMap K L z) := by
  let P := post m φ B V F w hn
  have h₀ : coeffMap P.F (algebraMap K L z) = φ (F z) := by
    rw [h.affine z,map_add,map_mul,hs,map_pow]
    simp only [P,post,coeffMap,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C]
    rw [mul_comm]
  have h₁ : coeffMap P.G (algebraMap K L z) = φ (Polynomial.C (z-w) * V) := by
    rw [map_mul,map_sub,map_sub,hs,map_pow]
    simp only [P,post,coeffMap,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C]
  change IsCoprime (φ B) (coeffMap P.F (algebraMap K L z)) ∧
    φ B ∣ coeffMap P.F (algebraMap K L z) * liftPoly (g z) + coeffMap P.G (algebraMap K L z)
  rw [h₀,h₁,← hf,add_comm,← map_mul,← map_add]
  exact ⟨(h.clean z hz).map φ,map_dvd φ (h.residue z hz)⟩
theorem posts (h : Input r g t B V F a w) :
    ∃ (P : Pole 1) (R : Pole p), P.divisor.natDegree = B.natDegree ∧
      R.divisor.natDegree = B.natDegree ∧ IsCoprime P.divisor R.divisor ∧
      (∀ i, P.divisor.eval (anchor i) ≠ 0) ∧ (∀ i, R.divisor.eval (anchor i) ≠ 0) ∧
      ∀ z ∈ t, P.works (liftPoly (g z)) (algebraMap K L z) ∧
        R.works (liftPoly (g z)) (algebraMap K L z) := by
  have hn : lift B ≠ 0 := (map_ne_zero_iff _ lift_inj).mpr h.nonzero
  have hn' : turn B ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).mpr h.nonzero
  have hn₂ : (lift.comp turn) B ≠ 0 := (map_ne_zero_iff _ lift_inj).mpr hn'
  have ht : NoSites (turn B) := by
    intro i
    rw [eval_turn]
    exact (map_ne_zero_iff _ σ.injective).mpr (h.sites i)
  refine ⟨post 1 lift B V F w hn,post p (lift.comp turn) B V F w hn₂,lift_degree B,
    (lift_degree _).trans (turn_degree _),h.sep.map lift,lift_clean h.sites,lift_clean ht,?_⟩
  intro z hz
  refine ⟨post_works h _ _ _ hz (by rw [lift_C,pow_one]) rfl,
    post_works h _ _ _ hz ?_ ?_⟩
  · have ht' : turn (Polynomial.C z) = Polynomial.C (σ z) := Polynomial.map_C ..
    rw [RingHom.comp_apply,ht',lift_C]
    change Polynomial.C (algebraMap K L (z^p)) = _
    rw [map_pow]
  · rw [RingHom.comp_apply,h.fixed z hz]
    rfl
end Sheet
end Quartz72
end
end

/- QuartzMargin -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {e : ℕ}
theorem finrank_lower41 (C D h : ℕ) :
    (C+1) * (42*h) ≤ finrank L (Series 41 C D h) + (C+1) * (D*861) := by
  rw [dimension,← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hs : (∑ j : Fin (41+1), (j:ℕ)) = 861 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => j)]
    decide
  have h₀ := sum_le_sum (s := (univ : Finset (Fin (41+1))))
    (fun j _ => (show h ≤ h-D*(j:ℕ)+D*(j:ℕ) by omega))
  rw [sum_add_distrib,← mul_sum,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₀
  exact h₀
theorem size41 (C w n : ℕ) :
    Pole.size 41 C w n = (C+1)*861*n + w*23821*n := by
  have h₁ : (∑ i ∈ range 42, (41-i)) = 861 := by decide
  have h₂ : (∑ i ∈ range 42, (41-i)^2) = 23821 := by decide
  calc
    _ = ∑ i ∈ range 42, ((C+1)*(41-i)*n + w*(41-i)^2*n) := by
      refine sum_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum,h₁,h₂]
theorem Station.cubic_bill (A : Station 2 2 e) (D h : ℕ) :
    A.bill 41 (27*e) D h 23 6 ≤
      192*(27*e+1) + 252*e + (if A.slope ≠ true then 7569*e+285 else 0) := by
  refine (A.bill_le ..).trans ?_
  cases hs : A.slope
  · have h₀ : A.fee₀ 41 23 6 = 477 := by
      simp only [fee₀,orders,extra,width,charge,hs,Bool.false_eq_true,ite_false]
      decide
    have h₁ : A.fee₁ 41 23 6 = 126 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,Bool.false_eq_true,ite_false]
      decide
    rw [h₀,h₁,ite_eq_left (by decide)]
    omega
  · have h₀ : A.fee₀ 41 23 6 = 192 := by
      simp only [fee₀,orders,extra,width,charge,hs,ite_true]
      decide
    have h₁ : A.fee₁ 41 23 6 = 252 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,ite_true]
      decide
    rw [h₀,h₁,ite_eq_right (by decide),add_zero]
theorem cubic_slack {e b D f : ℕ} (he : 42614129160 ≤ e) (hb : 1000 ≤ b)
    (hd : D ≤ 131071 + b) (hf : f ≤ 262144) :
    262144*(192*(27*e+1)+252*e) + f*(7569*e+285) +
      (Pole.size 41 (27*e) 1 b + Pole.size 41 (27*e) p b) + (27*e+1)*(D*861) <
      (27*e+1)*(42*(41*b+41*b+(178315*23+f*6))) := by
  rw [size41,size41]
  unfold Soft.Twist.p
  have hde := Nat.mul_le_mul_right e hd
  have hfe := Nat.mul_le_mul_right e hf
  have hbe := Nat.mul_le_mul_left (b-1000) he
  rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
  have hm₁ := Nat.mul_le_mul_right 42614129160 hb
  have hm₂ := Nat.mul_le_mul_right e hb
  have hprod : b*42614129160 + 1000*e ≤ b*e + 1000*42614129160 := by omega
  linarith only [hd,hde,hf,hfe,hprod,he,hb]
def budgetHeight (b f : ℕ) := 41*b+41*b+(178315*23+f*6)
theorem cubic_budget (A : I → Station 2 2 e) {b D : ℕ} (he : 42614129160 ≤ e)
    (hb : 1000 ≤ b) (hd : D ≤ 131071 + b) :
    (∑ i, (A i).bill 41 (27*e) D (budgetHeight b (residue A)) 23 6) +
      (Pole.size 41 (27*e) 1 b + Pole.size 41 (27*e) p b) <
      finrank L (Series 41 (27*e) D (budgetHeight b (residue A))) := by
  have hw : residue A ≤ 262144 := by
    unfold residue
    exact (card_filter_le _ _).trans (by rw [card_univ,IRSProfile.card_index])
  refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _ =>
    Station.cubic_bill (A i) _ _) _) ?_
  rw [sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
    ← sum_filter,sum_const,smul_eq_mul]
  exact Nat.lt_of_add_lt_add_right ((cubic_slack he hb hd hw).trans_le (finrank_lower41 ..))
end Sheet
end Quartz72
end
end

/- QuartzPoleCap -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Sheet
variable {e : ℕ}
theorem Input.cubic_station (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (A : I → Station 2 2 e) (he : 42614129160 ≤ e)
    (hx : ∀ i, (A i).x = anchor i) (hy : ∀ i, (A i).y = symbol r i)
    (hw : ∀ z ∈ Γ, ∀ i, (A i).covers (liftPoly (g z)) (algebraMap K L z)) :
    Γ.card ≤ 9639*e+41 := by
  have hinj : Function.Injective (fun i => (A i).x) := by
    exact (fun i j hij => anch_injective ((hx i).symm.trans (hij.trans (hx j))))
  have hb : 1000 ≤ B.natDegree := by
    have := h.lower
    omega
  obtain ⟨P,R,hP,hR,hpr,hu,hv,hz⟩ := posts h
  have hp : avoids P A := fun i => by rw [hx]; exact hu i
  have hr : avoids R A := fun i => by rw [hx]; exact hv i
  let D := 131071 + B.natDegree - a
  let L₀ := budgetHeight B.natDegree (residue A)
  obtain ⟨H,hn,h₀,h₁,h₂,h₃,hh⟩ := interpolation_poles P R A hinj hp hr hpr 41 (27*e) D 23 6
    178315 L₀ (by rw [hP,hR]; exact le_rfl)
    (by rw [hP,hR]; exact cubic_budget A he hb (Nat.sub_le ..))
  have he' : ∀ z ∈ Γ, eval (Curve.scalarPoint g z) H = 0 := by
    intro z hz'
    obtain ⟨hw₁,hw₂⟩ := hz z (hΓ hz')
    apply hh g z _ _ (hw z hz') hw₁ hw₂
    · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
    · rw [score_eq hx hy]
      exact h.hits z (hΓ hz')
  have := h.scalar_small hΓ hn h₁ h₂ h₀ h₃ (by decide) (by decide) he'
  omega
end Quartz72
end
end

/- QuartzPlace -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P : Panel} {H : Law} {d : Exp} {E : ℕ}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def placeIdx (d : Exp) := vector (d 0) (d 1) (d 3) 0
def place (P : Panel) := reindex (embed P) (embed P).support placeIdx
theorem place_ne (hn : P ≠ 0) : place P ≠ 0 := by
  obtain ⟨d,hd⟩ := support_nonempty.mpr (embed_ne hn)
  unfold place
  refine reindex_ne (H := embed P) (f := placeIdx) (S := (embed P).support) ?_ hd hd
  intro u hu v hv he
  have h₂ : u 2 = v 2 := (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hu).trans
    (embed_deg₂ P).le)).trans (Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hv).trans
      (embed_deg₂ P).le)).symm
  ext i
  fin_cases i
  · exact DFunLike.congr_fun he 0
  · exact DFunLike.congr_fun he 1
  · exact h₂
  · exact DFunLike.congr_fun he 2
theorem place_seed (P : Panel) : seedDegree (place P) ≤ degreeOf 3 P := by
  have h₃ : degreeOf 3 (place P) = 0 := Nat.eq_zero_of_le_zero
    (reindex_degree (H := embed P) (f := placeIdx) (S := (embed P).support) fun _ _ => le_rfl)
  rw [seedDegree,h₃,mul_zero,add_zero]
  refine reindex_degree (H := embed P) (f := placeIdx) (S := (embed P).support) fun d hd => ?_
  exact (le_degreeOf_of_mem_support 3 hd).trans (embed_deg P 3)
theorem place_deg₃ (P : Panel) : degreeOf 3 (place P) = 0 :=
  Nat.eq_zero_of_le_zero (reindex_degree (H := embed P) (f := placeIdx) (S := (embed P).support) fun _ _ => le_rfl)
theorem place_deg₁ (P : Panel) : degreeOf 1 (place P) ≤ degreeOf 1 P :=
  reindex_degree (H := embed P) (f := placeIdx) (S := (embed P).support) fun _ hd => (le_degreeOf_of_mem_support 1 hd).trans (embed_deg P 1)
theorem place_jdeg (P : Panel) : jetDegree (place P) ≤ jdeg P := by
  refine jetDegree_le fun d hd => ?_
  obtain ⟨e,he,rfl⟩ := reindex_index (H := embed P) (f := placeIdx) hd
  exact (jet_index he).trans (embed_jdeg P)
theorem place_slope (ht : Thin P) : degreeOf 0 (pderiv 1 (place P)) ≤ 1 := by
  apply degreeOf_le_iff.mpr
  intro d hd
  obtain ⟨e,he,hd'⟩ := reindex_index (H := embed P) (f := placeIdx) (pderiv_index hd)
  obtain ⟨u,hu,rfl⟩ := embed_index he
  have he₀ := DFunLike.congr_fun hd' 0
  have he₁ := DFunLike.congr_fun hd' 1
  simp [placeIdx,reduced] at he₀ he₁
  have := ht u hu
  omega
theorem place_eval (P : Panel) (u v x y : XField) :
    eval ![u,v,x,y] (place P) = eval ![u,v,0,x] (embed P) := by
  rw [place,reindex_eval,eval_eq']
  refine sum_congr rfl fun d hd => ?_
  have hx := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 2 hd).trans (embed_deg₂ P).le)
  rw [Fin.prod_univ_four,placeIdx,vector₀,vector₁,vector₂,vector₃,hx,pow_zero,pow_zero,
    mul_one,mul_one]
  rfl
theorem place_count (hf : Solves (raw g) Γ P) : Counts g Γ (place P) := by
  intro z hz
  have he : eval (point g z) (place P) = eval (lifted g z) (embed P) :=
    place_eval P (physical (g z)) (physical (g z).derivative) (seed z) (seed (σ z))
  rw [he,embed_eval]
  exact (congrArg (algebraMap (Polynomial L) XField) (hf z hz)).trans (map_zero _)
end Pressure
end Quartz72
end
end

/- QuartzWeak -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet Sheet.Six
variable {P : Panel} {H : Law} {d : Exp} {E i j : ℕ}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem slice_low_ne (hm : degreeOf 3 H = 0) (hd : d ∈ H.support) :
    slice H (d 0) (d 1) ≠ 0 := by
  have h₃ : d 3 = 0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hd).trans hm.le)
  have hs : d ∈ sliceSupport H (d 0) (d 1) := mem_filter.mpr ⟨hd,rfl,rfl⟩
  have hc : (slice H (d 0) (d 1)).coeff (tag d) = H.coeff d := by
    rw [slice,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hs,
      Polynomial.coeff_monomial_same]
    intro u hu hne
    obtain ⟨hu,hu₀,hu₁⟩ := mem_filter.mp hu
    have hu₃ := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 3 hu).trans hm.le)
    apply Polynomial.coeff_monomial_of_ne
    intro he
    rw [tag,tag,h₃,hu₃,mul_zero,add_zero,add_zero] at he
    apply hne
    ext i
    fin_cases i
    · exact hu₀
    · exact hu₁
    · exact he.symm
    · exact hu₃.trans h₃.symm
  intro hz
  rw [hz,Polynomial.coeff_zero] at hc
  exact mem_support_iff.mp hd hc.symm
theorem entries_low_ne (hn : H ≠ 0) (hm : degreeOf 3 H = 0) (he : seedDegree H ≤ E)
    (hx : jetDegree H ≤ 3) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1) :
    Six.entries E H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := Six.jetsSmall_exists _ (Six.jetsSmall_index hx hl hv d hd)
  have hh := slice_low_ne hm hd
  let Q := slice H (d 0) (d 1)
  have ht : Q.natDegree < E+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : Six.entries E H (i,⟨Q.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [Six.entries,hi,jetIndex] at hv'
  exact hv'
theorem weak_law (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : H ≠ 0) (hv : degreeOf 1 H ≤ 1) (hm : degreeOf 3 H = 0)
    (hx : jetDegree H ≤ 3) (hl : degreeOf 0 (pderiv 1 H) ≤ 1)
    (he : seedDegree H ≤ E) (hE : 42614129160 ≤ E)
    (hc : Counts g Γ H) : Γ.card ≤ 9639*E+41 := by
  let f (z : Γ) := liftPoly (g z)
  let l (z : Γ) := algebraMap K L z
  have ht (i : I) : Six.Allowed f l (anchor i) (symbol r i) E := by
    exact Six.allowed_of_value6 (f := f) (a := l) (entries_low_ne hn hm he hx hl hv)
      (fun z => Six.entries_apply he hx hl hv (hc z z.property)) _ _
  unfold Six.Allowed at ht
  choose A hx hy hw using ht
  exact h.cubic_station hΓ A hE hx hy fun z hz i => hw i ⟨z,hz⟩
theorem raw_weak (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : P ≠ 0) (hv : degreeOf 1 P ≤ 1) (hx : jdeg P ≤ 3) (ht : Thin P)
    (he : degreeOf 3 P ≤ E) (hE : 42614129160 ≤ E)
    (hf : Solves (raw g) Γ P) : Γ.card ≤ 9639*E+41 :=
  weak_law h hΓ (place_ne hn) ((place_deg₁ P).trans hv) (place_deg₃ P)
    ((place_jdeg P).trans hx) (place_slope ht) ((place_seed P).trans he) hE (place_count hf)
end Pressure
end Quartz72
end
end

/- QuartzPacketShift -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {H : Law} {J : Switch} {f : Decoders} {E : ℕ}
structure Transfer (J : Switch) (sf sg : Decoders) (t : Finset K) : Prop extends J.Base where
  degreeB : degreeOf 3 J.B = 0
  degreeF : degreeOf 3 J.F ≤ 1
  degreeG : degreeOf 3 J.G ≤ 1
  fit : ∀ z ∈ t, J.Fit (raw sg z) (raw sf z) (label z)
theorem Transfer.shift (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hn : P ≠ 0) (hv : degreeOf 1 P ≤ 1) (hu : jdeg P ≤ 3) (hz : degreeOf 3 P + 7 ≤ E)
    (hf : Solves (raw g) Γ P) :
    ∃ Q : Panel, Q ≠ 0 ∧ jdeg Q ≤ 3 ∧ degreeOf 1 Q ≤ 1 ∧ degreeOf 3 Q + 3 ≤ E ∧
      Solves (raw f) Γ Q := by
  let Q := J.rev.map2.lift 4 P
  have hx : jdeg P + degreeOf 1 P ≤ 4 := by omega
  have he := ht.toBase.revBase
  have hs : degreeOf 3 Q ≤ degreeOf 3 P + 4 :=
    ht.toBase.in_seed ht.degreeB ht.degreeF ht.degreeG hx
  refine ⟨Q,he.lift_ne hn hx,(he.base_linear.jet _ _).trans hu,
    (he.base_linear.slope _ _).trans hv,by omega,?_⟩
  intro z hz
  have hh := ht.toBase.fit_rev (ht.fit z (hΓ hz))
  exact (he.fit_spec hh).zero hx (hf z hz)
theorem Transfer.back (ht : Transfer J f g t) (hΓ : Γ ⊆ t)
    (hf : Solves (raw f) Γ P) : Solves (raw g) Γ (J.map2.lift (jdeg P + degreeOf 1 P) P) := by
  intro z hz
  exact (ht.toBase.fit_spec (ht.fit z (hΓ hz))).zero le_rfl (hf z hz)
theorem Transfer.valuePrices (ht : Transfer J f g t) (h : Input r g t B V F a w) :
    ValuePrices (raw f) t := by
  intro Δ hs P n e hn hv hu he hlo hhi hf
  have hj : jdeg P ≤ n := by
    refine jdeg_le.mpr fun d hd => ?_
    have h₀ := degreeOf_le_iff.mp hu d hd
    have h₁ := le_degreeOf_of_mem_support 1 hd
    omega
  have hl := ht.toBase.base_linear
  have hc : degreeOf 3 (J.map2.lift (jdeg P+degreeOf 1 P) P) ≤ e+n :=
    (ht.toBase.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans (Nat.add_le_add he hj)
  let Q := J.map2.lift (jdeg P+degreeOf 1 P) P
  have hq : Q ≠ 0 := ht.toBase.lift_ne hn le_rfl
  have hv' : degreeOf 1 Q = 0 := Nat.eq_zero_of_le_zero ((hl.slope _ P).trans hv.le)
  have hu' := (degree0 Q).trans ((hl.jet _ P).trans hj)
  refine h.scalar_small hs (embed_ne hq) (Nat.eq_zero_of_le_zero ((embed_deg Q 1).trans hv'.le))
    (embed_deg₂ Q) ((embed_deg Q 0).trans hu') ((embed_deg Q 3).trans hc) hlo hhi ?_
  intro z hz
  have heQ : eval (Curve.scalarPoint g z) (embed Q) = eval (lifted g z) (embed Q) := by
    rw [eval_eq',eval_eq']
    refine sum_congr rfl fun d hd => ?_
    have he' := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans
      ((embed_deg Q 1).trans hv'.le))
    rw [Fin.prod_univ_four,Fin.prod_univ_four,he',pow_zero,pow_zero]
    rfl
  rw [heQ,embed_eval]
  exact (congrArg _ (ht.back hs hf z hz)).trans (map_zero _)
theorem Transfer.weakPrices (ht : Transfer J f g t) (h : Input r g t B V F a w)
    (hE : 42614129160 ≤ E) : WeakPrices (raw f) t E := by
  intro Δ hs P hn hv hu hl he hf
  have hb := ht.toBase
  have hc := hb.base_linear
  have hd : degreeOf 3 (J.map2.lift (jdeg P+degreeOf 1 P) P) ≤ E :=
    (hb.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans
      ((Nat.add_le_add_left hu _).trans he)
  exact raw_weak h hs (hb.lift_ne hn le_rfl) ((hc.slope _ P).trans hv.le)
    ((hc.jet _ P).trans hu) (hc.thin _ (thin_of hv.le hl)) hd hE (ht.back hs hf)
end Pressure
end Quartz72
end
end

/- QuartzChord -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {z : K}
def Output (B V : Polynomial K) (F g f : Decoders) (w : K) (t : Finset K) : Prop :=
  ∀ z ∈ t, B * f z = F z * g z + Polynomial.C (z-w) * (V % B)
theorem output_exists (h : Input r g t B V F a w) : ∃ f, Output B V F g f w t := by
  have hex (z : K) : ∃ f, z ∈ t → B * f = F z * g z + Polynomial.C (z-w) * (V % B) := by
    by_cases hz : z ∈ t
    · have hd : B ∣ F z * g z + Polynomial.C (z-w) * (V % B) := by
        have hres := h.residue z hz
        have hm : F z * g z + Polynomial.C (z-w)*(V % B) +
            B * (Polynomial.C (z-w)*(V/B)) =
            Polynomial.C (z-w)*V + F z * g z := by
          calc
            _ = Polynomial.C (z-w)*((V % B)+B*(V/B)) + F z * g z := by ring
            _ = _ := by rw [EuclideanDomain.mod_add_div]
        exact (dvd_add_left (dvd_mul_right _ _)).mp (hm.symm ▸ hres)
      obtain ⟨Q,hQ⟩ := hd
      exact ⟨Q,fun _ => hQ.symm⟩
    · exact ⟨0,fun h' => (hz h').elim⟩
  choose f hf using hex
  exact ⟨f,hf⟩
theorem Output.degree (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hz : z ∈ t) : (raw f z).natDegree ≤ d₀ := by
  change (Sheet.lift (f z)).natDegree ≤ d₀
  rw [lift_degree]
  by_cases hn : f z = 0
  · rw [hn,Polynomial.natDegree_zero]; exact Nat.zero_le _
  have hu := h.degree z hz
  have hh := h.lower
  have hw := h.width
  have hm := Polynomial.natDegree_mod_lt V (show B.natDegree ≠ 0 by omega)
  have hd : (B * f z).natDegree ≤ B.natDegree + d₀ := by
    rw [ho z hz]
    refine (Polynomial.natDegree_add_le ..).trans (max_le
      (Polynomial.natDegree_mul_le.trans ?_) ((Polynomial.natDegree_C_mul_le ..).trans ?_))
    · rw [h.height z hz]
      unfold d₀
      omega
    · omega
  rw [Polynomial.natDegree_mul h.nonzero hn] at hd
  omega
def frame (r : I → K) (B V : Polynomial K) (F : Decoders) (w : K) (i : I) : Frame :=
  let u := P1.node i
  let m := (V%B).eval u
  ⟨anchor i,label (((F 0).eval u * r i - w*m) / B.eval u),
    label (((F 1 - F 0).eval u * r i + m) / B.eval u)⟩
theorem Output.hit (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hz : z ∈ t) (i : I) (hi : i ∈ marks r (g z)) :
    (frame r B V F w i).hit (raw f z) (label z) := by
  let u := P1.node i
  have hs : B.eval u ≠ 0 := h.sites i
  have hh : (g z).eval u = r i := (mem_filter.mp hi).2
  have he := congrArg (Polynomial.eval u) (ho z hz)
  rw [h.affine z,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_C,hh] at he
  have he' : (f z).eval u = ((F 0).eval u * r i - w*(V%B).eval u)/B.eval u +
      (((F 1 - F 0).eval u * r i + (V%B).eval u) / B.eval u)*z := by
    rw [div_mul_eq_mul_div,← add_div,eq_div_iff hs,mul_comm,he]
    ring
  change ((f z).map label).eval (label u) =
    label (((F 0).eval u * r i - w*(V%B).eval u)/B.eval u) +
      label (((F 1 - F 0).eval u * r i + (V%B).eval u)/B.eval u)*label z
  rw [Polynomial.eval_map_apply,he',map_add,map_mul]
theorem Output.hits (ho : Output B V F g f w t) (h : Input r g t B V F a w)
    (hz : z ∈ t) : target ≤ score (frame r B V F w) (raw f z) (label z) := by
  refine (h.hits z hz).trans (Finset.card_le_card ?_)
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,ho.hit h hz i hi⟩
def bank (B V : Polynomial K) (F : Decoders) (w : K) : Switch :=
  ⟨xp (Sheet.lift B),
    xp (Sheet.lift (F 0)) + zVar*xp (Sheet.lift (F 1-F 0)),
    (zVar-MvPolynomial.C (label w))*xp (Sheet.lift (V%B))⟩
theorem sample_xp (b f : Polynomial L) (z : L) : sample f z (xp b) = b := by
  induction b using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add,map_add,hP,hQ]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,xp_C,xp_X,map_mul,
      map_pow,sample,insert_C,insert_X]
theorem bank_value (h : Input r g t B V F a w) (f : Polynomial L) (z : K) :
    sample f (label z) (bank B V F w).F = Sheet.lift (F z) := by
  conv_rhs => rw [h.affine z,map_add,map_mul,lift_C]
  dsimp only [bank]
  rw [map_add,map_mul,sample_xp,sample_xp,sample,insert_Z]
theorem bank_fit (h : Input r g t B V F a w) (ho : Output B V F g f w t) (hz : z ∈ t) :
    (bank B V F w).Fit (raw g z) (raw f z) (label z) := by
  rw [Switch.Fit,bank_value h]
  change sample (raw g z) (label z) (xp (Sheet.lift B)) * Sheet.lift (f z) =
    Sheet.lift (F z) * Sheet.lift (g z) + sample (raw g z) (label z)
      ((zVar - MvPolynomial.C (label w)) * xp (Sheet.lift (V%B)))
  rw [sample_xp,map_mul,map_sub,sample_xp,sample,insert_Z,insert_C,← map_sub,← map_sub]
  have hh := congrArg Sheet.lift (ho z hz)
  rw [map_mul,map_add,map_mul,map_mul,lift_C] at hh
  exact hh
end Pressure
end Quartz72
end
end

/- QuartzBank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {f : Decoders} {P : Panel} {H : Law} {E : ℕ}
theorem xp_jdeg (b : Polynomial L) : jdeg (xp b) = 0 := xp_wt _ (by decide) _
theorem bank_transfer (h : Input r g t B V F a w) (ho : Output B V F g f w t) :
    Transfer (bank B V F w) f g t := by
  have hz : jdeg zVar = 0 := wt_var _ _
  have h₀ : jdeg (zVar - MvPolynomial.C (label w)) = 0 := by
    refine Nat.eq_zero_of_le_zero ((wt_sub ..).trans ?_)
    rw [weightedTotalDegree_C]
    exact max_le hz.le le_rfl
  have hb : (bank B V F w).B ≠ 0 := by
    intro hh
    have he := congrArg (sample 0 0) hh
    change sample 0 0 (xp (Sheet.lift B)) = sample 0 0 0 at he
    rw [sample_xp,map_zero] at he
    exact (map_ne_zero_iff _ lift_inj).mpr h.nonzero he
  have hf : (bank B V F w).F ≠ 0 := by
    intro hh
    have he := bank_value h 0 w
    rw [hh,map_zero] at he
    have hn : F w ≠ 0 := by
      intro h'
      have hg := h.safe w h.anchor 0
      rw [h',Polynomial.eval_zero] at hg
      exact hg rfl
    exact (map_ne_zero_iff _ lift_inj).mpr hn he.symm
  refine ⟨⟨xp_jdeg _,?_,?_,hb,hf⟩,xp_deg (by decide) _,?_,?_,
    fun z hz => bank_fit h ho hz⟩
  · apply Nat.eq_zero_of_le_zero
    refine (wt_add ..).trans (max_le (xp_jdeg _).le ((weightedTotalDegree_mul_le ..).trans ?_))
    exact Nat.add_le_add hz.le (xp_jdeg _).le
  · apply Nat.eq_zero_of_le_zero
    exact (weightedTotalDegree_mul_le ..).trans (Nat.add_le_add h₀.le (xp_jdeg _).le)
  · refine (degreeOf_add_le ..).trans (max_le ?_ ((degreeOf_mul_le ..).trans ?_))
    · rw [xp_deg (by decide)]; decide
    · rw [xp_deg (by decide),zVar,degreeOf_X_self]
  · refine (degreeOf_mul_le ..).trans ?_
    rw [xp_deg (by decide),add_zero]
    refine (degreeOf_sub_le ..).trans ?_
    rw [degreeOf_C,zVar,degreeOf_X_self]
    decide
theorem cubic_bound (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hE : 42614129160 ≤ E) (hn : H ≠ 0) (hm : degreeOf 2 H < p)
    (hx : jetDegree H ≤ 3) (hv : degreeOf 1 H ≤ 1) (he : seedDegree H + 7 ≤ E)
    (hc : Counts g Γ H) : Γ.card ≤ 9650*E := by
  obtain ⟨f,hf⟩ := output_exists h
  have ht := bank_transfer h hf
  obtain ⟨P,hp,hu,hv,hz,hP⟩ := raw_law hn hm hx hv le_rfl hc
  obtain ⟨Q,hq,hj,hl,hd,hQ⟩ := ht.shift hΓ hp hv hu (show degreeOf 3 P+7 ≤ E by omega) hP
  have hg : GridData (frame r B V F w) (raw f) t :=
    ⟨(algebraMap K L).injective.comp P1.node.injective,fun _ hz => hf.degree h hz,
      fun _ hz => hf.hits h hz,ht.valuePrices h⟩
  exact (hg.mono hΓ).full hE (fun hs => ht.weakPrices h hE (hs.trans hΓ)) hq hl hj hd hQ
end Pressure
end Quartz72
end
end

/- QuartzDirect -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem Input.general_cubic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} {E : ℕ} (hE : 42614129160 ≤ E) (hn : H ≠ 0) (hm : degreeOf 2 H < p)
    (hx : jetDegree H ≤ 3) (hv : degreeOf 1 H ≤ 1) (he : seedDegree H + 7 ≤ E)
    (hc : Counts g Γ H) : Γ.card ≤ 9650*E :=
  Pressure.cubic_bound h hΓ hE hn hm hx hv he hc
theorem Input.general_cubic20 (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} (hn : H ≠ 0) (hx : jetDegree H ≤ 3) (hv : degreeOf 1 H ≤ 1)
    (ha : degreeOf 2 H ≤ 30000) (hb : degreeOf 3 H ≤ 20)
    (hc : Counts g Γ H) : Γ.card ≤ 412*10^12 := by
  refine (h.general_cubic hΓ (E := 42614158667) (by decide) hn
    (ha.trans_lt (by decide)) hx hv ?_ hc).trans (by decide)
  unfold seedDegree Soft.Twist.p
  omega
theorem Input.general_cubic30 (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    {H : Law} (hn : H ≠ 0) (hx : jetDegree H ≤ 3) (hv : degreeOf 1 H ≤ 1)
    (ha : degreeOf 2 H ≤ 30000) (hb : degreeOf 3 H ≤ 30)
    (hc : Counts g Γ H) : Γ.card ≤ 617*10^12 := by
  refine (h.general_cubic hΓ (E := 63921222997) (by decide) hn
    (ha.trans_lt (by decide)) hx hv ?_ hc).trans (by decide)
  unfold seedDegree Soft.Twist.p
  omega
end Quartz72
end
end
end UnitRevisedNorth055

section UnitRevisedCheap
set_option autoImplicit false
/- AtlasQuillSeries71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (chain)
def den (M : Raw) := M ^ 2
def force (M N : Raw) := M * N
def loss (M N : Raw) := 2*(M*pderivX M -
  N * pderiv 0 M)
def turn (M N F : Raw) := den M * pderivX F - force M N * pderiv 0 F
def num (M N : Raw) : ℕ → Raw
  | 0 => v 0
  | i+1 => C (↑(i+1:ℕ):BaseField)⁻¹ *
      (turn M N (num M N i) - (i:Raw)*loss M N*num M N i)
theorem regular (M N : Raw) : turn M N (den M) = den M * loss M N := by
  simp only [turn,den,sq,force,loss,pderivX_mul,Derivation.leibniz,smul_eq_mul]
  ring
theorem exact_eval (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (hz : eval x N + eval x M * dX (x 0) = 0) (F : Raw) :
    eval x (turn M N F) = eval x (den M)*dX (eval x F) := by
  rw [chain hx F]
  simp only [turn,den,force,map_sub,map_mul,map_pow]
  linear_combination -eval x M*eval x (pderiv 0 F)*hz
theorem succ_ne (h : i+1 ≤ 136587) : (↑(i+1:ℕ):BaseField) ≠ 0 := by
  have hn := nat_ne (n:=i+1) (by omega) (h.trans_lt (by decide))
  intro he
  apply hn
  rw [←map_natCast (algebraMap BaseField Ω),he,map_zero]
theorem correct (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (hz : eval x N + eval x M * dX (x 0) = 0)
    (hy : x 0 = ι y) (hb : eval x (den M) ≠ 0) (hi : i ≤ 136587) :
    eval x (num M N i) = eval x (den M) ^ i * ι (Polynomial.hasseDeriv i y) := by
  have hL : eval x (loss M N) = dX (eval x (den M)) := by
    apply mul_left_cancel₀ hb
    rw [←map_mul,← regular,exact_eval hx hz]
  induction i with
  | zero => rw [num,eval_X,hy,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
  | succ i ih =>
    rw [num,map_mul,eval_C,map_sub,exact_eval hx hz,map_mul,map_mul,map_natCast,hL,ih (by omega),
      dX_mul,dX_pow,Motor.hasse_step]
    apply mul_left_cancel₀ (succ_ne hi)
    rw [←mul_assoc,mul_inv_cancel₀ (succ_ne hi),one_mul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
      ring
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillBound71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (u_bound x_bound pair_bound)
variable {d : ℕ} {a : Fin 2 → ℕ}
theorem den_bound (h : Bound M d 0 a) :
    Bound (den M) (2*d) 0 (fun i => 2*a i) := by
  rw [den,pow_two]
  exact pair_bound h h
theorem loss_bound (h : Bound M d 0 a) (k : Bound N d 0 a) :
    Bound (loss M N) (2*d) 0 (fun i => 2*a i) :=
  ((pair_bound h (x_bound h)).sub
    (pair_bound k (u_bound h))).two_mul
theorem num_bound (h : Bound M d 0 a) (k : Bound N d 0 a) (hd : 1 ≤ d) (n : ℕ) :
    Bound (num M N n) ((5+n)*(2*d)) 0 (fun j => (5+n)*(2*a j)) := by
  induction n with
  | zero =>
    rw [num]
    apply bound_iff.mpr
    intro e he
    rw [support_X,mem_singleton] at he
    subst e
    simp
    omega
  | succ i ih =>
    have hh : Bound (force M N) (2*d) 0 (fun i => 2*a i) :=
      pair_bound h k
    rw [num,turn,←add_assoc]
    simp only [Nat.add_mul (5+i) 1,one_mul]
    apply Bound.const_mul
    apply Bound.sub
    · apply Bound.sub
      · exact ((den_bound h).mul (x_bound ih)).mono (by omega) le_rfl (fun i => by omega)
      exact (hh.mul (u_bound ih)).mono (by omega) le_rfl (fun i => by omega)
    exact (((loss_bound h k).nat_mul i).mul ih).mono (by omega) le_rfl (fun i => by omega)
theorem den_tile (h : Bound M d 0 a) :
    includeRaw (den M) ∈ tile slots (2*d) 0 (fun i => 2*a i) 1 := by
  simp only [tile,one_mul]
  exact bound_raw.mp (den_bound h)
theorem num_tile (h : Bound M d 0 a) (k : Bound N d 0 a) (hd : 1 ≤ d) (n : ℕ) :
    includeRaw (num M N n) ∈ tile slots (2*d) 0 (fun i => 2*a i) (5+n) := by
  simp only [tile,mul_zero]
  exact bound_raw.mp (num_bound h k hd n)
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillPair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (down panel panel_good coord_moves panel_coord pair short short_zero short_eval)
variable {d a : ℕ}
variable {U B : R} {G : ℕ → R}
theorem descend_fit (q : Fits (tile slots (2*d) 0
    (fun i => 2* (![a,0] : Fin 2 → ℕ) i) 2) U B G) :
    Fits (panel d a) (down U) (down B) (fun i => down (G i)) := by
  intro f k hf
  let D := tile slots (2*d) 0 (fun i => 2* (![a,0] : Fin 2 → ℕ) i) 2
  have he : down.comp (aeval (R:=Ω) (inputs U B G)) =
      aeval (R:=Ω) (inputs (down U) (down B) (fun i => down (G i))) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rcases i with _|(_|i) <;> rfl
  change _ ∈ (D.map down.toLinearMap)^k
  rw [←he,AlgHom.comp_apply,←Submodule.map_pow]
  exact ⟨_,q hf,map_pow down _ _⟩
theorem ladder (h : Bound M d 0 ![a,0]) (k : Bound N d 0 ![a,0]) (hd : 1 ≤ d) (ha : 1 ≤ a) :
    Ladder ⊥ (panel d a) (down (includeRaw (den M)))
      (fun i => down (includeRaw (num M N i))) := by
  refine ⟨panel_good ..,?_⟩
  intro J _ _ hj
  obtain ⟨i,hi⟩ := coord_moves hj
  obtain ⟨U,he,hU⟩ := panel_coord hd ha i
  refine ⟨down U,by rw [he];exact hi,?_⟩
  exact descend_fit (fits_box (Nat.zero_le _) hU (den_tile h) (fun i _ => num_tile h k hd i))
theorem senses (hz : ∀ z ∈ Γ, eval (short g s z) N + eval (short g s z) M * dX (short g s z 0) = 0)
    (hb : ∀ z ∈ Γ, eval (Still.pair g s z) (down (includeRaw (den M))) ≠ 0) :
    Reads (Still.pair g s) g Γ (down (includeRaw (den M))) (fun i => down (includeRaw (num M N i))) 136587 := by
  intro z hm i hi
  have he := hz z hm
  have hn := hb z hm
  rw [short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective] at hn
  rw [short_eval,short_eval,correct (short_zero g s z) he (y:=liftPoly (g z)) rfl hn hi,map_mul,map_pow,
    liftPoly,Polynomial.hasseDeriv_map]
  rfl
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Still (down panel panel_good panel_le short short_eval)
theorem panel_cost :
    mixed (⊥ : Ideal PairRing) [panel 5 325,panel 5 325] ≤ 52000 := by
  have hh : dim (⊥ : Ideal PairRing) ≤ 1+1 := by simp
  have hl : ProperList ([]:List (Submodule Ω PairRing)) := by simp [ProperList]
  have hp := panel_good 5 325
  have hc := cube_good Ω ![4*325,4*5]
  refine (mixed_mono (hl.cons hp) hh hp hc (panel_le 5 325)).trans ?_
  rw [mixed_perm (I:=(⊥ : Ideal PairRing)) ((hl.cons hp).cons hc) hh
    (List.Perm.swap (panel 5 325) (cube Ω ![4*325,4*5]) [])]
  refine (mixed_mono (hl.cons hc) hh hp hc (panel_le 5 325)).trans ?_
  rw [Radial.mixed_cube]
  norm_num
theorem cost (pk : Agreement g s Γ h) (hh : h ≤ 5516) (hs : Δ ⊆ Γ)
    (hm : Bound M 5 0 ![325,0]) (hn : Bound N 5 0 ![325,0])
    (hz : ∀ z ∈ Δ, eval (short g 0 z) N + eval (short g 0 z) M * dX (short g 0 z 0) = 0)
    (hb : ∀ z ∈ Δ, eval (short g 0 z) M ≠ 0) :
    Δ.card ≤ 225587000000000 := by
  have hd : ∀ z ∈ Δ, eval (Still.pair g 0 z) (down (includeRaw (den M))) ≠ 0 := by
    intro z he
    rw [short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective,den,map_pow]
    exact pow_ne_zero _ (hb z he)
  have h₁ := (ladder hm hn (by decide) (by decide)).total pk hh hs (senses hz hd)
    hd (Still.pair_inj g 0).injOn (J:=⊥) (by infer_instance) le_rfl (n:=2)
    (by simp) (fun z _ => by simp)
  change (Δ.card:ℚ) ≤ 65865^2 * mixed ⊥ [panel 5 325,panel 5 325] at h₁
  have hu : (Δ.card:ℚ) ≤ 225587000000000 := by linarith only [h₁,panel_cost]
  exact_mod_cast hu
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillTransport71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz72 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
def bring (G : Law) : Raw :=
  rename planeVar (MvPolynomial.map Slope.coeffEquiv.toRingHom G)
theorem bring_raw (G : Law) : includeRaw (bring G) = Slope.embed G := by
  rw [bring,includeRaw,map_rename,MvPolynomial.map_map]
  rfl
theorem bring_eval (g : Decoders) (z : K) (G : Law) :
    eval (physicalPoint g 0 z) (bring G) = Slope.coeffEquiv (eval (Quartz72.point g z) G) := by
  have h : Slope.moveSeeds 0 = 0 := by
    funext i
    fin_cases i <;> simp [Slope.moveSeeds,Quartz71.seed]
  apply (algebraMap BaseField Ω).injective
  rw [←raw_eval,bring_raw,Slope.embed_apply,aeval_rename,Slope.embed_at,h,sub_zero,
    aeval_eq_eval,eval_map,←eval₂_comp]
  rfl
theorem bring_degree (G : Law) (i : Fin 4) :
    degreeOf (planeVar i) (bring G) = degreeOf i G := by
  rw [bring,degreeOf_rename_of_injective planeVar_inj,degreeOf_eq_sup,
    support_map_of_injective _ Slope.coeffEquiv.injective,←degreeOf_eq_sup]
theorem bring_free (G : Law) : degreeOf 2 (bring G) = 0 := by
  unfold bring
  by_contra h
  obtain ⟨i,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
  exact Fin.succAbove_ne _ _ he
theorem bring_bound (hu : degreeOf 0 G ≤ 5) (hv : degreeOf 1 G = 0)
    (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G = 0) :
    Bound (bring G) 5 0 ![325,0] := by
  apply bound_iff.mpr
  intro e he
  have h₀ : e 0 ≤ 5 := (le_degreeOf_of_mem_support (planeVar 0) he).trans ((bring_degree G 0).le.trans hu)
  have h₁ : e 1 ≤ 0 := (le_degreeOf_of_mem_support (planeVar 1) he).trans ((bring_degree G 1).le.trans hv.le)
  have h₂ : e 2 ≤ 0 := (le_degreeOf_of_mem_support 2 he).trans (bring_free G).le
  have h₃ : e 3 ≤ 325 := (le_degreeOf_of_mem_support (planeVar 2) he).trans ((bring_degree G 2).le.trans ha)
  have h₄ : e 4 ≤ 0 := (le_degreeOf_of_mem_support (planeVar 3) he).trans ((bring_degree G 3).le.trans hb.le)
  exact ⟨by omega,by omega,h₃,h₄⟩
theorem bring_at (x : Fin 5 → BaseField) (hv : degreeOf 1 G = 0) (hb : degreeOf 3 G = 0) :
    eval ![x 0,0,0,x 3,0] (bring G) = eval x (bring G) := by
  refine eval₂Hom_congr' rfl ?_ rfl
  intro i hi _
  have h := mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · rfl
  · exact (h ((bring_degree G 1).trans hv)).elim
  · exact (h (bring_free G)).elim
  · rfl
  · exact (h ((bring_degree G 3).trans hb)).elim
theorem bring_short (g : Decoders) (z : K) (hv : degreeOf 1 G = 0) (hb : degreeOf 3 G = 0) :
    eval (short g 0 z) (bring G) = Slope.coeffEquiv (eval (Quartz72.point g z) G) := by
  rw [←bring_eval]
  exact bring_at (physicalPoint g 0 z) hv hb
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillSlope71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz72 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
def slopeQ (G : Law) := pderiv 1 G
def biasQ (G : Law) := G - v 1 * slopeQ G
theorem slope_low (hv : degreeOf 1 G ≤ 1) : degreeOf 1 (slopeQ G) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one 1 G).trans (by omega))
theorem slope_ne (hv : degreeOf 1 G = 1) : slopeQ G ≠ 0 := by
  apply pderiv_ne_zero_of_natCast_ne_zero
  rw [hv,Nat.cast_one]
  exact one_ne_zero
theorem slope_cap (j : Fin 4) (G : Law) : degreeOf j (slopeQ G) ≤ degreeOf j G :=
  degreeOf_pderiv_le ..
theorem bias_low (hv : degreeOf 1 G ≤ 1) : degreeOf 1 (biasQ G) = 0 := by
  have he : degreeOf 1 (biasQ G) ≤ 1 := by
    refine (degreeOf_sub_le ..).trans (max_le hv ((degreeOf_mul_le ..).trans ?_))
    rw [slope_low hv,degreeOf_X_self]
  by_contra hn
  apply slope_ne (show degreeOf 1 (biasQ G) = 1 by omega)
  rw [slopeQ,biasQ,map_sub,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero (slope_low hv)]
  simp [slopeQ]
theorem bias_cap (hj : j ≠ 1) (G : Law) : degreeOf j (biasQ G) ≤ degreeOf j G := by
  refine (degreeOf_sub_le ..).trans (max_le le_rfl ((degreeOf_mul_le ..).trans ?_))
  rw [degreeOf_X_of_ne hj,zero_add]
  exact degreeOf_pderiv_le ..
theorem speed (g : Decoders) (z : K) :
    dX (short g 0 z 0) = Slope.coeffEquiv (Quartz72.point g z 1) := by
  apply (algebraMap BaseField Ω).injective
  have h₁ := congrFun (Slope.embed_at g 0 z) 1
  change point g 0 z 1 = Slope.coeffIn (Quartz72.point g z 1 - 0) at h₁
  rw [sub_zero] at h₁
  change algebraMap BaseField Ω (dX (ι (liftPoly (g z)))) = Slope.coeffIn (Quartz72.point g z 1)
  rw [dX_algebraMap]
  exact h₁
theorem solve (hv : degreeOf 1 G = 1) (hb : degreeOf 3 G = 0)
    (hz : eval (Quartz72.point g z) G = 0) :
    eval (short g 0 z) (bring (biasQ G)) + eval (short g 0 z) (bring (slopeQ G)) *
      dX (short g 0 z 0) = 0 := by
  rw [bring_short g z (bias_low hv.le) (Nat.eq_zero_of_le_zero
      ((bias_cap (show (3:Fin 4) ≠ 1 by decide) G).trans hb.le)),
    bring_short g z (slope_low hv.le) (Nat.eq_zero_of_le_zero ((slope_cap 3 G).trans hb.le)),
    speed,biasQ,map_sub,hz,map_mul,eval_X,map_sub,map_zero,map_mul]
  ring
end Iris71.Geo.Ruling.Tuned.Quill
end
end

/- AtlasQuillSplit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned.Quill
open Koala73.Geometry MvPolynomial Finset Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz72 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
variable {r : I → K} {B₁ V₁ : Polynomial K} {J : Decoders} {a : ℕ}
theorem capture (hv : degreeOf 1 G = 1) :
    ∃ H : Law, H ∣ G ∧ Irreducible H ∧ degreeOf 1 H = 1 := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp at hv
  | h₂ c hc =>
    obtain ⟨q,_,he⟩ := isUnit_iff_eq_C_of_isReduced.mp hc
    rw [he,degreeOf_C] at hv
    contradiction
  | h₃ f q hf hq ih =>
    rw [degreeOf_mul_eq hq.ne_zero hf] at hv
    by_cases he : degreeOf 1 q = 1
    · exact ⟨q,dvd_mul_right ..,hq.irreducible,he⟩
    obtain ⟨H,hd,hi,hv⟩ := ih (by omega)
    exact ⟨H,hd.trans (dvd_mul_left ..),hi,hv⟩
theorem scalar (q : Input r g Γ B₁ V₁ J a s) (hs : Δ ⊆ Γ) (hn : G ≠ 0)
    (hu : degreeOf 0 G ≤ 5) (hv : degreeOf 1 G = 0)
    (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G ≤ 7) (hc : Counts g Δ G) :
    Δ.card ≤ 550000000000 := by
  have he : Quartz72.seedDegree G ≤ 14914945356 := by
    unfold Quartz72.seedDegree Soft.Twist.p
    omega
  have ht := q.value_small hs hn hu hv (ha.trans_lt (by decide)) he (by decide) (by decide) hc
  omega
theorem active (q : Input r g Γ B₁ V₁ J a s) (pk : Agreement g s Γ h) (hh : h ≤ 5516)
    (hs : Δ ⊆ Γ) (hu : degreeOf 0 G ≤ 5) (hv : degreeOf 1 G = 1)
    (ha : degreeOf 2 G ≤ 325) (hb : degreeOf 3 G = 0) (hc : Counts g Δ G) :
    Δ.card ≤ 226137000000000 := by
  let A := Δ.filter (fun z => eval (Quartz72.point g z) (slopeQ G) = 0)
  let U := Δ.filter (fun z => ¬ eval (Quartz72.point g z) (slopeQ G) = 0)
  have hm : degreeOf 3 (slopeQ G) = 0 := Nat.eq_zero_of_le_zero ((slope_cap 3 G).trans hb.le)
  have ht : A.card ≤ 550000000000 :=
    scalar q ((filter_subset ..).trans hs) (slope_ne hv) ((slope_cap 0 G).trans hu) (slope_low hv.le)
      ((slope_cap 2 G).trans ha) (hm.le.trans (by decide)) (fun _ hz => (mem_filter.mp hz).2)
  have hU : U.card ≤ 225587000000000 := by
    refine cost pk hh ((filter_subset ..).trans hs)
      (bring_bound ((slope_cap 0 G).trans hu) (slope_low hv.le) ((slope_cap 2 G).trans ha) hm)
      (bring_bound ((bias_cap (by decide) G).trans hu) (bias_low hv.le) ((bias_cap (by decide) G).trans ha)
        (Nat.eq_zero_of_le_zero ((bias_cap (by decide) G).trans hb.le)))
      (fun z hz => solve hv hb (hc z (mem_filter.mp hz).1)) ?_
    intro z hz
    rw [bring_short g z (slope_low hv.le) hm,map_ne_zero_iff _ Slope.coeffEquiv.injective]
    exact (mem_filter.mp hz).2
  have hsum : A.card + U.card = Δ.card := card_filter_add_card_filter_not _
  omega
end Iris71.Geo.Ruling.Tuned.Quill
end
end
end UnitRevisedCheap

section UnitRevisedNorth065
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzScheme -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
structure Exact (A : I → Frame) (P : Panel) (q : I → ℕ) : Prop where
  vanish : ∀ i, xVar^(q i) ∣ (A i).shift P
  exactOrder : ∀ i, ¬ xVar^(q i+1) ∣ (A i).shift P
structure Scheme where
  B : ℕ
  w : ℕ
  need : I → ℕ
namespace Scheme
variable (p : Scheme)
def regular : Prop := 4 ≤ p.B ∧ 1 ≤ p.w
def fullFee := ∑ i, area p.B p.w (p.need i)
def subFee (q : I → ℕ) := ∑ i, area (p.B-4) (p.w-1) (p.need i-q i)
end Scheme
variable {B w S h m n : ℕ} {P Q : Panel}
theorem strip_product₄ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hl : 4 ≤ B)
    (hw : 1 ≤ w) (hq : Q ∈ strip (B-4) (w-1) (S-degreeOf 3 P-B+(B-4)))
    (hs : degreeOf 3 P + B ≤ S) : P*Q ∈ strip B w S := by
  by_cases hn : Q = 0
  · rw [hn,mul_zero]; exact Submodule.zero_mem _
  obtain ⟨h₀,h₁,h₃⟩ := strip_caps hq hn
  exact strip_of ((weightedTotalDegree_mul_le ..).trans
      (show jdeg P+jdeg Q ≤ B by omega))
    ((degreeOf_mul_le ..).trans (by omega)) ((degreeOf_mul_le ..).trans_lt (by omega))
namespace Frame
variable (A : Frame)
abbrev Small₄ (P : Panel) (B w S m n : ℕ) :=
  Local (B-4) (w-1) (S-degreeOf 3 P-B) (m-n)
def multiplier₄ (P : Panel) (B w S m n : ℕ) : (Small₄ P B w S m n → L) →ₗ[L] Panel :=
  mix A.restore
theorem multiplier₄_room (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hl : 4 ≤ B)
    (hw : 1 ≤ w) (f : Small₄ P B w S m n → L) :
    P*A.multiplier₄ P B w S m n f ∈ strip B w S := by
  rw [multiplier₄,mix_apply,Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_smul_comm]
  have hi := i.hk
  exact Submodule.smul_mem _ _ (strip_product₄ hu hv hl hw
    (A.reverse.move_strip i.base_mem) (by omega))
theorem multiplier₄_test (h : xVar^n ∣ A.shift P) (hn : ¬xVar^(n+1) ∣ A.shift P)
    {f : Small₄ P B w S m n → L}
    (hz : trim m (A.shift (P*A.multiplier₄ P B w S m n f)) = 0) : f = 0 := by
  rw [map_mul,trim_zero] at hz
  have hd := divide_product h hn hz
  simp only [multiplier₄,mix_apply,map_sum,map_smul,A.shift_restore] at hd
  exact funext (Slot.out_test hd)
end Frame
open Module
namespace Scheme
variable (p : Scheme) (P : Panel) (A : I → Frame) (q : I → ℕ) (S : ℕ)
abbrev Extra := (i : I) → Frame.Small₄ P p.B p.w S (p.need i) (q i) → L
abbrev Report := (i : I) → hub p.B p.w (S+p.B) (p.need i)
theorem extra_rank : finrank L (p.Extra P q S) = (S-degreeOf 3 P-p.B)*p.subFee q := by
  rw [finrank_pi_fintype,subFee,mul_sum]
  exact sum_congr rfl fun i _ => (finrank_pi L).trans (Slot.local_card ..)
theorem report_rank : finrank L (p.Report S) ≤ (S+p.B)*p.fullFee := by
  let _ : ∀ i : I, Module.Free L (hub p.B p.w (S+p.B) (p.need i)) := fun _ => by infer_instance
  rw [finrank_pi_fintype,fullFee,mul_sum]
  exact sum_le_sum fun i _ => hub_rank ..
end Scheme
end Pressure
end Quartz72
end
end

/- QuartzOrderFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P : Panel} {d : Exp} {A : I → Frame} {q : I → ℕ} {f : Polynomial L} {z : L}
namespace Frame
variable (A : Frame)
theorem boundary_order₄ {n : ℕ} (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hq : xVar^(n+1) ∣ A.shift P) (hd : d ∈ (A.move P).support) (hx : d 2 = 0) :
    n ≤ d 0 + d 1 ∧ (d 1 = 1 → n ≤ d 0) ∧ d 0 + d 1 ≤ 4 ∧ d 1 ≤ 1 := by
  have hs := (A.move_slope P).trans hv.le
  rw [A.shift_scale] at hq
  obtain ⟨h₀,h₁⟩ := scale_bottom hs hq hd
  rw [hx,zero_add] at h₀ h₁
  exact ⟨h₀,h₁,(jdeg_index hd).trans ((A.move_jdeg P).trans hu),degreeOf_le_iff.mp hs _ hd⟩
theorem order_cap₄ (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1) :
    ¬xVar^6 ∣ A.shift P := by
  intro hh
  obtain ⟨d,hd,hx⟩ := A.boundary hi hv
  have h := A.boundary_order₄ (n := 5) hu hv hh hd hx
  omega
end Frame
theorem exists_profile₄ (A : I → Frame) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) : ∃ q : I → ℕ, (∀ i, q i ≤ 5) ∧ Exact A P q := by
  have hh (i : I) : ∃ n, ¬xVar^(n+1) ∣ (A i).shift P := ⟨5,(A i).order_cap₄ hi hu hv⟩
  refine ⟨fun i => Nat.find (hh i),fun i => Nat.find_min' (hh i) ((A i).order_cap₄ hi hu hv),?_,
    fun i => Nat.find_spec (hh i)⟩
  intro i
  cases he : Nat.find (hh i) with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n => exact not_not.mp (Nat.find_min (hh i) (show n < Nat.find (hh i) by omega))
theorem tip_cap₄ (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hf : f.natDegree ≤ d₀) (hn : sample f z (tip P) ≠ 0)
    (hx : degreeOf 0 (slope P) ≤ 2) (hv : degreeOf 1 P ≤ 1) :
    cnt q 3 ≤ ht P - 3*d₀ := by
  have hz : jdeg (tip P) = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine jdeg_le.mpr fun d hd => ?_
    change d ∈ (pderiv 0 (pderiv 0 (slope P))).support at hd
    have ht : d + Finsupp.single 0 1 + Finsupp.single 0 1 ∈ (slope P).support :=
      derivative_index (i := 0) (derivative_index (i := 0) hd)
    have h₀ := degreeOf_le_iff.mp hx _ ht
    have h₁ := degreeOf_le_iff.mp (slope_low hv).le _ ht
    simp at h₀ h₁
    omega
  refine le_trans ?_ (tip_ht P)
  unfold cnt
  rw [Finset.card_filter]
  apply degree_floor ha hf hn
  intro i
  split
  · rename_i hi
    exact (A i).contact_fixed ((A i).tip_dvd₃ hv
      ((pow_dvd_pow _ hi).trans (hh.vanish i))) hz
  · rw [pow_zero]
    exact one_dvd _
end Pressure
end Quartz72
end
end

/- QuartzGateFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Scheme
variable (p : Scheme) (P : Panel) (A : I → Frame) (q : I → ℕ) (S h : ℕ)
abbrev Grid := (box p.B p.w S h) × (p.Extra P q S)
def adjust (i : I) : p.Grid P q S h →ₗ[L] Panel :=
  ((box p.B p.w S h).subtype.comp (LinearMap.fst L _ _)) -
    (LinearMap.mulLeft L P).comp
      (((A i).multiplier₄ P p.B p.w S (p.need i) (q i)).comp
        ((LinearMap.proj i).comp (LinearMap.snd L _ _)))
def gate (i : I) : p.Grid P q S h →ₗ[L] Panel ⧸ curtain (p.need i) :=
  (trim _).comp ((A i).shift.toLinearMap.comp (p.adjust P A q S h i))
theorem gate_value (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x =
      trim (p.need i) ((A i).shift
        (x.1.val-P*(A i).multiplier₄ P p.B p.w S (p.need i) (q i) (x.2 i))) := rfl
variable {p P q A S h}
theorem gate_room (hp : p.regular) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (i : I) (x : p.Grid P q S h) :
    p.gate P A q S h i x ∈ hub p.B p.w (S+p.B) (p.need i) := by
  rw [gate_value]
  exact (A i).shift_room (Submodule.sub_mem _ (box_strip x.1.property)
    ((A i).multiplier₄_room hu hv hp.1 hp.2 (x.2 i))) _
def gridMap (hp : p.regular) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (A : I → Frame)
    (q : I → ℕ) (S h : ℕ) : p.Grid P q S h →ₗ[L] p.Report S :=
  LinearMap.pi fun i => (p.gate P A q S h i).codRestrict _ (gate_room hp hu hv i)
theorem gate_zero {hp : p.regular} {hu : jdeg P ≤ 4} {hv : degreeOf 1 P ≤ 1}
    {x : p.Grid P q S h} (hx : gridMap hp hu hv A q S h x = 0) (i : I) :
    p.gate P A q S h i x = 0 := congrArg Subtype.val (congrFun hx i)
theorem gate_test (hh : Exact A P q) {hp : p.regular} {hu : jdeg P ≤ 4}
    {hv : degreeOf 1 P ≤ 1} (f : p.Extra P q S)
    (hx : gridMap hp hu hv A q S h (0,f) = 0) : f = 0 := by
  funext i
  have he := gate_zero hx i
  rw [gate_value] at he
  apply (A i).multiplier₄_test (hh.vanish i) (hh.exactOrder i)
  simpa only [Submodule.coe_zero,zero_sub,map_neg,neg_eq_zero] using he
end Scheme
open Module
variable {P Q : Panel} {B w S h E : ℕ} {p : Scheme} {A : I → Frame} {q : I → ℕ}
instance (p : Scheme) (S : ℕ) : Module.Finite L (p.Report S) := by
  unfold Scheme.Report
  infer_instance
instance (P : Panel) (p : Scheme) (q : I → ℕ) (S : ℕ) : Module.Finite L (p.Extra P q S) := by
  unfold Scheme.Extra
  infer_instance
theorem fit_rank₄ (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hc : (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    (S-degreeOf 3 P)*layers (p.B-jdeg P) (p.w-degreeOf 1 P) (h-ht P) +
      finrank L (p.Report S) < S*layers p.B p.w h + finrank L (p.Extra P q S) := by
  rw [hu,hv,p.extra_rank]
  exact lt_of_le_of_lt (Nat.add_le_add_left (p.report_rank S) _) hc
theorem fit_grid₄ (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hh : Exact A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q : box p.B p.w S h, ∃ f : p.Extra P q S,
      Scheme.gridMap hp hu.le hv.le A q S h (Q,f) = 0 ∧ ¬P ∣ Q.val :=
  escape (B := p.B) (w := p.w) (S := S) (h := h)
    (M := p.Extra P q S) (N := p.Report S) (Scheme.gridMap hp hu.le hv.le A q S h) hn
    (Scheme.gate_test hh (hp := hp) (hu := hu.le) (hv := hv.le)) (fit_rank₄ hu hv hc)
theorem quartic_ht (hu : jdeg P = 4) : 4*d₀ ≤ ht P := by
  by_contra! he
  have hx : jdeg P ≤ 3 := by
    refine jdeg_le.mpr fun d hd => ?_
    have hm := height_index hd
    unfold grade at hm
    unfold d₀ at *
    omega
  omega
def trained₄ (A : I → Frame) (q : I → ℕ) (p : Scheme) (P Q : Panel) : Prop :=
  ∀ i, ∃ M : Panel, xVar^(p.need i) ∣ (A i).shift (Q-P*M)
theorem train₄ (hp : p.regular) (hn : P ≠ 0) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hh : Exact A P q)
    (hc : (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    ∃ Q ∈ box p.B p.w S h, ¬P ∣ Q ∧ trained₄ A q p P Q := by
  obtain ⟨Q,f,hf,hnd⟩ := fit_grid₄ hp hn hu hv hh hc
  refine ⟨Q,Q.property,hnd,fun i => ?_⟩
  have hz := Scheme.gate_zero (x := (Q,f)) (hp := hp) (hu := hu.le) (hv := hv.le) hf i
  rw [Scheme.gate_value,trim_zero] at hz
  exact ⟨(A i).multiplier₄ P p.B p.w S (p.need i) (q i) (f i),hz⟩
end Pressure
end Quartz72
end
end

/- QuartzReach -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P Q : Panel} {A : I → Frame} {q : I → ℕ} {p : Scheme} {B w h S E : ℕ}
  {f : K → Polynomial L} {Γ : Finset K}
theorem cancel_degree₄ (hu : jdeg P ≤ 4) (hj : jdeg Q ≤ B) (hw : degreeOf 1 Q ≤ w) :
    degreeOf 0 (cancel P Q w) ≤ B+3*w := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr fun d hd => ?_)
  have h₀ := (bias_degree (i := 0) (by decide) P).trans ((degree0 P).trans hu)
  have h₁ := (slope_deg P).trans (show jdeg P-1 ≤ 3 by omega)
  refine (term_degree h₀ h₁ w d _).trans ?_
  have hc := jdeg_le.mp hj d hd
  have he := degreeOf_le_iff.mp hw d hd
  simp [uVar,zVar,xVar,degreeOf_X]
  omega
def Scheme.credit (p : Scheme) (A : I → Frame) (F : Polynomial L) (z : L) : ℕ :=
  ∑ i, if (A i).hit F z then p.need i else 0
theorem trained₄.zero (ht : trained₄ A q p P Q)
    (ha : Function.Injective fun i => (A i).α)
    {F : Polynomial L} {z : L} (hf : F.natDegree ≤ d₀) (he : sample F z P = 0)
    (hx : Pressure.ht Q < p.credit A F z) : sample F z Q = 0 := by
  by_contra hn
  apply hx.not_ge
  apply degree_floor ha hf hn
  intro i
  split
  · rename_i hh
    obtain ⟨M,hM⟩ := ht i
    have hh' := (A i).contact_at hh hM
    rwa [map_sub,map_mul,he,zero_mul,sub_zero] at hh'
  · rw [pow_zero]; exact one_dvd _
theorem GridData.reach (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hh : Exact A P q) (hz : Solves f Γ P)
    (he : degreeOf 3 P ≤ E) (hp : p.regular) (hd : p.B+3*p.w ≤ 448)
    (ht : ∀ z ∈ Γ, h ≤ p.credit A (f z) (label z))
    (hc : (S-degreeOf 3 P)*layers (p.B-4) (p.w-1) (h-Pressure.ht P) + (S+p.B)*p.fullFee <
      S*layers p.B p.w h + (S-degreeOf 3 P-p.B)*p.subFee q) :
    let n := p.B+3*p.w
    let c := S+p.w*E+n
    10000*Γ.card ≤ 10000*n + 10000*c + 89000*(n-1)*c := by
  obtain ⟨Q,hQ,hnd,hq⟩ := train₄ hp hi.ne_zero hu hv hh hc
  have hne : Q ≠ 0 := fun hz => hnd (hz ▸ dvd_zero _)
  obtain ⟨h₀,h₁,hz',hx⟩ := box_caps hQ hne
  have he' := (cancel_seed P h₁).trans (Nat.add_le_add hz'.le (Nat.mul_le_mul_left _ he))
  have hn : 2 ≤ p.B+3*p.w := by have := hp.1; omega
  refine hg.values (Subset.refl _) (cancel_ne hi hv h₁ hnd) (cancel_low hv.le _ _)
    (cancel_degree₄ hu.le h₀ h₁) he' hn hd ?_
  intro z h
  exact cancel_zero h₁ (hz z h)
    (hq.zero hg.injective (hg.degree z h) (hz z h) (hx.trans_le (ht z h)))
end Pressure
end Quartz72
end
end

/- QuartzEdgeFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Frame
variable (A : Frame) {P : Panel} {d : Exp} {f : Polynomial L} {z : L}
theorem boundary_quartic (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hq : xVar^5 ∣ A.shift P) (hd : d ∈ (A.move P).support) (hx : d 2 = 0) :
    d 0 = 4 ∧ d 1 = 0 := by
  have hh := A.boundary_order₄ (n := 4) hu hv hq hd hx
  omega
theorem edge_ne₄ (hi : Irreducible P) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1)
    (hq : xVar^5 ∣ A.shift P) : A.edge P ≠ 0 := by
  obtain ⟨d,hd,hx⟩ := A.boundary hi hv
  have hb := A.boundary_quartic hu hv hq hd hx
  have hc : (A.edge P).coeff (d 3) = (A.move P).coeff d := by
    have hh : d ∈ A.layer P := mem_filter.mpr ⟨hd,hx⟩
    rw [edge,Polynomial.finsetSum_coeff,sum_eq_single_of_mem d hh,
      Polynomial.coeff_monomial_same]
    intro e he hne
    obtain ⟨he,hy⟩ := mem_filter.mp he
    have hg := A.boundary_quartic hu hv hq he hy
    apply Polynomial.coeff_monomial_of_ne
    intro heq
    apply hne
    ext i
    fin_cases i
    · exact hg.1.trans hb.1.symm
    · exact hg.2.trans hb.2.symm
    · exact hy.trans hx.symm
    · exact heq.symm
  intro hz
  rw [hz,Polynomial.coeff_zero] at hc
  exact mem_support_iff.mp hd hc.symm
theorem edge_eval₄ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1) (hq : xVar^5 ∣ A.shift P)
    (u v z : L) : eval ![u,v,0,z] (A.move P) = u^4 * (A.edge P).eval z := by
  rw [eval_eq',edge,layer,Polynomial.eval_finsetSum,mul_sum,Finset.sum_filter]
  refine sum_congr rfl fun d hd => ?_
  rw [Fin.prod_univ_four]
  by_cases hx : d 2 = 0
  · obtain ⟨h₀,h₁⟩ := A.boundary_quartic hu hv hq hd hx
    simp [h₀,h₁,hx,Polynomial.eval_monomial]
    ring
  · simp [hx,zero_pow hx]
theorem edge_miss₄ (hu : jdeg P ≤ 4) (hv : degreeOf 1 P = 1) (hq : xVar^5 ∣ A.shift P)
    (hf : sample f z P = 0) (hh : ¬A.hit f z) : (A.edge P).eval z = 0 := by
  have he := A.read_sample P f z
  rw [hf,Polynomial.eval_zero,reader,A.edge_eval₄ hu hv hq] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hh))
end Frame
end Pressure
end Quartz72
end
end

/- QuartzLossFour -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
theorem charge_select {ι β : Type} [Fintype ι] (Γ : Finset β)
    (q : ι → ℕ) (R : β → ι → Prop) [∀ z, DecidablePred (R z)] [∀ i, DecidablePred fun z => R z i]
    {m E : ℕ} (hb : ∀ i, (Γ.filter fun z => R z i).card ≤ if 5 ≤ q i then E else 0) :
    (m+1)*(Γ.filter fun z => m < (univ.filter (R z)).card).card ≤ (univ.filter fun i => 5 ≤ q i).card * E := by
  let S := Γ.filter fun z => m < (univ.filter (R z)).card
  calc
    _ = ∑ _ ∈ S, (m+1) := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ z ∈ S, (univ.filter (R z)).card :=
      sum_le_sum fun z hz => (mem_filter.mp hz).2
    _ ≤ ∑ z ∈ Γ, (univ.filter (R z)).card :=
      sum_le_sum_of_subset (filter_subset ..)
    _ = ∑ i, (Γ.filter fun z => R z i).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ ∑ i : ι, if 5 ≤ q i then E else 0 := sum_le_sum fun i _ => hb i
    _ = _ := by rw [← sum_filter,sum_const,smul_eq_mul]
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : K → Polynomial L}
    {Γ : Finset K} {E : ℕ}
variable {μ m u : ℕ}
def lost₄ (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) :=
  (univ.filter fun i => 5 ≤ q i ∧ ¬(A i).hit f z).card
def bad₄ (μ : ℕ) (A : I → Frame) (q : I → ℕ) (f : K → Polynomial L) (Γ : Finset K) :=
  Γ.filter fun z => μ < lost₄ A (f z) (label z) q
theorem bad₄_price (hh : Exact A P q) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) (he : degreeOf 3 P + 4 ≤ E)
    (hf : ∀ z ∈ Γ, sample (f z) (label z) P = 0) :
    (μ+1)*(bad₄ μ A q f Γ).card ≤ cnt q 5 * E := by
  let R (z : K) (i : I) := 5 ≤ q i ∧ ¬(A i).hit (f z) (label z)
  have hbound (i : I) : (Γ.filter fun z => R z i).card ≤ if 5 ≤ q i then E else 0 := by
    by_cases hq : 5 ≤ q i
    · rw [ite_eq_left hq]
      have hc := (pow_dvd_pow _ hq).trans (hh.vanish i)
      refine le_trans (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
        ((A i).edge_ne₄ hi hu hv hc) label.injective.injOn ?_)
        (((A i).edge_degree P).trans ((Nat.add_le_add_left hu _).trans he))
      intro z hz
      obtain ⟨hz,_,hm⟩ := mem_filter.mp hz
      exact (A i).edge_miss₄ hu hv hc (hf z hz) hm
    · simp [R,hq]
  exact charge_select Γ q R hbound
def boost (q : I → ℕ) (B w m u : ℕ) : Scheme :=
  ⟨B,w,fun i => m + if 5 ≤ q i then u else 0⟩
theorem gain_generic {ι : Type} [Fintype ι] (h : ι → Prop) [DecidablePred h] (q : ι → ℕ)
    (m u : ℕ) :
    m * (univ.filter h).card + u*(univ.filter fun i => 5 ≤ q i).card =
      (∑ i, if h i then m + if 5 ≤ q i then u else 0 else 0) +
        u*(univ.filter fun i => 5 ≤ q i ∧ ¬h i).card := by
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,mul_sum,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : h i <;> by_cases hq : 5 ≤ q i <;> simp [hi,hq]
theorem gain_arith {x y z a b c : ℕ} (hh : x+y = z+a) (he : b ≤ x) (hc : a ≤ c)
    (hd : a ≤ y) : b + (y-c) ≤ z := by omega
theorem gain_abstract {ι : Type} [Fintype ι] (h : ι → Prop) [DecidablePred h] (q : ι → ℕ)
    (hs : target ≤ (univ.filter h).card)
    (hl : (univ.filter fun i => 5 ≤ q i ∧ ¬h i).card ≤ μ) (m u : ℕ) :
    m*target + u*((univ.filter fun i => 5 ≤ q i).card-μ) ≤
      (∑ i, if h i then m + if 5 ≤ q i then u else 0 else 0) := by
  have hh := gain_generic h q m u
  have he := Nat.mul_le_mul_left m hs
  have hc := Nat.mul_le_mul_left u hl
  rw [Nat.mul_sub]
  have hd := Nat.mul_le_mul_left u
    (card_le_card (show (univ.filter fun i => 5 ≤ q i ∧ ¬h i) ⊆
      (univ.filter fun i => 5 ≤ q i) from
      fun _ hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩))
  exact gain_arith hh he hc hd
theorem gain_floor {f : Polynomial L} {z : L} (hs : target ≤ score A f z)
    (hl : lost₄ A f z q ≤ μ) (B w m u : ℕ) :
    m*target + u*(cnt q 5-μ) ≤ (boost q B w m u).credit A f z :=
  gain_abstract (fun i => (A i).hit f z) q hs hl _ _
end Pressure
end Quartz72
end
end

/- QuartzTipFive -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : Polynomial L} {z : L} {μ : ℕ}
theorem Frame.tip_dvd₅ (A : Frame) (hv : degreeOf 1 P ≤ 1) (hq : xVar^5 ∣ A.shift P) :
    xVar^2 ∣ A.shift (tip P) := by
  have hh := divide_partial (i := 1) (by decide) hq
  rw [shift_slope] at hh
  have hu := divide_partial (i := 0) (by decide) (divide_x (n := 4) hh)
  rw [shift_shape,flat hv,map_zero,add_zero] at hu
  have ht := divide_partial (i := 0) (by decide) (divide_x (n := 3) hu)
  have hm : pderiv 1 (pderiv 0 (pderiv 1 P)) = 0 :=
    pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero
      ((degreeOf_pderiv_le ..).trans (slope_low hv).le))
  rw [shift_shape,hm,map_zero,add_zero] at ht
  exact divide_x ht
def strength₄ (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) (i : I) :=
  if (A i).hit f z then (if 3 ≤ q i then 1 else 0) + (if 5 ≤ q i then 1 else 0) else 0
theorem strength₄_generic {ι : Type} [Fintype ι] (q : ι → ℕ) (h : ι → Prop)
    [DecidablePred h] :
    (univ.filter fun i => 3 ≤ q i).card + (univ.filter fun i => 5 ≤ q i).card +
    (univ.filter h).card ≤
    (∑ i, if h i then (if 3 ≤ q i then 1 else 0) + (if 5 ≤ q i then 1 else 0) else 0) +
    Fintype.card ι + (univ.filter fun i => 5 ≤ q i ∧ ¬h i).card := by
  have ht : Fintype.card ι = (∑ _ : ι, 1 : ℕ) := by rw [sum_const,card_univ,smul_eq_mul,mul_one]
  rw [Finset.card_filter,Finset.card_filter,Finset.card_filter,Finset.card_filter,ht,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : h i <;>
    simp only [hi,not_true_eq_false,not_false_eq_true,and_false,and_true,↓reduceIte] <;>
    split_ifs <;> omega
theorem strength₄_sum (A : I → Frame) (f : Polynomial L) (z : L) (q : I → ℕ) :
    cnt q 3 + cnt q 5 + score A f z ≤ (∑ i, strength₄ A f z q i) + sites + lost₄ A f z q := by
  have he := strength₄_generic q (fun i => (A i).hit f z)
  rw [IRSProfile.card_index] at he
  exact he
theorem tip_cap₅ (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hf : f.natDegree ≤ d₀) (hn : sample f z (tip P) ≠ 0)
    (hv : degreeOf 1 P ≤ 1) (hs : target ≤ score A f z) (hl : lost₄ A f z q ≤ μ) :
    cnt q 3 + cnt q 5 ≤ 214900 + μ + (ht P - 4*d₀) := by
  have hu : ∑ i, strength₄ A f z q i ≤ ht (tip P) := by
    apply degree_floor ha hf hn
    intro i
    by_cases hi : (A i).hit f z
    · refine (A i).contact_at hi ?_
      rw [strength₄,ite_eq_left hi]
      by_cases h₄ : 5 ≤ q i
      · rw [ite_eq_left (show 3 ≤ q i by omega),ite_eq_left h₄]
        exact (A i).tip_dvd₅ hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
      · rw [ite_eq_right h₄,add_zero]
        split
        · rename_i h₂
          exact (A i).tip_dvd₃ hv ((pow_dvd_pow _ h₂).trans (hh.vanish i))
        · rw [pow_zero]; exact one_dvd _
    · rw [strength₄,ite_eq_right hi,pow_zero]; exact one_dvd _
  have he := strength₄_sum A f z q
  have hm := hu.trans (tip_ht P)
  unfold d₀ sites target at *
  omega
end Pressure
end Quartz72
end
end

/- QuartzCrown -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
def crown (P : Panel) := pderiv 0 (tip P)
variable {P : Panel}
theorem crown_fixed (hu : jdeg P ≤ 4) : jdeg (crown P) = 0 := by
  have ht := tip_deg P
  exact Nat.eq_zero_of_le_zero ((jdeg_partial 0 (.inl rfl) (tip P)).trans (by omega))
theorem crown_ht (P : Panel) : ht (crown P) ≤ ht P - 4*d₀ := by
  have ht := tip_ht P
  exact (ht_partial 0 (.inl rfl) (tip P)).trans (by unfold d₀ at *; omega)
theorem crown_ne (hb : degreeOf 0 (slope P) = 3) : crown P ≠ 0 := by
  have hh : ∃ d ∈ (slope P).support, d 0 = 3 := by
    by_contra! hn
    have hc : degreeOf 0 (slope P) ≤ 2 := by
      refine degreeOf_le_iff.mpr fun d hd => ?_
      have he := hn d hd
      have hz := le_degreeOf_of_mem_support 0 hd
      omega
    omega
  obtain ⟨d,hd,h₀⟩ := hh
  let e := vector 0 (d 1) (d 2) (d 3)
  have he : e + Finsupp.single 0 1 + Finsupp.single 0 1 + Finsupp.single 0 1 = d := by
    ext i
    fin_cases i <;> simp [e,h₀]
  have h₂ : (2 : L) ≠ 0 := by
    change ((2 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  have h₃ : (3 : L) ≠ 0 := by
    change ((3 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  intro hz
  have hc : (pderiv 0 (pderiv 0 (pderiv 0 (slope P)))).coeff e = 0 := by
    change (crown P).coeff e = 0
    rw [hz]; rfl
  rw [coeff_pderiv,coeff_pderiv,coeff_pderiv,he] at hc
  have hh : e 0 = 0 := rfl
  norm_num [hh] at hc
  exact mem_support_iff.mp hd ((hc.resolve_right h₂).resolve_right h₃)
namespace Frame
variable (A : Frame)
theorem shift₄ {P : Panel} (hv : pderiv 1 (pderiv 1 P) = 0) :
    pderiv 0 (pderiv 0 (pderiv 0 (pderiv 0 (A.shift P)))) =
      xVar^4 * A.shift (pderiv 0 (pderiv 0 (pderiv 0 (pderiv 0 P)))) +
      4*xVar^3 * A.shift (pderiv 0 (pderiv 0 (pderiv 0 (pderiv 1 P)))) := by
  have hx : pderiv 0 xVar = 0 := by simp [xVar,pderiv_X]
  have hh : pderiv 0 (3 : Panel) = 0 := by
    have hc : (MvPolynomial.C (3:L) : Panel) = 3 := map_ofNat _ _
    rw [← hc,pderiv_C]
  rw [A.shift₃ hv,map_add,pderiv_mul,pderiv_pow,hx,pderiv_mul,pderiv_mul,pderiv_pow,hx,hh,
    shift_shape,shift_shape,pderiv_comm 1 0 (pderiv 0 (pderiv 0 P)),
    pderiv_comm 1 0 (pderiv 0 P),pderiv_comm 1 0 P,
    pderiv_comm 1 0 (pderiv 0 (pderiv 1 P)),pderiv_comm 1 0 (pderiv 1 P),hv,
    map_zero,map_zero,map_zero]
  ring
theorem crown_dvd (hv : degreeOf 1 P ≤ 1) (hq : xVar^4 ∣ A.shift P) :
    xVar^1 ∣ A.shift (crown P) := by
  have hh := divide_partial (i := 0) (by decide) (divide_partial (i := 0) (by decide)
    (divide_partial (i := 0) (by decide) (divide_partial (i := 0) (by decide) hq)))
  rw [A.shift₄ (flat hv)] at hh
  have hu := (dvd_add_right (dvd_mul_right _ _)).mp hh
  rw [mul_comm (4 : Panel),mul_assoc] at hu
  have hc : (4 : L) ≠ 0 := by
    change ((4 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  refine divide_constant _ hc ?_
  rw [show (MvPolynomial.C (4:L) : Panel) = 4 from map_ofNat _ _]
  exact divide_cancel (m := 3) hu
end Frame
theorem crown_cap {A : I → Frame} {q : I → ℕ} {f : Polynomial L} {z : L}
    (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hf : f.natDegree ≤ d₀) (hn : sample f z (crown P) ≠ 0)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) :
    cnt q 4 ≤ ht P - 4*d₀ := by
  refine le_trans ?_ (crown_ht P)
  unfold cnt
  rw [Finset.card_filter]
  apply degree_floor ha hf hn
  intro i
  split
  · rename_i hi
    exact (A i).contact_fixed ((A i).crown_dvd hv
      ((pow_dvd_pow _ hi).trans (hh.vanish i))) (crown_fixed hu)
  · rw [pow_zero]
    exact one_dvd _
end Pressure
end Quartz72
end
end

/- QuartzAxisTri -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P : Panel} {A : Frame}
theorem sample_affine (hu : degreeOf 0 P ≤ 1) (hv : degreeOf 1 P = 0)
    (f : Polynomial L) (z : L) :
    sample f z P = sample 0 z P + f * sample 0 z (pderiv 0 P) := by
  rw [P.as_sum,map_sum,map_sum,map_sum,map_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have h₀ := (le_degreeOf_of_mem_support 0 hd).trans hu
  have h₁ := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 hd).trans hv.le)
  rw [pderiv_monomial,sample,sample,insert_monomial,insert_monomial,insert_monomial]
  rcases show d 0 = 0 ∨ d 0 = 1 by omega with e|e <;> simp [e,h₁]
  ring
theorem tip_low (hv : degreeOf 1 P ≤ 1) : degreeOf 1 (tip P) = 0 :=
  Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le ..).trans
    ((degreeOf_pderiv_le ..).trans (slope_low hv).le))
theorem tip_affine (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (f : Polynomial L) (z : L) :
    sample f z (tip P) = sample 0 z (tip P) + f * sample 0 z (crown P) :=
  sample_affine ((degree0 _).trans ((tip_deg P).trans (by omega))) (tip_low hv) _ _
def triangleRow (P : Panel) (u : L → Polynomial L) (a b c : L) : Polynomial L :=
  Polynomial.C (b-c) * (sample (u a) a (tip P) * sample 0 b (crown P) * sample 0 c (crown P))
def triangle (P : Panel) (a b c : L) : Polynomial L :=
  triangleRow P 0 a b c + triangleRow P 0 b c a + triangleRow P 0 c a b
theorem triangle_change (A : Frame) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (a b c : L) :
    triangle P a b c = triangleRow P (Polynomial.C ∘ A.c) a b c +
      triangleRow P (Polynomial.C ∘ A.c) b c a + triangleRow P (Polynomial.C ∘ A.c) c a b := by
  simp only [triangle,triangleRow,Function.comp_apply,Pi.zero_apply ]
  rw [tip_affine hu hv (Polynomial.C _),tip_affine hu hv (Polynomial.C _),
    tip_affine hu hv (Polynomial.C _)]
  simp only [Frame.c,map_sub,map_add,map_mul]
  ring
theorem triangle_row_degree (P : Panel) (a b c : L) :
    (triangleRow P 0 a b c).natDegree ≤ d₀+3*(ht P-4*d₀) := by
  refine (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
  refine (Nat.add_le_add (Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add (sample_degree (f := 0) (by simp) a _) (sample_degree (f := 0) (by simp) b _)))
    (sample_degree (f := 0) (by simp) c _)).trans ?_
  have hc := crown_ht P
  have ht := tip_ht P
  unfold d₀ at *
  omega
theorem triangle_degree (P : Panel) (a b c : L) :
    (triangle P a b c).natDegree ≤ d₀+3*(ht P-4*d₀) :=
  Polynomial.natDegree_add_le_of_degree_le
    (Polynomial.natDegree_add_le_of_degree_le (triangle_row_degree ..)
      (triangle_row_degree ..)) (triangle_row_degree ..)
end Pressure
end Quartz72
end
end

/- QuartzAxisCount -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
variable {P : Panel} {A : I → Frame} {q : I → ℕ}
def tripleOrder (n : ℕ) := ((if 3 ≤ n then 1 else 0) + (if 5 ≤ n then 1 else 0)) +
  (if 4 ≤ n then 1 else 0) + (if 4 ≤ n then 1 else 0)
theorem Frame.triangle_local (A : Frame) {n : ℕ} (hq : xVar^n ∣ A.shift P)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (a b c : L) :
    (Polynomial.X - Polynomial.C A.α)^(tripleOrder n) ∣
      triangleRow P (Polynomial.C ∘ A.c) a b c := by
  have h₁ : xVar^((if 3 ≤ n then 1 else 0) + (if 5 ≤ n then 1 else 0)) ∣ A.shift (tip P) := by
    by_cases hh : 5 ≤ n
    · rw [ite_eq_left (show 3 ≤ n by omega),ite_eq_left hh]
      exact A.tip_dvd₅ hv ((pow_dvd_pow _ hh).trans hq)
    rw [ite_eq_right hh,add_zero]
    split
    · rename_i ht
      exact A.tip_dvd₃ hv ((pow_dvd_pow _ ht).trans hq)
    · rw [pow_zero]; exact one_dvd _
  have h₂ : xVar^(if 4 ≤ n then 1 else 0) ∣ A.shift (crown P) := by
    split
    · rename_i ht
      exact A.crown_dvd hv ((pow_dvd_pow _ ht).trans hq)
    · rw [pow_zero]; exact one_dvd _
  rw [tripleOrder,pow_add,pow_add]
  refine dvd_mul_of_dvd_right (mul_dvd_mul (mul_dvd_mul ?_ ?_) ?_) _
  · exact A.contact_at Polynomial.eval_C h₁
  · exact A.contact_fixed h₂ (crown_fixed hu)
  · exact A.contact_fixed h₂ (crown_fixed hu)
theorem triangle_sum (q : I → ℕ) :
    ∑ i, tripleOrder (q i) = cnt q 3 + cnt q 5 + cnt q 4 + cnt q 4 := by
  unfold tripleOrder cnt
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
  simp only [Finset.card_filter]
theorem divisibility_bound {R : Polynomial L} (ha : Function.Injective fun i => (A i).α)
    (hn : R ≠ 0) (m : I → ℕ)
    (hm : ∀ i, (Polynomial.X - Polynomial.C (A i).α)^(m i) ∣ R) :
    ∑ i, m i ≤ R.natDegree := by
  let b (i : I) := (Polynomial.X - Polynomial.C (A i).α)^m i
  have hd : (∏ i, b i) ∣ R :=
    Fintype.prod_dvd_of_coprime (fun i j hij =>
      (Polynomial.pairwise_coprime_X_sub_C ha hij).pow) hm
  have hd' := Polynomial.natDegree_le_of_dvd hd hn
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C _).pow _)] at hd'
  simpa only [b,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using hd'
theorem triangle_bound (hh : Exact A P q) (ha : Function.Injective fun i => (A i).α)
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) {a b c : L}
    (hn : triangle P a b c ≠ 0) :
    cnt q 3 + cnt q 5 + cnt q 4 + cnt q 4 ≤ d₀+3*(ht P-4*d₀) := by
  rw [← triangle_sum]
  refine (divisibility_bound ha hn _ ?_).trans (triangle_degree ..)
  intro i
  rw [triangle_change (A i) hu hv]
  have ht := (A i).triangle_local (hh.vanish i) hu hv
  exact dvd_add (dvd_add (ht ..) (ht ..)) (ht ..)
end Pressure
end Quartz72
end
end

/- QuartzWideNumbers -/
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Wide
def depth : ℕ := 75*target
theorem area_large : area 100 24 75 = 53650 := by decide +kernel
theorem area₂ : area 96 23 73 = 49000 := by decide +kernel
theorem area₃ : area 96 23 72 = 47524 := by decide +kernel
theorem area₄ : area 96 23 71 = 46072 := by decide +kernel
theorem area₅ : area 96 23 70 = 44644 := by decide +kernel
theorem depth_large : layers 100 24 depth = 13510065175 := by decide +kernel
theorem depth_small : layers 96 23 (depth-4*d₀) = 11985737612 := by decide +kernel
theorem cols_small : cols 96 23 = 2052 := by decide +kernel
end Wide
end Pressure
end Quartz72
end
end

/- QuartzWideShape -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Wide
def plan : Scheme := ⟨100,24,fun _ => 75⟩
theorem slide {B w L x : ℕ} (h : x + d₀*B ≤ L) :
    layers B w (L-x) + cols B w*x = layers B w L := by
  rw [layers,layers,cols,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [← Nat.left_distrib]
  have hu : i ≤ B := Nat.le_of_lt_succ (mem_range.mp hi)
  have hd := Nat.mul_le_mul_left d₀ hu
  exact congrArg (fun r => (min i w + 1)*r) (by omega : L-x-d₀*i+x = L-d₀*i)
theorem depth_linear {x : ℕ} (hx : x ≤ 267200) :
    layers 96 23 (depth-(4*d₀+x)) + 2052*x ≤ 11985737612 + 16200 ∧
    layers 96 23 (depth-(4*d₀+x)) ≤ 11985737612 := by
  constructor
  · rw [← depth_small, ← cols_small, ← Nat.sub_sub]
    rw [layers, layers, cols, sum_mul, ← sum_add_distrib]
    have hsum : ∑ i ∈ range (96+1), (min i 23 + 1) * (depth - 4*d₀ - x - d₀*i + x) ≤
        ∑ i ∈ range (96+1), ((min i 23 + 1) * (depth - 4*d₀ - d₀*i) + if i = 96 then 16200 else 0) := by
      refine sum_le_sum fun i hi => ?_
      have hu : i ≤ 96 := Nat.le_of_lt_succ (mem_range.mp hi)
      unfold depth target d₀ at *
      split_ifs with h96
      · subst h96; simp only [min_eq_right (by decide : 23 ≤ 96)]; omega
      · have hi95 : i ≤ 95 := by omega
        have hm : 131071 * i + x ≤ 13373625 - 4 * 131071 := by omega
        have heq : 13373625 - 4 * 131071 - x - 131071 * i + x = 13373625 - 4 * 131071 - 131071 * i := by omega
        rw [heq, add_zero]
    have hsum2 : ∑ i ∈ range (96+1), ((min i 23 + 1) * (depth - 4*d₀ - d₀*i) + if i = 96 then 16200 else 0) =
        (∑ i ∈ range (96+1), (min i 23 + 1) * (depth - 4*d₀ - d₀*i)) + 16200 := by
      rw [sum_add_distrib, sum_ite_eq', if_pos (mem_range.mpr (by decide))]
    calc _ = ∑ i ∈ range (96+1), (min i 23 + 1) * (depth - 4*d₀ - x - d₀*i + x) := by
            refine sum_congr rfl fun i _ => by rw [← Nat.left_distrib]
      _ ≤ _ := hsum
      _ = _ := hsum2
  · rw [← depth_small]
    exact layers_mono (by omega)
end Wide
end Pressure
end Quartz72
end
end

/- QuartzAxisLayer -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
variable {B w L₀ e x y H : ℕ}
theorem linear (h : d₀*B ≤ L₀) :
    layers B w L₀ + d₀*weights B w = cols B w * L₀ := by
  rw [layers,cols,weights,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hi' := (Nat.mul_le_mul_left d₀ (show i ≤ B from
    Nat.le_of_lt_succ (mem_range.mp hi))).trans h
  rw [← Nat.mul_assoc d₀, Nat.mul_comm (d₀*i),← Nat.left_distrib,Nat.sub_add_cancel hi']
theorem strip (h : d₀*B ≤ L₀) (he : e ≤ d₀) :
    layers B w (L₀-e) + cols B w*e ≤ layers B w L₀ + (w+1)*e := by
  cases B with
  | zero =>
    simp only [layers,cols,zero_add,sum_range_one,min_eq_left (Nat.zero_le _),Nat.mul_zero,
      Nat.sub_zero,Nat.one_mul]
    exact Nat.add_le_add (Nat.sub_le ..) (Nat.le_mul_of_pos_left e (Nat.succ_pos _))
  | succ B =>
    have hs := Wide.slide (w := w) (B := B) (x := e) (L := L₀)
      (by rw [Nat.mul_succ] at h; omega)
    have hb := Nat.mul_le_mul_right e (Nat.add_le_add_right (min_le_right (B+1) w) 1)
    have hl := Nat.mul_le_mul_left (min (B+1) w + 1)
      (Nat.sub_le_sub_right (Nat.sub_le L₀ e) (d₀*(B+1)))
    unfold layers cols at *
    rw [sum_range_succ _ (B+1),sum_range_succ _ (B+1),sum_range_succ _ (B+1),Nat.add_mul _ _ e]
    omega
theorem cut (hb : 4 ≤ B) (hw : 1 ≤ w) (hd : d₀*B+x ≤ L₀) (hy : y ≤ d₀)
    (hh : 4*d₀+x+y ≤ H) :
    layers (B-4) (w-1) (L₀-H) + d₀*weights (B-4) (w-1) +
        cols (B-4) (w-1)*(4*d₀+x+y) ≤ cols (B-4) (w-1)*L₀ + w*y := by
  have hh' : 4*d₀+x ≤ L₀ := by unfold d₀ at *; omega
  have hd' : d₀*(B-4) ≤ L₀-(4*d₀+x) := by
    rw [Nat.mul_sub]
    unfold d₀ at *
    omega
  have h₁ := strip (w := w-1) hd' hy
  have h₂ := linear (w := w-1) hd'
  have h₃ : layers (B-4) (w-1) (L₀-H) ≤ layers (B-4) (w-1) (L₀-(4*d₀+x)-y) := by
    rw [Nat.sub_sub]
    exact layers_mono (Nat.sub_le_sub_left hh _)
  have he : cols (B-4) (w-1)*(L₀-(4*d₀+x)) + cols (B-4) (w-1)*(4*d₀+x) =
      cols (B-4) (w-1)*L₀ := by rw [← Nat.left_distrib,Nat.sub_add_cancel hh']
  rw [Nat.sub_add_cancel hw] at h₁
  rw [Nat.mul_add _ _ y]
  omega
end Axis
end Pressure
end Quartz72
end
end
end UnitRevisedNorth065
