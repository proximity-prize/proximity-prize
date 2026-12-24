-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart126

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
theorem depth_base (hd : depth (height 1) 1 F) : base F = 0 := by
  rw [F.as_sum,map_sum]
  apply sum_eq_zero
  intro e he
  have hx := hd e he
  rw [ht,one_mul] at hx
  rcases (show e 0 ≠ 0 ∨ e 3 ≠ 0 ∨ e 4 ≠ 0 from by omega) with hv|hv|hv <;>
    simp [term,base,zero_pow hv]
theorem depth_pd {j : Fin 5} (hj : height 1 j = 1)
    (hd : depth (height 1) 2 F) : depth (height 1) 1 (pderiv j F) := by
  intro e he
  have hx : e + Finsupp.single j 1 ∈ F.support := by
    rw [MvPolynomial.mem_support_iff]
    exact left_ne_zero_of_mul (by rw [←coeff_pderiv]; exact MvPolynomial.mem_support_iff.mp he)
  have hh := hd _ hx
  rw [map_add,Finsupp.weight_single,one_smul,hj] at hh
  omega
theorem center_pd {j : Fin 5} (hj : j=3 ∨ j=4) (u : Words) (i : I) (F : Form) :
    pderiv j (center u i F) = center u i (pderiv j F) := by
  have hc (k : Fin 5) : pderiv j (center u i (MvPolynomial.X k)) = center u i (pderiv j (MvPolynomial.X k)) := by
    rcases hj with rfl|rfl <;> fin_cases k <;> simp [center,rise,rise',pderiv_X]
  induction F using MvPolynomial.induction_on with
  | C a => simp [center]
  | add U V hu hv => rw [map_add,map_add,hu,hv,map_add,map_add]
  | mul_X U k hu => rw [map_mul,pderiv_mul,hu,hc,pderiv_mul,map_add,map_mul,map_mul]
theorem shallow (h : Reduced P Q R) :
    ∃ e ∈ (center u i (row P Q R)).support, Finsupp.weight (height 1) e ≤ 1 := by
  by_contra! hn
  have hd : depth (height 1) 2 (center u i (row P Q R)) := hn
  have hi : defect u P Q R i = 0 := by
    have hv := depth_base (F:=center u i (row P Q R)) (fun e he =>
      (show 1 ≤ 2 by decide).trans (hd e he))
    rw [row,map_sub,map_add,map_mul,map_mul,map_sub,map_add,map_mul,map_mul,
      base_on,base_on,base_on] at hv
    simpa [defect,base,center,rise,rise',feed,feed'] using hv
  have hy := depth_base (depth_pd (j:=3) rfl hd)
  have hw := depth_base (depth_pd (j:=4) rfl hd)
  rw [center_pd (.inl rfl),row_y,base_on] at hy
  rw [center_pd (.inr rfl),row_w,base_on] at hw
  have hr := ((h.prim.site (P1.node i)).resolve_left (not_not.mpr hy)).resolve_left
    (not_not.mpr hw)
  rw [defect,hy,hw,zero_mul,zero_mul,add_zero,zero_sub,neg_eq_zero] at hi
  exact hr hi
theorem local_inj (h : Reduced P Q R)
    (hg : G ∈ box 1 6 5 H)
    (hd : depth (height 1) 7 (center u i (row P Q R) * G)) : G = 0 := by
  obtain ⟨e,he,hw⟩ := shallow (u:=u) (i:=i) h
  have ho := depth_cancel (m:=6) he hw hd
  by_contra hn
  obtain ⟨x,hx⟩ := support_nonempty.mpr hn
  have hl := ho x hx
  rw [ht] at hl
  exact (not_lt_of_ge hl) (((mem_restrictSupport_iff K).mp hg hx).1)
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
instance slotType : Fintype ↥(slots d n B H) := Fintype.ofEquiv _ (listing d n B H).symm
abbrev DataSet (r : ℕ) := ↥(Source r) × (I → ↥(Refund r))
abbrev Layer (r : ℕ) := ↥(slots 1 7 6 (budget r)) → K
abbrev Receipts (r : ℕ) := I → Layer r
theorem layer_size (r : ℕ) : finrank K (Layer r) = localCost r := by
  rw [finrank_pi]
  exact (finrank_eq_card_basis (basisRestrictSupport K (slots 1 7 6 (budget r)))).symm.trans
    (size 1 7 6 _)
theorem room (hl : 1 ≤ r) (hr : r ≤ 16) :
    finrank K (Receipts r) + finrank K (Expense r) < finrank K (DataSet r) := by
  have many (M : Type) [AddCommGroup M] [Module K M] [Module.Finite K M] :
      finrank K (I → M) = 262144 * finrank K M := by
    rw [finrank_pi_fintype,sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
  rw [finrank_prod,many (Layer r),many ↥(Refund r)]
  simp only [layer_size,Expense,Refund,Source,size]
  exact amount hl hr
def demandAt (u : Words) (L : Form) (r : ℕ) (i : I) : DataSet r →ₗ[K] Form where
  toFun x := center u i x.1.val - center u i L * (x.2 i).val
  map_add' x y := by simp [mul_add];abel
  map_smul' c x := by simp [center_smul,smul_sub]
def coefficients (r : ℕ) : Form →ₗ[K] Layer r where
  toFun F e := F.coeff e.val
  map_add' F G := by funext e;exact map_add (coeffAddMonoidHom e.val) F G
  map_smul' c F := by funext e;exact coeff_smul _ _ _
def impose (u : Words) (L : Form) (r : ℕ) : DataSet r →ₗ[K] Receipts r :=
  LinearMap.pi fun i => (coefficients r).comp (demandAt u L r i)
def globalPart (r : ℕ) : DataSet r →ₗ[K] Form :=
  (Source r).subtype.comp (LinearMap.fst _ _ _)
theorem local_depth (hr : weightedTotalDegree joint L = r) (hle : r ≤ 16)
    {x : DataSet r} (hx : x ∈ LinearMap.ker (impose u L r)) (i : I) :
    depth (height 1) 7 (demandAt u L r i x) := by
  have h : r ≤ budget r := by unfold budget;omega
  have htot : ∀ e ∈ (demandAt u L r i x).support, Finsupp.weight joint e ≤ budget r := by
    have hf := ((in_box (by decide : 0 < tally)).mp x.1.property).2.2
    have hg := ((in_box (by decide : 0 < 6)).mp (x.2 i).property).2.2
    have hc : WeightCap joint r L := cap_iff.mpr hr.le
    exact (center_cost hf u i).sub (((center_cost hc u i).mul hg).mono (by omega))
  intro e he
  by_contra! hn'
  rw [ht,one_mul] at hn'
  have hh := htot e he
  rw [both] at hh
  have hs : e ∈ slots 1 7 6 (budget r) := ⟨by omega,by omega,hh⟩
  have hz := LinearMap.mem_ker.mp hx
  exact MvPolynomial.mem_support_iff.mp he (congrFun (congrFun hz i) ⟨e,hs⟩)
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
def repeats (u : Words) (L F : Form) := ∀ i : I, ∃ G : Form,
  depth (height 1) 7 (center u i F - center u i L * G)
theorem unique_global (h : Reduced P Q R) (hr : weightedTotalDegree joint (row P Q R) = r)
    (x : DataSet r) (hx : x ∈ LinearMap.ker (impose u (row P Q R) r))
    (hz : globalPart r x = 0) : x = 0 := by
  have h₀ : x.1.val = 0 := hz
  refine Prod.ext (Subtype.ext h₀) (funext fun i => Subtype.ext ?_)
  have hd := local_depth hr (hr ▸ joint_le h) hx i
  change depth _ _ (center u i x.1.val - _ * (x.2 i).val) at hd
  rw [h₀,map_zero,zero_sub] at hd
  exact local_inj (u:=u) (i:=i) h (x.2 i).property
    (fun e he => hd e (by rwa [support_neg]))
theorem interpolate (u : Words) (h : Reduced P Q R) (hl : 21905 ≤ widthPair P Q) :
    ∃ F ∈ Source (weightedTotalDegree joint (row P Q R)),
      ¬ (row P Q R ∣ F) ∧ repeats u (row P Q R) F := by
  let r := weightedTotalDegree joint (row P Q R)
  have hp := joint_pos h.lp Q R
  have hh := joint_le h
  obtain ⟨x,hx,hn⟩ := select (impose u (row P Q R) r) (globalPart r)
    (unique_global h rfl) (room hp hh) (row P Q R)
  refine ⟨x.1.val,x.1.property,?_,fun i => ⟨(x.2 i).val,local_depth rfl hh hx i⟩⟩
  rintro ⟨G,he⟩
  exact hn ⟨⟨G,divide h hl rfl x.1.property he⟩,he.symm⟩
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
def place (u : Words) (f : Decoders) (z : K) (i : I) : Form →+* Polynomial K :=
  eval₂Hom Polynomial.C ![Polynomial.X-Polynomial.C (P1.node i), Polynomial.C z,
    Polynomial.C (σ z), f z-Polynomial.C (u 0 i + z*u 1 i),
    primeMap f z-Polynomial.C (σ (u 0 i+z*u 1 i))]
theorem place_center (u : Words) (f : Decoders) (z : K) (i : I) (F : Form) :
    place u f z i (center u i F) = run f z F := by
  suffices (place u f z i).comp (center u i) = run f z from DFunLike.congr_fun this F
  apply MvPolynomial.ringHom_ext
  · intro c; simp [place,center,run]
  · intro j
    fin_cases j <;> simp [place,center,run,rise,rise']
abbrev van (i : I) := Polynomial.X-Polynomial.C (P1.node i)
theorem at_hit (hi : i ∈ zeros u f z) :
    van i ∣ f z-Polynomial.C (u 0 i + z*u 1 i) ∧
    van i ∣ primeMap f z-Polynomial.C (σ (u 0 i+z*u 1 i)) := by
  have hx : Polynomial.eval (P1.node i) (f z) = u 0 i + z*u 1 i :=
    sub_eq_zero.mp (mem_filter.mp hi).2
  constructor <;> apply Polynomial.dvd_iff_isRoot.mpr <;>
    rw [Polynomial.IsRoot,Polynomial.eval_sub,Polynomial.eval_C]
  · rw [hx,sub_self]
  · rw [primeMap,Soft.Twist.conjugate,hx]
    exact sub_self _
theorem multiple {F : Form} (hi : i ∈ zeros u f z) (hd : depth (height 1) 7 F) :
    van i^7 ∣ place u f z i F := by
  obtain ⟨hy,hw⟩ := at_hit hi
  rw [F.as_sum,map_sum]
  apply dvd_sum
  intro e he
  have hb := hd e he
  rw [ht,one_mul] at hb
  refine (pow_dvd_pow (van i) hb).trans ?_
  rw [pow_add,pow_add,term]
  simp only [place,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X']
  exact dvd_mul_of_dvd_right (mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (mul_dvd_mul (pow_dvd_pow_of_dvd hy _) (pow_dvd_pow_of_dvd hw _)) _) _)) _
theorem repeated (hi : i ∈ zeros u f z) (hl : run f z L = 0) (ht : repeats u L F) :
    van i^7 ∣ run f z F := by
  obtain ⟨G,hg⟩ := ht i
  have hh := multiple hi hg
  rw [map_sub,map_mul,place_center,place_center,hl,zero_mul,sub_zero] at hh
  exact hh
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
def stem (e : Powers) (a : K) : Series :=
  C (Polynomial.C a * Polynomial.X^e 0) *
    (MvPolynomial.X (some 0)^e 1 * (MvPolynomial.X (some 1)^e 2 * MvPolynomial.X none^e 3))
def top (P R : Form3) : Series := pack R - pack P * MvPolynomial.X none
def clearTerm (P Q R : Form3) (e : Powers) (a : K) : Series :=
  stem e a * (pack Q ^ (9-e 4) * top P R ^ e 4)
def clearRow (P Q R : Form3) (F : Form) : Series :=
  ∑ e ∈ F.support, clearTerm P Q R e (F.coeff e)
theorem stem_cost (e : Powers) (a : K) : Limits (e 3) (e 1+e 2) (e 1+e 2) (stem e a) := by
  have h₀ : Limits 0 1 1 (MvPolynomial.X (some 0) : Series) :=
    (Limits.jet_var _).mono le_rfl le_rfl (by decide)
  have h₁ : Limits 0 1 1 (MvPolynomial.X (some 1) : Series) := Limits.jet_var (d:=1) 1
  have h₂ : Limits 1 0 0 (MvPolynomial.X none : Series) := Limits.label_var
  exact ((((h₀.pow (e 1)).mul ((h₁.pow (e 2)).mul (h₂.pow (e 3)))).mono
    (by simp) (by simp) (by simp))).scal _
theorem top_cost (h : WeightCap joint r (row P Q R)) :
    Limits 1 r r (top P R) := by
  obtain ⟨ha,_,hr⟩ := row_cost h
  have hy : Limits 1 0 0 (MvPolynomial.X none : Series) := Limits.label_var
  exact ((pack_limits hr).mono (by decide) le_rfl le_rfl).sub
    (((pack_limits ha).mul hy).mono le_rfl (by omega) (by omega))
theorem term_cost (h : WeightCap joint r (row P Q R)) (a : K)
    (he : e 3+e 4 ≤ 9) (hj : e 1+e 2+(e 3+e 4) ≤ budget r) (hr : r ≤ 16) (hl : 1 ≤ r) :
    Limits 9 180 180 (clearTerm P Q R e a) := by
  have hq := pack_limits (row_cost h).2.1
  have hcost := (stem_cost e a).mul ((hq.pow (9-e 4)).mul ((top_cost h).pow (e 4)))
  have hh : (9-e 4)*(r-1)+e 4*r = 9*(r-1)+e 4 := by
    have h₀ : e 4 * r = e 4 * (r-1) + e 4 := by
      conv_lhs => rhs; rw [← Nat.sub_add_cancel hl]
      simp [mul_add]
    rw [h₀,←add_assoc,←add_mul,Nat.sub_add_cancel (by omega)]
  unfold budget at hj
  exact hcost.mono (by simp;omega) (by omega) (by omega)
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {u : Words} {f : Decoders} {s : Finset K}
variable {a b d m n B H r : ℕ}
open Twin
variable {P Q R : Form3} {F G L : Form} {i : I}
open PairSeed (Series Axis jet)
open Soft.Twist (p σ primeMap)
variable {z : K} {e : Powers}
theorem stem_embed (e : Powers) (a : K) :
    monomial e a = embed (stem e a) * MvPolynomial.X 4 ^ e 4 := by
  rw [term]
  simp [stem,embed,mul_assoc]
theorem top_embed (P R : Form3) : embed (top P R) = up R - up P*MvPolynomial.X 3 := by
  rw [top,map_sub,map_mul,embed_pack,embed_pack]
  simp [embed]
theorem congr_term (P Q R : Form3) (a : K) (he : e 4 ≤ 9) :
    row P Q R ∣ up Q^9*monomial e a - embed (clearTerm P Q R e a) := by
  rw [stem_embed,clearTerm,map_mul,map_mul,map_pow,map_pow,embed_pack]
  have hrow : row P Q R = up Q*MvPolynomial.X 4 - embed (top P R) := by
    rw [row,top_embed];ring
  have hq : up Q^9 = up Q^(9-e 4)*up Q^e 4 := by
    rw [←pow_add,Nat.sub_add_cancel he]
  have heq : up Q^9*(embed (stem e a)*MvPolynomial.X 4^e 4) -
      embed (stem e a) * (up Q^(9-e 4)*embed (top P R)^e 4) =
      embed (stem e a)*up Q^(9-e 4)*((up Q*MvPolynomial.X 4)^e 4-embed (top P R)^e 4) := by
    rw [mul_pow,hq];ring
  rw [heq,hrow]
  exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow ..) _
theorem congr_row (P Q R : Form3) (h : WeightCap values 9 F) :
    row P Q R ∣ up Q^9*F-embed (clearRow P Q R F) := by
  conv_rhs => lhs;rhs;rw [F.as_sum]
  rw [mul_sum,clearRow,map_sum,←sum_sub_distrib]
  apply dvd_sum
  intro e he
  have hv := h e he
  rw [val_wt] at hv
  exact congr_term _ _ _ _ (by omega)
theorem clear_nonzero (h : Reduced P Q R) (hc : WeightCap values 9 F)
    (hn : ¬row P Q R ∣ F) : clearRow P Q R F ≠ 0 := by
  intro he
  have hd := congr_row P Q R hc
  rw [he,map_zero,sub_zero] at hd
  have hp := row_prime h
  rcases hp.dvd_or_dvd hd with hq|hf
  · exact row_not_dvd h (up_ne h.lq) (up_values Q) (hp.dvd_of_dvd_pow hq)
  exact hn hf
theorem clear_zero (h : Marked u f s P Q R) (hz : z ∈ s) (hc : WeightCap values 9 F)
    (he : run f z F = 0) : eval (jet f z) (clearRow P Q R F) = 0 := by
  have hd := map_dvd (run f z) (congr_row P Q R hc)
  rw [run_row h hz,zero_dvd_iff,map_sub,map_mul,he,mul_zero,zero_sub,neg_eq_zero,run_embed] at hd
  exact hd
theorem impossible (h : Marked u f s P Q R) (hn : ¬row P Q R ∣ F)
    (hf : F ∈ box 131071 tally 9 (budget (weightedTotalDegree joint (row P Q R))))
    (hv : ∀ z ∈ s, run f z F = 0) : False := by
  have hs := (mem_restrictSupport_iff K).mp hf
  have hc : WeightCap values 9 F := by
    intro e he; rw [val_wt]; exact (hs he).2.1
  refine PairSeed.stop h.family h.large (clear_nonzero h.red hc hn) ?_
    (fun z hz => clear_zero h hz hc (hv z hz))
  unfold clearRow
  apply Limits.sum
  intro e he
  exact term_cost (cap_iff.mpr le_rfl) _ (hs he).2.1 (hs he).2.2 (joint_le h.red) (joint_pos h.red.lp Q R)
end Koala73.Slices.Cut
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
def side (i : Fin 2) (P Q : Form3) := if i = 0 then P else Q
def gap (i : Fin 2) (a : K) : Form3 := C a - MvPolynomial.X i.succ
def elim (i : Fin 2) (a b : K) (L G : Form3) :=
  gap i b * (pin i.succ b L * pin i.succ a G) -
  gap i a * (pin i.succ a L * pin i.succ b G)
theorem elim_top (i : Fin 2) (a b : K) (L : Form3) :
    elim i a b L L = C (b-a) * pin i.succ a L * pin i.succ b L := by
  rw [elim,gap,gap,map_sub];ring
theorem gap_deg (i : Fin 2) (a : K) (j : Fin 3) :
    degreeOf j (gap i a) ≤ if j = i.succ then 1 else 0 := by
  exact (degreeOf_sub_le ..).trans (max_le (by simp) (degreeOf_X ..).le)
theorem elim_horizontal (i : Fin 2) (a b : K) (L G : Form3) :
    degreeOf 0 (elim i a b L G) ≤ degreeOf 0 L + degreeOf 0 G := by
  have hv (x : K) : degreeOf 0 (gap i x) ≤ 0 := (gap_deg ..).trans (by fin_cases i <;> decide)
  have hx (x y : K) : degreeOf 0 (gap i x * (pin i.succ x L * pin i.succ y G)) ≤
      degreeOf 0 L + degreeOf 0 G := by
    apply (degreeOf_mul_le ..).trans
    simpa only [zero_add] using (Nat.add_le_add (hv x)
      ((degreeOf_mul_le ..).trans (Nat.add_le_add (pin_mono i.succ x L 0) (pin_mono i.succ y G 0))))
  exact (degreeOf_sub_le ..).trans (max_le (hx b a) (hx a b))
theorem elim_own (i : Fin 2) (a b : K) (L G : Form3) :
    degreeOf i.succ (elim i a b L G) ≤ 1 := by
  have hx (x y : K) : degreeOf i.succ (gap i x * (pin i.succ x L * pin i.succ y G)) ≤ 1 := by
    apply (degreeOf_mul_le ..).trans
    have h := Nat.add_le_add (gap_deg i x i.succ)
      (degreeOf_mul_le i.succ (pin i.succ x L) (pin i.succ y G))
    simpa only [pin_constant,ite_true,add_zero] using h
  exact (degreeOf_sub_le ..).trans (max_le (hx b a) (hx a b))
theorem elim_thin (i : Fin 2) (a b : K) {L G : Form3} (hl : thin 8 L) (hg : thin 8 G) :
    thin 17 (elim i a b L G) := by
  have hx (x y : K) : thin 17 (gap i x * (pin i.succ x L * pin i.succ y G)) := by
    have hv : thin 1 (gap i x) :=
      ⟨(gap_deg ..).trans (by split <;> decide),(gap_deg ..).trans (by split <;> decide)⟩
    have hm : thin 8 (pin i.succ x L) :=
      ⟨(pin_mono ..).trans hl.1,(pin_mono ..).trans hl.2⟩
    have hn : thin 8 (pin i.succ y G) :=
      ⟨(pin_mono ..).trans hg.1,(pin_mono ..).trans hg.2⟩
    exact hv.mul (hm.mul hn)
  exact (hx b a).sub (hx a b)
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
def slope (i : Fin 2) (u : Words) (k : I) : Form2 :=
  if i = 0 then C (u 1 k) else C (σ (u 1 k))
theorem shift (i : Fin 2) (a : K) (k : I) (u : Words) (P Q R : Form3) :
    defect u (pin i.succ a P) (pin i.succ a Q) (pin i.succ a R) k +
      look (P1.node k) (gap i a) * look (P1.node k) (pin i.succ a (side i P Q)) * slope i u k =
    pin i a (defect u P Q R k) := by
  rw [gap,map_sub,look_C,look_X]
  simp only [defect,map_mul,map_add,map_sub,commute]
  fin_cases i <;> simp [feed,feed',slope,side] <;> ring
theorem elim_defect (i : Fin 2) (a b : K) (k : I) (u : Words) (L P Q R : Form3) :
    defect u (elim i a b L P) (elim i a b L Q) (elim i a b L R) k =
      look (P1.node k) (gap i b) * look (P1.node k) (pin i.succ b L) *
        defect u (pin i.succ a P) (pin i.succ a Q) (pin i.succ a R) k -
      look (P1.node k) (gap i a) * look (P1.node k) (pin i.succ a L) *
        defect u (pin i.succ b P) (pin i.succ b Q) (pin i.succ b R) k := by
  simp only [elim,defect,map_sub,map_mul]
  ring
theorem matchOn.eliminate (he : matchOn u f s P Q R) (i : Fin 2) (a b : K) :
    let E := elim i a b (side i P Q)
    matchOn u f s (E P) (E Q) (E R) := by
  intro E z hz k hk
  have hv (x : K) := shift i x k u P Q R
  simp only [he z hz k hk,map_zero] at hv
  dsimp only [E]
  rw [elim_defect,eq_neg_of_add_eq_zero_left (hv a),eq_neg_of_add_eq_zero_left (hv b)]
  ring
theorem matchOn.describe (h : Family u f s) (he : matchOn u f s P Q R)
    (hp : degreeOf 0 P ≤ 45475) (hq : degreeOf 0 Q ≤ 45475)
    (hr : degreeOf 0 R ≤ 176546) : describes f s P Q R := by
  intro z hz
  by_contra hn
  let r := value z P * f z + value z Q * primeMap f z - value z R
  have hn' : r ≠ 0 := sub_ne_zero.mpr hn
  have hd : r.natDegree ≤ 176546 := by
    have ha := (value_degree z P).trans hp
    have hb := (value_degree z Q).trans hq
    have hc := (value_degree z R).trans hr
    have hf := Soft.poly_bound h z hz
    have hg : (primeMap f z).natDegree ≤ 131071 := Polynomial.natDegree_map_le.trans hf
    exact (Polynomial.natDegree_sub_le ..).trans (max_le ((Polynomial.natDegree_add_le ..).trans
      (max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hf))
        (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hb hg)))) hc)
  have hx : (zeros u f z).card ≤ r.natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn' P1.node.injective.injOn
    intro k hk
    have ha := sub_eq_zero.mp (show Polynomial.eval (P1.node k) (f z) - (u 0 k + z * u 1 k) = 0 from
      (mem_filter.mp hk).2)
    have hq' := congrArg (point z) (he z hz k hk)
    have hya : point z (feed u k) = u 0 k + z*u 1 k := by simp [point,feed]
    have hyb : point z (feed' u k) = (u 0 k + z*u 1 k)^p := by
      change _ = σ (u 0 k+z*u 1 k)
      simp [point,feed']
    rw [defect,map_sub,map_add,map_mul,map_mul,hya,hyb,map_zero] at hq'
    unfold r primeMap
    rw [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
      Soft.Twist.conjugate,ha,eval_value,eval_value,eval_value]
    exact hq'
  exact (by decide : ¬176547 ≤ 176546) ((h.mass z hz).trans (hx.trans hd))
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
theorem Marked.balance (h : Marked u f s P Q R) {L M N : Form3}
    (hl : thin 17 L) (hm : thin 17 M) (hn : thin 17 N)
    (he : describes f s L M N) :
    L * Q = P * M ∧ N * Q = R * M ∧ N * P = R * L := by
  have ha : thin 25 (L*Q - P*M) :=
    (hl.mul h.red.sb).sub (h.red.sa.mul hm)
  have hr : thin 25 (N*Q - R*M) :=
    (hn.mul h.red.sb).sub (h.red.sr.mul hm)
  have hv (z : K) (hz : z ∈ s) :
      value z (L*Q - P*M) * f z = value z (N*Q - R*M) := by
    rw [map_sub,map_sub,map_mul,map_mul,map_mul,map_mul,←h.law z hz,←he z hz]
    ring
  obtain ⟨h₁,h₂⟩ := low_collapse h.family h.large ha hr hv
  have hp := sub_eq_zero.mp h₁
  have hq := sub_eq_zero.mp h₂
  refine ⟨hp,hq,mul_right_cancel₀ h.red.lq ?_⟩
  rw [mul_right_comm N P Q,hq,mul_assoc R, mul_assoc R L, hp, mul_comm M P]
theorem Marked.in_width (h : Marked u f s P Q R) (i : Fin 2) (a b : K)
    (he : widthPair P Q ≤ 22737) :
    let E := elim i a b (side i P Q)
    E P * Q = P * E Q ∧ E R * Q = R * E Q ∧ E R * P = R * E P := by
  let L := side i P Q
  have hl : thin 8 L := by unfold L side;split;exact h.red.sa;exact h.red.sb
  have hd : degreeOf 0 L ≤ widthPair P Q := by
    unfold L side widthPair
    split
    · exact le_max_left ..
    exact le_max_right ..
  apply h.balance (elim_thin i a b hl h.red.sa) (elim_thin i a b hl h.red.sb)
    (elim_thin i a b hl h.red.sr)
  apply (h.marked.eliminate i a b).describe h.family
  · exact (elim_horizontal ..).trans ((Nat.add_le_add (hd.trans he)
      ((le_max_left ..).trans he)).trans (by decide))
  · exact (elim_horizontal ..).trans ((Nat.add_le_add (hd.trans he)
      ((le_max_right ..).trans he)).trans (by decide))
  exact (elim_horizontal ..).trans ((Nat.add_le_add (hd.trans he)
    (h.height.trans (Nat.add_le_add_left he 131071))).trans (by decide))
end Koala73.Slices.Twin
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
theorem ratios (h : Marked u f s P Q R) (i : Fin 2) (a b : K)
    (he : widthPair P Q ≤ 22737) :
    let L := side i P Q
    let E := elim i a b L
    E L * P = L * E P ∧ E L * Q = L * E Q ∧ E L * R = L * E R := by
  have hv := h.in_width i a b he
  dsimp only
  dsimp only at hv
  unfold side at hv ⊢
  split_ifs at hv ⊢ with hi
  · refine ⟨mul_comm ..,hv.1,?_⟩
    rw [mul_comm,←hv.2.2,mul_comm]
  · refine ⟨?_,mul_comm ..,?_⟩
    · rw [mul_comm,←hv.1,mul_comm]
    rw [mul_comm,←hv.2.1,mul_comm]
theorem top_const (i : Fin 2) (a b : K) (L : Form3) :
    degreeOf i.succ (elim i a b L L) = 0 := by
  rw [elim_top]
  apply Nat.eq_zero_of_le_zero
  exact (degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_C_mul_le ..) le_rfl).trans
    (by rw [pin_constant,pin_constant]))
theorem price_one (i : Fin 2) (a b : K) (L G : Form3)
    (hn : elim i a b L L ≠ 0) (hl : degreeOf i.succ L = 0)
    (he : elim i a b L L * G = L * elim i a b L G) :
    degreeOf i.succ G ≤ 1 := by
  by_cases hg : G = 0
  · simp [hg]
  have ht := degreeOf_mul_le i.succ L (elim i a b L G)
  rw [←he,degreeOf_mul_eq hn hg,hl,zero_add,top_const,zero_add] at ht
  exact ht.trans (elim_own ..)
theorem Marked.affine (h : Marked u f s P Q R) (he : widthPair P Q ≤ 22737) (i : Fin 2) :
    degreeOf i.succ (side i P Q) = 0 ∧ degreeOf i.succ P ≤ 1 ∧ degreeOf i.succ Q ≤ 1 ∧
    degreeOf i.succ R ≤ 1 := by
  let L := side i P Q
  have hl : thin 8 L ∧ L ≠ 0 := by
    unfold L side
    split
    · exact ⟨h.red.sa,h.red.lp⟩
    exact ⟨h.red.sb,h.red.lq⟩
  obtain ⟨a,b,hab,ha,hb⟩ := pick i hl.2 hl.1 s h.large
  let E := elim i a b L
  have hn : E L ≠ 0 := by
    unfold E
    rw [elim_top]
    exact mul_ne_zero (mul_ne_zero ((map_ne_zero_iff C (MvPolynomial.C_injective (Fin 3) K)).mpr
      (sub_ne_zero.mpr hab.symm)) ha) hb
  have hv := ratios h i a b he
  dsimp only at hv
  have hd : L ∣ E L :=
    h.red.prim.cancel hl.2 ⟨_,hv.1⟩ ⟨_,hv.2.1⟩ ⟨_,hv.2.2⟩
  obtain ⟨D,hD⟩ := hd
  have hdn : D ≠ 0 := right_ne_zero_of_mul (hD ▸ hn : L*D ≠ 0)
  have hz : degreeOf i.succ L = 0 :=
    Nat.eq_zero_of_le_zero ((deg_le hdn hD i.succ).trans_eq (top_const ..))
  exact ⟨hz,price_one i a b L P hn hz hv.1,price_one i a b L Q hn hz hv.2.1,
    price_one i a b L R hn hz hv.2.2⟩
end Koala73.Slices.Twin
end
end
