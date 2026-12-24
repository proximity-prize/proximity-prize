-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary021

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- LakeRidge71 -/
section
namespace Koala73.Slices.Orbit
open ProximityPrize.Benchmark Koala73.Protocol
structure Pond71 (r : I → K) (g : Decoders) (t : Finset K) (a : ℕ) : Prop extends Packet r g t a where
  full : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card
end Koala73.Slices.Orbit
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
abbrev gen (p : Series) : Forms := MvPolynomial.map toGeneric p
def jet (g : Decoders) (z : K) (i : J) := Polynomial.hasseDeriv i.val (g z)
def atJet (g : Decoders) (z : K) (i : J) := toGeneric (jet g z i)
theorem jet0 (g : Decoders) (z : K) : jet g z (0 : J) = g z := by
  change Polynomial.hasseDeriv 0 _ = _
  simp
theorem to_curve (g : Decoders) (z : K) (p : Series) :
    eval (atJet g z) (gen p) = toGeneric (eval (jet g z) p) := by
  rw [gen,eval_map,eval₂_comp]; rfl
theorem injective (h : Packet r g t a) : Set.InjOn (atJet (k:=k) g) (t : Set K) := by
  intro x hx y hy he
  have hv : toGeneric (jet g x (0 : J)) = toGeneric (jet g y (0 : J)) := congrFun he 0
  rw [jet0,jet0] at hv
  exact h.inj hx hy (injGeneric hv)
structure Scale (k : ℕ) where
  base : ℕ
  rise : ℕ
  slack : ℕ
  s : ℕ
  pos : 0 < base
  s_pos : 0 < s
  speed : slack + rise ≤ 2*s
  limit : slack < base+k*rise ∨ 2*slack+rise ≤ 2*s
  width : base+k*rise ≤ 10*s
  small : base+k*rise+slack < 2130706433
  order : k < 2130706433
namespace Scale
variable (W : Scale k)
def wt (i : J) := W.base + i.val*W.rise
def top := W.base + k*W.rise + W.slack
def rate (i : ℕ) := if i=k+1 then W.top+1 else 235900*W.s
def budget := 235900*W.s
theorem wpos (i : J) : 0 < W.wt i := W.pos.trans_le (Nat.le_add_right ..)
theorem wsz (i : J) : W.wt i ≤ W.base+k*W.rise :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)) _
theorem wchar (i : J) : (W.wt i : Generic) ≠ 0 :=
  fun hz => Nat.not_dvd_of_pos_of_lt (W.wpos i)
    ((W.wsz i).trans_lt (by have := W.small;omega))
    ((CharP.cast_eq_zero_iff _ 2130706433 _).mp hz)
theorem rate_pos (i : ℕ) : 0 < W.rate i := by
  have := W.s_pos
  rw [rate];split <;> omega
def room (l : ℕ) := allowance W.rate (k+1) < l * ∏ i, W.wt i
end Scale
end Koala73.Slices.Orbit.LakeRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
structure SpaceSample (W : Scale k) (g : Decoders) (t : Finset K) (b : ℕ) where
  c : At
  T : Finset At
  P : Ideal Forms
  dense : Concentrated b T P
  proj : ∀ x ∈ T, ∃ z ∈ t, project W.wt c x = atJet g z
abbrev Cloud (W : Scale k) (g : Decoders) (t : Finset K) :=
  SpaceSample W g t W.budget
theorem lower (V : SpaceSample W g t (W.top+1)) {p : Series}
    (hn : p ≠ 0) (hc : WeightCap W.wt W.top p) (hv : ∀ z ∈ t, eval (jet g z) p = 0) :
    dim V.P ≤ k := by
  have he : pull W.wt V.c (gen p) ∈ V.P := by
    refine V.dense.impose (by positivity) (by decide : 0 < 1) ?_ ?_
    · intro x hx
      obtain ⟨z,hz,hp⟩ := V.proj x (mem_filter.mp hx).1
      rw [thick_one,aeval_eq_eval,eval_pull,hp,to_curve,hv z hz,map_zero]
    · rw [Nat.cast_one,mul_one]
      exact_mod_cast ((hc.mapped toGeneric).fee V.c).trans_lt (Nat.lt_succ_self _)
  have hh : pull W.wt V.c (gen p) ≠ 0 :=
    (map_ne_zero_iff _ (pull_injective _ W.wpos _)).mpr
      ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn)
  have hdim := natDegree_affineHilbertPolynomial_le_of_mem hh he
  rwa [show Nat.card J = k+1 by simp, Nat.add_sub_cancel] at hdim
namespace SpaceSample
variable (V : Cloud W g t)
def locus := downstairs W.wt V.c V.P
theorem prime : V.locus.IsPrime := prime_down V.dense.prime
def labels := t.filter fun z => ∃ x ∈ sites V.T V.P, project W.wt V.c x = atJet g z
theorem sub (hz : z ∈ V.labels) : z ∈ t := (mem_filter.mp hz).1
theorem on {p : Forms} (he : p ∈ V.locus) (hz : z ∈ V.labels) :
    eval (atJet g z) p = 0 := by
  obtain ⟨x,hx,hx'⟩ := (mem_filter.mp hz).2
  rw [←hx',←aeval_eq_eval]
  exact point_down (mem_filter.mp hx).2 _ he
end SpaceSample
end Koala73.Slices.Orbit.LakeRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
structure Regular (V : Cloud W g t) (i : J) (p : Series) : Prop where
  zero : gen p ∈ V.locus
  cap : WeightCap W.wt W.slack p
  last : ∀ j ∈ p.vars, j.val ≤ i.val
  diff : gen (pderiv i p) ∉ V.locus
theorem low_total {q : Forms} (hp : WeightCap W.wt W.slack q) : q.totalDegree ≤ W.slack := by
  apply Finset.sup_le
  intro e he
  have hh := hp.decrease (fun _ => 1) W.wpos e he
  rwa [←Finsupp.degree_eq_weight_one] at hh
theorem reduce (V : Cloud W g t) (hn : gen p ≠ 0) (hv : gen p ∈ V.locus)
    (hp : WeightCap W.wt W.slack p) (m : ℕ) (hm : (gen p).totalDegree ≤ m) :
    ∃ i q, Regular V i q := by
  induction m using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    have hu : (gen p).vars.Nonempty := by
      by_contra hx
      have he := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hx)
      have hc : (gen p).coeff 0 ≠ 0 := fun hz => hn (by rw [he,hz,map_zero])
      have hunit : IsUnit (gen p) := he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
      exact V.prime.ne_top (Ideal.eq_top_of_isUnit_mem V.locus hv hunit)
    let i := (gen p).vars.max' hu
    have hi : i ∈ (gen p).vars := max'_mem _ _
    let q := pderiv i p
    by_cases hq : gen q ∈ V.locus
    · have hd : (gen p).totalDegree < 2130706433 := (low_total (hp.mapped toGeneric)).trans_lt (by have := W.small;omega)
      have he : gen q = pderiv i (gen p) := by rw [gen,gen,←pderiv_map]
      have ha := active_partial hd hi
      have hb := partial_degree _ ha
      exact ih (gen q).totalDegree (by rw [he]; omega) (by rwa [he]) hq
        ((hp.pd _).mono (Nat.sub_le ..)) le_rfl
    refine ⟨i,p,hv,hp,fun j hj => ?_,hq⟩
    have hh : j ∈ (gen p).vars := by rwa [gen,vars_map_of_injective _ injGeneric]
    exact show j ≤ i from le_max' _ _ hh
theorem no_deriv (hc : WeightCap W.wt n p) (hi : n < W.wt i) : pderiv i p = 0 := by
  by_contra! hn
  obtain ⟨a,ha⟩ := support_nonempty.mpr hn
  have hx : a + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff]
    exact left_ne_zero_of_mul (by rw [←coeff_pderiv]; exact mem_support_iff.mp ha)
  have hu := hc _ hx
  rw [map_add,Finsupp.weight_single,one_smul] at hu
  omega
theorem Regular.next_index (h : Regular V i p) (hb : W.slack < W.base+k*W.rise) : i.val < k := by
  by_contra! hn
  have he : i.val = k := le_antisymm (Nat.le_of_lt_succ i.isLt) hn
  have hc := no_deriv (i:=i) h.cap (by rw [Scale.wt,he];exact hb)
  apply h.diff
  rw [hc,gen,map_zero]
  exact V.locus.zero_mem
end Koala73.Slices.Orbit.LakeRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
def curve (i : J) (g : Decoders) (z : K) (j : J) := if j.val ≤ i.val then jet g z j else 0
def stride (i j : J) : Series :=
  if h : j.val < i.val then
    C ((j.val + 1 : ℕ) : Polynomial K) * MvPolynomial.X (⟨j.val+1,by omega⟩ : J)
  else 0
theorem stride_zero (i : J) : stride i i = 0 := by simp [stride]
theorem stride_eval (i : J) (g : Decoders) (z : K) (j : J) (ht : j ≠ i) :
    eval (curve i g z) (stride i j) = Polynomial.derivative (curve i g z j) := by
  by_cases he : j.val < i.val
  · simp only [stride,he,dite_true,map_mul,eval_C,eval_X,curve,jet,
      show j.val+1 ≤ i.val by omega,he.le,ite_true]
    have hg := DFunLike.congr_fun (Polynomial.hasseDeriv_comp 1 j.val) (g z)
    rw [Polynomial.hasseDeriv_one,add_comm 1,Nat.choose_one_right] at hg
    rw [LinearMap.comp_apply,LinearMap.smul_apply,nsmul_eq_mul] at hg
    exact hg.symm
  have hh : ¬ j.val ≤ i.val := fun hu => ht (Fin.ext (Nat.le_antisymm hu (by omega)))
  simp [stride,he,curve,hh]
theorem curve_eq {q : Series} (h : ∀ j ∈ q.vars, j.val ≤ i.val)
    (g : Decoders) (z : K) : eval (curve i g z) q = eval (jet g z) q := by
  refine hom_congr_vars ?_ ?_ rfl
  · apply RingHom.ext; intro r; simp
  intro j hj _
  simp [curve,h j hj]
theorem stride_cost (W : Scale k) (i j : J) : WeightCap W.wt (W.wt j+W.rise) (stride i j) := by
  rw [stride]
  split
  · refine ((WeightCap.var (w:=W.wt) _).scal _).mono ?_
    simp [Scale.wt,Nat.succ_mul,Nat.add_assoc]
  exact WeightCap.zero
theorem shift_cap {m : ℕ} {q : Series} (hc : WeightCap W.wt m q) (i : J) :
    WeightCap W.wt (m+W.rise) (along (stride i) q) := by
  apply ((hc.via (dotC_support q)).mono (Nat.le_add_right ..)).add
  apply WeightCap.sum
  intro j _
  exact hc.pd_mul j (stride_cost W i j)
theorem along_at (v : J → Series) (y : J → Polynomial K) (q : Series)
    (hv : ∀ j ∈ q.vars, eval y (v j) = Polynomial.derivative (y j)) :
    eval y (along v q) = Polynomial.derivative (eval y q) := by
  let u := fun j => (C (Polynomial.derivative (y j)) : Series)
  rw [←along_eval u y (by simp [u]),along,along,map_add,map_add,map_sum,map_sum]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ q.vars
  · rw [map_mul,map_mul,hv j hj]
    simp [u]
  rw [pderiv_eq_zero_of_notMem_vars hj,zero_mul,zero_mul]
theorem shift_eval {l : J} (h : Regular V i p) (hl : l.val = i.val+1)
    (hz : z ∈ V.labels) :
    eval (jet g z) (along (stride l) p) = 0 ∧
    eval (curve l g z) (along (stride l) p) = 0 := by
  have h0 := V.on h.zero hz
  rw [to_curve] at h0
  have he := (map_eq_zero_iff _ injGeneric).mp h0
  have h1 (j : J) (hj : j ∈ p.vars) : j.val < l.val := by have := h.last j hj; omega
  constructor
  · rw [along_at _ _ p,he,map_zero]
    intro j hj
    have hh := h1 j hj
    have hc := stride_eval l g z j (by intro eq; rw [eq] at hh; exact lt_irrefl _ hh)
    simp only [stride,hh,dite_true,map_mul,eval_C,eval_X,curve,
      show j.val+1 ≤ l.val by omega,hh.le,ite_true] at hc ⊢
    exact hc
  · rw [along_at _ _ p,curve_eq (fun j hj => (h1 j hj).le),he,map_zero]
    intro j hj
    exact stride_eval _ _ _ _ (Fin.ne_of_val_ne (h1 j hj).ne)
theorem partial_sub (i : J) (p : Series) : (pderiv i p).vars ⊆ p.vars := by
  intro j hj
  rw [←vars_map_of_injective _ injGeneric] at hj ⊢
  rw [←pderiv_map] at hj
  exact partial_vars hj
namespace Regular
variable {l : Fin (k+1)} (h : Regular V i p) (hl : l.val = i.val + 1)
include h hl
theorem absent : l ∉ p.vars := by
  intro he
  have := h.last _ he
  omega
theorem slope :
    pderiv l (along (stride l) p) = pderiv i p * C ((i.val+1 : ℕ) : Polynomial K) := by
  have hv : ∀ j, j ≠ i → pderiv l (stride l j) = 0 := by
    intro j hji
    rw [stride]
    split
    next hj =>
      have hn : (⟨j.val+1, by omega⟩ : J) ≠ l :=
        fun he => hji (Fin.ext (by have he' := congrArg Fin.val he; simp only at he'; omega))
      rw [pderiv_mul,pderiv_C,pderiv_X_of_ne hn,zero_mul,mul_zero,zero_add]
    rw [map_zero]
  rw [partial_along (h.absent hl) hv,stride,dite_eq_left (by omega)]
  have he : (⟨i.val+1, by omega⟩ : J) = l := Fin.ext hl.symm
  rw [he,pderiv_mul,pderiv_C,pderiv_X_self,zero_mul,zero_add,mul_one]
theorem affine : pderiv l (pderiv l (along (stride l) p)) = 0 := by
  rw [h.slope hl,pderiv_mul,pderiv_C,pderiv_comm l i,pderiv_eq_zero_of_notMem_vars (h.absent hl),
      map_zero,zero_mul,mul_zero,zero_add]
theorem seen : gen (pderiv l (along (stride l) p)) ∉ V.locus := by
  rw [h.slope hl,gen,map_mul,map_C]
  have hc : ((i.val+1 : ℕ) : Generic) ≠ 0 := by
    intro he
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := W.order;omega)
      ((CharP.cast_eq_zero_iff Generic 2130706433 _).mp he)
  intro he
  have hm := (V.prime.mem_or_mem he).resolve_left h.diff
  rw [map_natCast] at hm
  exact V.prime.ne_top (V.locus.eq_top_of_isUnit_mem hm ((isUnit_iff_ne_zero.mpr hc).map C))
end Regular
end Koala73.Slices.Orbit.LakeRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
open Motion
structure Affine (V : Cloud W g t) (i : J) (p : Series) : Prop where
  cap : WeightCap W.wt (W.wt i+W.slack) p
  bare : pderiv i (pderiv i p) = 0
  vanish : ∀ {z}, z ∈ V.labels → eval (curve i g z) p = 0
  seen : gen (pderiv i p) ∉ V.locus
theorem base_cap (h : Affine V i p) : WeightCap W.wt W.slack (pderiv i p) :=
  (h.cap.pd i).mono (by omega)
def evolve (h : Affine V i p) : Motion W.wt (2*W.s) K where
  base := pderiv i p
  drift := along (stride i) (pderiv i p)
  vector := Motion.topStep i (stride i) p
  low := (base_cap h).mono ((Nat.le_add_right ..).trans W.speed)
  low' := (shift_cap (base_cap h) _).mono W.speed
  steps := by
    intro j
    rw [Motion.topStep]
    split
    next he =>
      subst j
      exact (shift_cap h.cap i).neg.mono (by have := W.speed;omega)
    · exact ((stride_cost W i j).mul (base_cap h)).mono (by have := W.speed;omega)
theorem evolve_path (h : Affine V i p) (ht : z ∈ V.labels) :
    (evolve h).Path (curve i g z) := by
  let x := curve i g z
  let v := stride i
  have hi : v i = 0 := stride_zero i
  have hs : ∀ j, j ≠ i → eval x (v j) = Polynomial.derivative (x j) := stride_eval i g z
  have hz : eval x p = 0 := h.vanish ht
  constructor
  · change eval x (along v (pderiv i p)) = Polynomial.derivative (eval x (pderiv i p))
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) (pderiv i p)
    rw [←he,along,along,map_add,map_add,map_sum,map_sum]
    apply congrArg (_ + ·)
    refine sum_congr rfl fun j _ => ?_
    by_cases hx : j = i
    · rw [hx,h.bare,zero_mul,zero_mul]
    rw [map_mul,map_mul,hs j hx]
    simp [u]
  intro j
  change eval x (topStep i v p j) = eval x (pderiv i p) * _
  rw [topStep]
  split
  next hu =>
    subst j
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) p
    rw [hz,map_zero,along,map_add,map_sum] at he
    rw [map_neg,along,map_add,map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
    have hsum : (∑ j ∈ univ.erase i, eval x (pderiv j p * v j)) =
        ∑ j ∈ univ.erase i, eval x (pderiv j p * u j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [map_mul,map_mul,hs _ (mem_erase.mp hj).1]
      simp [u]
    rw [hi,mul_zero,map_zero,zero_add,hsum]
    rw [map_mul,show eval x (u i) = Polynomial.derivative (x i) by simp [u]] at he
    linear_combination -he
  next hn => rw [map_mul,hs _ hn,mul_comm]
def clamp (i : J) : Forms →ₐ[Generic] Forms :=
  aeval fun j => if j.val ≤ i.val then MvPolynomial.X j else 0
theorem clamp_price (i : J) {w : J → ℕ} {m : ℕ} {q : Forms}
    (h : WeightCap w m q) : WeightCap w m (clamp i q) := by
  refine h.substitute (clamp i).toRingHom ?_ ?_
  · intro c; change WeightCap w 0 (clamp i (C c))
    rw [clamp,aeval_C]; exact WeightCap.const _
  · intro j; change WeightCap w (w j) (clamp i (MvPolynomial.X j))
    rw [clamp,aeval_X]; split
    · exact WeightCap.var _
    · exact WeightCap.zero
theorem clamp_apply (i : J) (z : K) (f : Decoders) (q : Series) :
    eval (atJet f z) (clamp i (gen q)) = toGeneric (eval (curve i f z) q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [clamp,gen]
  | add q r hq hr =>
    rw [show gen (q+r) = gen q + gen r by simp [gen],map_add,map_add,hq,hr,map_add,map_add]
  | mul_X q j hq =>
    rw [show gen (q * MvPolynomial.X j) = gen q * MvPolynomial.X j by simp [gen],map_mul,map_mul,hq,map_mul,map_mul,eval_X,clamp,aeval_X]
    have h : atJet f z j = toGeneric (jet f z j) := by rfl
    unfold curve
    split <;> simp [h]
structure Witness (V : Cloud W g t) (i : J) (p : Series) where
  field : Motion W.wt (2*W.s) K
  path : ∀ {z}, z ∈ V.labels → field.Path (curve i g z)
  visible : gen p ∉ V.locus
  bound : WeightCap W.wt (2*W.s) p
  sameBase : ∀ z, toGeneric (eval (curve i g z) field.base) = eval (atJet g z) (gen p)
abbrev gate (_i : J) (p : Series) := gen p
def factor (i : J) (p : Series) (g : Decoders) (z : K) := eval (atJet g z) (gate i p)
theorem gate_cost (h : Witness V i p) : WeightCap W.wt (2*W.s) (gate i p) :=
  h.bound.mapped toGeneric
theorem gate_active (h : Witness V i p) : gate i p ∉ V.locus := h.visible
theorem factor_eq (h : Witness V i p) (z : K) :
    toGeneric (eval (curve i g z) h.field.base) = factor i p g z := h.sameBase z
theorem shifted {l : J} (h : Regular V i p) (hl : l.val = i.val+1) : Affine V l (along (stride l) p) :=
  ⟨(shift_cap h.cap _).mono (by unfold Scale.wt;rw [hl,Nat.succ_mul]; omega),h.affine hl,fun hz => (shift_eval h hl hz).2,h.seen hl⟩
def carry {l : J} (h : Regular V i p) (hl : l.val = i.val+1) :
    Witness V l (pderiv l (along (stride l) p)) where
  field := evolve (shifted h hl)
  path := fun hz => evolve_path (shifted h hl) hz
  visible := h.seen hl
  bound := (base_cap (shifted h hl)).mono ((Nat.le_add_right ..).trans W.speed)
  sameBase := by
    intro z
    rw [to_curve]
    change toGeneric (eval (curve l g z) (pderiv l (along (stride l) p))) = _
    simp only [h.slope hl,map_mul,eval_C]
    have hh : ∀ j ∈ (pderiv i p).vars, j.val ≤ l.val := by
      intro j hj
      have := h.last j (partial_sub i p hj)
      omega
    rw [curve_eq hh]
def top (h : Affine V (Fin.last k) p) : Witness V (Fin.last k) (pderiv (Fin.last k) p) where
  field := evolve h
  path := fun hz => evolve_path h hz
  visible := h.seen
  bound := (base_cap h).mono ((Nat.le_add_right ..).trans W.speed)
  sameBase := by
    intro z
    have he : curve (Fin.last k) g z = jet g z := by
      funext j
      unfold curve
      rw [ite_eq_left (Nat.le_of_lt_succ j.isLt : j.val ≤ (Fin.last k).val)]
    rw [he,to_curve]
    rfl
end Koala73.Slices.Orbit.LakeRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
def traceJet (h : Witness V i p) (j : ℕ) : Series :=
  h.field.follow (MvPolynomial.X 0) j
theorem trace_cost (h : Witness V i p) (j : ℕ) :
    WeightCap W.wt (W.base+k*W.rise+j*(2*W.s)) (traceJet h j) :=
  h.field.follow_bound (m := W.base+k*W.rise) ((WeightCap.var (w:=W.wt) 0).mono (W.wsz 0)) _
theorem trace_value (h : Witness V i p) (j : ℕ) (hz : z ∈ V.labels) :
    toGeneric (eval (curve i g z) (traceJet h j)) =
      factor i p g z ^ j * toGeneric (Polynomial.derivative^[j] (g z)) := by
  have he : curve i g z 0 = g z := by rw [curve,ite_eq_left (show (0 : J).val ≤ i.val from Nat.zero_le _),jet0]
  rw [traceJet,Motion.follow_apply _ (h.path hz),eval_X,he,map_mul,map_pow,factor_eq]
def reader (h : Witness V i p) (m j : ℕ) : Forms :=
  C (toGeneric (Polynomial.C (j.factorial : K)⁻¹)) *
    (gate i p ^ (m-j) * clamp i (gen (traceJet h j)))
theorem reader_cost (h : Witness V i p) {j : ℕ} (hj : j ≤ m) :
    WeightCap W.wt (W.base+k*W.rise+m*(2*W.s)) (reader h m j) := by
  have hc := (trace_cost h j).mapped toGeneric
  refine ((((gate_cost h).pow (m-j)).mul (clamp_price i hc)).mono ?_).scal _
  have := Nat.mul_le_mul_right (2*W.s) hj
  simp only [Nat.sub_mul]
  omega
theorem reader_apply (h : Witness V i p) {j : ℕ} (hj : j ≤ m)
    (hm : m < 2130706433) (hz : z ∈ V.labels) :
    eval (atJet g z) (reader h m j) =
      factor i p g z ^ m * toGeneric (Polynomial.hasseDeriv j (g z)) := by
  rw [reader,map_mul,eval_C,map_mul,map_pow,clamp_apply,trace_value h j hz,
    ←hasse_from_iterate (Early.fac7 (hj.trans_lt hm)),map_mul]
  have he := Nat.sub_add_cancel hj
  conv_rhs => lhs; rw [←he,pow_add]
  unfold factor
  ring
end Koala73.Slices.Orbit.LakeRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
open Motion
def fitted (U : Motion W.wt (W.slack+W.rise) K)
    (hb : WeightCap W.wt W.slack U.base)
    (hs : 2*W.slack+W.rise ≤ 2*W.s) : Motion W.wt (2*W.s) K where
  base := U.base^2
  drift := C 2 * U.run U.base
  vector := fun j => U.vector j * U.base
  low := (hb.pow _).mono (by omega)
  low' := ((U.run_bound hb).scal _).mono (by omega)
  steps := fun j => ((U.steps j).mul hb).mono (by omega)
theorem fitted_path (U : Motion W.wt (W.slack+W.rise) K)
    (hb : WeightCap W.wt W.slack U.base) (hs : 2*W.slack+W.rise ≤ 2*W.s)
    {x : J → Polynomial K}
    (ht : ∀ j, eval x (U.vector j) = eval x U.base * Polynomial.derivative (x j)) :
    (fitted U hb hs).Path x := by
  have h := U.on_square ht
  exact ⟨h.deriv,h.track⟩
structure Rule (V : Cloud W g t) (i : J) (p : Series) : Prop where
  cap : WeightCap W.wt (W.wt i+W.slack) p
  vanish : ∀ {z}, z ∈ V.labels → eval (curve i g z) p = 0
  seen : gen (pderiv i p) ∉ V.locus
  last : ∀ j ∈ p.vars, j.val ≤ i.val
theorem Rule.price (h : Rule V i p) : WeightCap W.wt W.slack (pderiv i p) :=
  (h.cap.pd i).mono (by omega)
def raw (h : Rule V i p) : Motion W.wt (W.slack+W.rise) K where
  base := pderiv i p
  vector := topStep i (stride i) p
  drift := 0
  low := h.price.mono (Nat.le_add_right ..)
  low' := WeightCap.zero
  steps := by
    intro j
    rw [topStep]
    split
    next he =>
      subst j
      exact (shift_cap h.cap i).neg.mono (by omega)
    · exact ((stride_cost W i j).mul h.price).mono (by omega)
theorem raw_track (h : Rule V i p) (ht : z ∈ V.labels) :
    ∀ j, eval (curve i g z) ((raw h).vector j) =
    eval (curve i g z) (raw h).base * Polynomial.derivative (curve i g z j) := by
  let x := curve i g z
  let v := stride i
  have hi : v i = 0 := stride_zero i
  have hs : ∀ j, j ≠ i → eval x (v j) = Polynomial.derivative (x j) := stride_eval i g z
  have hz : eval x p = 0 := h.vanish ht
  intro j
  change eval x (topStep i v p j) = eval x (pderiv i p) * _
  rw [topStep]
  split
  next hu =>
    subst j
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) p
    rw [hz,map_zero,along,map_add,map_sum] at he
    rw [map_neg,along,map_add,map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
    have hsum : (∑ j ∈ univ.erase i, eval x (pderiv j p * v j)) =
        ∑ j ∈ univ.erase i, eval x (pderiv j p * u j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [map_mul,map_mul,hs _ (mem_erase.mp hj).1]
      simp [u]
    rw [hi,mul_zero,map_zero,zero_add,hsum]
    rw [map_mul,show eval x (u i) = Polynomial.derivative (x i) by simp [u]] at he
    linear_combination -he
  next hn => rw [map_mul,hs _ hn,mul_comm]
def doubled (h : Rule V i p) (hs : 2*W.slack+W.rise ≤ 2*W.s) :
    Witness V i (pderiv i p ^ 2) where
  field := fitted (raw h) h.price hs
  path := fun hz => fitted_path (raw h) h.price hs (raw_track h hz)
  visible := by
    rw [gen,map_pow]
    exact fun he => h.seen (V.prime.isRadical (show gen (pderiv i p) ∈ V.locus.radical from ⟨2,he⟩))
  bound := ((h.price.pow _).mono (by omega))
  sameBase := by
    intro z
    rw [to_curve]
    change toGeneric (eval (curve i g z) (pderiv i p ^ 2)) = _
    rw [map_pow,map_pow,curve_eq (fun j hj => h.last j (partial_sub i p hj)),map_pow,map_pow]
end Koala73.Slices.Orbit.LakeRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {u : Finset K} {W : Scale k}
theorem selectOn (h : Packet r g u a) (hs : t ⊆ u) (hr : W.room t.card) :
    ∃ j, 0 < j ∧ j ≤ k+1 ∧ ∃ V : SpaceSample W g t (W.rate j), dim V.P = j := by
  obtain ⟨c,T,hT,hp⟩ := full_fibres W.wpos W.wchar (t.image (atJet g))
  have hJ : Nat.card J = k+1 := by simp
  have hc : allowance W.rate (Nat.card J) < T.card := by
    rw [hJ,hT,card_image_of_injOn ((injective h).mono (show (t : Set K) ⊆ (u : Set K) from fun _ hz => hs hz))]
    exact hr
  let p : ℕ → ℚ := fun i => allowance W.rate i
  have hr (i : ℕ) := W.rate_pos i
  have hpos (i : ℕ) : 0 < p i := by unfold p;exact_mod_cast allowance_pos W.rate hr i
  obtain ⟨P,hcl⟩ := select_profile (T := T) (b := p) (by simp [p,allowance]) hpos
    (by unfold p; exact_mod_cast hc)
  have hv : Concentrated (W.rate (dim P)) T P := by
    refine ⟨p,hpos,?_,hcl⟩
    change (allowance W.rate (dim P - 1) : ℚ) * W.rate (dim P) ≤ allowance W.rate (dim P)
    suffices hh : allowance W.rate (dim P - 1) * W.rate (dim P) = allowance W.rate (dim P)
      by exact_mod_cast hh.le
    conv => rhs; rw [← Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
  refine ⟨dim P,hcl.positive,hcl.upper.trans_eq hJ,⟨c,T,P,hv,?_⟩,rfl⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := mem_image.mp (hp x hx)
  exact ⟨z,hz,he.symm⟩
theorem sampleOn (h : Packet r g u a) (hs : t ⊆ u) (hr : W.room t.card) {p : Series}
    (hn : p ≠ 0) (hc : WeightCap W.wt W.top p) (hv : ∀ z ∈ t, eval (jet g z) p = 0) :
    Nonempty (Cloud W g t) := by
  obtain ⟨j,hp,hs,V,hj⟩ := selectOn h hs hr
  by_cases he : j = k+1
  · subst j
    have hl : ∀ v : SpaceSample W g t (W.rate (k+1)), dim v.P ≤ k := by
      rw [Scale.rate,ite_eq_left rfl]
      exact fun v => lower v hn hc hv
    have := hl V
    omega
  have hrate : W.rate j = W.budget := by rw [Scale.rate,ite_eq_right he,Scale.budget]
  rw [hrate] at V; exact ⟨V⟩
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
theorem excludeOn (h : Witness V i p) (hg : Pond71 r g u a) (hs : t ⊆ u) (hd : a ≤ 131500) : False := by
  let G := fun j => reader h j j
  have hv : Screen.OnCurve (atJet g) g V.labels (gate i p) G 131500 :=
    fun _ hz _ hj => reader_apply h le_rfl (hj.trans_lt (by decide)) hz
  apply LakeScreen71.ban71 hg.toPacket hd hg.full (fun _ hz => hs (V.sub hz)) hv (s := W.s) (m := W.base+k*W.rise) (n := 2*W.s)
    W.s_pos W.width le_rfl W.wsz (gate_cost h) (fun l _ => reader_cost h le_rfl)
    V.dense (by simp [Scale.budget]) W.wpos (c:=V.c) _ (fun _ hq _ hx => V.on hq hx)
    (gate_active h)
  intro y hy
  obtain ⟨z,hz,hx⟩ := V.proj y (mem_filter.mp hy).1
  exact ⟨z,mem_filter.mpr ⟨hz,y,hy,hx⟩,hx⟩
theorem weak_excludeOn (hg : Pond71 r g u a) (hs : t ⊆ u) (hd : a ≤ 131500)
    (h : Regular V i p) : False := by
  rcases W.limit with hb|hsmall
  · let l : J := ⟨i.val+1,Nat.succ_lt_succ (h.next_index hb)⟩
    exact excludeOn (carry h (l:=l) rfl) hg hs hd
  have he : Rule V i p := by
    refine ⟨h.cap.mono (Nat.le_add_left ..),?_,h.diff,h.last⟩
    intro z hz
    rw [curve_eq h.last]
    have hu := V.on h.zero hz
    rw [to_curve] at hu
    exact (map_eq_zero_iff _ injGeneric).mp hu
  exact excludeOn (doubled he hsmall) hg hs hd
theorem highestOn (hg : Pond71 r g u a) (hs : t ⊆ u) (hd : a ≤ 131500) (hr : W.room t.card)
    (hp : WeightCap W.wt (W.wt i+W.slack) p)
    (hmax : ∀ j ∈ p.vars, j.val ≤ i.val)
    (hdbl : i = Fin.last k ∨ 2*W.slack + W.rise ≤ 2*W.s)
    (hv : ∀ z ∈ t, eval (jet g z) p = 0) : i ∉ p.vars := by
  intro hi
  have hn : p ≠ 0 := by intro h; rw [h] at hi; simp [MvPolynomial.vars] at hi
  have hhi : WeightCap W.wt W.top p := hp.mono (Nat.add_le_add_right (W.wsz i) _)
  obtain ⟨V⟩ := sampleOn hg.toPacket hs hr hn hhi hv
  have hq : WeightCap W.wt W.slack (pderiv i p) := (hp.pd _).mono (by omega)
  by_cases he : gen (pderiv i p) ∈ V.locus
  · have hdg : (gen p).totalDegree < 2130706433 := by
      refine lt_of_le_of_lt ?_ W.small
      apply Finset.sup_le
      intro e hmem
      have hu := (hhi.mapped toGeneric).decrease (fun _ => 1) W.wpos e hmem
      rwa [←Finsupp.degree_eq_weight_one] at hu
    have hn' : gen (pderiv i p) ≠ 0 := by
      rw [gen,←pderiv_map]
      exact active_partial hdg (by rwa [vars_map_of_injective _ injGeneric])
    obtain ⟨j,q,h⟩ := reduce V hn' he hq _ le_rfl
    exact weak_excludeOn hg hs hd h
  have hx : Rule V i p := by
    refine ⟨hp,?_,he,hmax⟩
    intro z hz
    rw [curve_eq hmax]
    exact hv _ (V.sub hz)
  by_cases hsmall : 2*W.slack + W.rise ≤ 2*W.s
  · exact excludeOn (doubled hx hsmall) hg hs hd
  obtain rfl := hdbl.resolve_right hsmall
  have ht : Affine V (Fin.last k) p :=
    ⟨hp,no_deriv hq (W.limit.resolve_right hsmall),hx.vanish,he⟩
  exact excludeOn (top ht) hg hs hd
end Koala73.Slices.Orbit.LakeRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
theorem weight_limit_at {v q w : ℕ} (h : p.totalDegree ≤ q)
    (hw : ∀ e ∈ p.support, e.weight Fin.val ≤ w)
    (hc : W.base*q+W.rise*w ≤ v) :
    WeightCap W.wt v p := by
  intro e he
  have ht := Nat.mul_le_mul_left W.base ((MvPolynomial.le_totalDegree he).trans h)
  have hu := Nat.mul_le_mul_left W.rise (hw e he)
  rw [Finsupp.sum_fintype _ _ (by simp),Finset.mul_sum] at ht
  rw [Finsupp.weight_eq_sum,Finset.mul_sum] at hu
  rw [Finsupp.weight_eq_sum]
  refine le_trans ?_ ((Nat.add_le_add ht hu).trans hc)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro j _
  simp only [Scale.wt,smul_eq_mul]
  exact le_of_eq (by ring)
variable {u : Finset K}
theorem sparseOn (hg : Pond71 r g t a) (hs : u ⊆ t) (hd : a ≤ 131500)
    (hr : W.room u.card) (hbig : 2*W.slack+W.rise ≤ 2*W.s)
    (hp : WeightCap W.wt (W.base + W.slack) p)
    (hv : ∀ z ∈ u, eval (jet g z) p = 0) : p = 0 := by
  by_cases hh : p.vars.Nonempty
  · let j := p.vars.max' hh
    have h₁ : ∀ l ∈ p.vars, l.val ≤ j.val := fun l hl => show l ≤ j from le_max' _ _ hl
    have h₂ : W.base + W.slack ≤ W.wt j + W.slack :=
      Nat.add_le_add_right (Nat.le_add_right ..) _
    exact (highestOn hg hs hd hr (hp.mono h₂) h₁ (Or.inr hbig) hv (max'_mem _ hh)).elim
  have he : p = C (p.coeff 0) :=
    vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hh)
  have hu : 0 < u.card := by
    by_contra! hh
    simp [Scale.room,Nat.eq_zero_of_le_zero hh] at hr
  obtain ⟨z,hz⟩ := card_pos.mp hu
  have hc := hv z hz
  rw [he,eval_C] at hc
  rw [he,hc,map_zero]
def edge : Scale 2 :=
  ⟨1,12,60,66,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
theorem edge_room (hl : 72000000000000 ≤ u.card) : edge.room u.card := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, edge.wt i) hl)
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  decide +kernel
theorem margin {q : Ridge.Trio} (hg : Pond71 r g t a) (hs : u ⊆ t) (hd : a ≤ 131500)
    (hne : q ≠ 0) (ht : q.totalDegree ≤ 48) (hw : WeightCap Fin.val 1 q)
    (hv : ∀ z ∈ u, eval (jet g z) q = 0) : u.card < 72000000000000 := by
  by_contra! h
  exact hne (sparseOn hg hs hd (edge_room h) (by decide)
    (weight_limit_at ht hw (by decide)) hv)
end Koala73.Slices.Orbit.LakeRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
variable {u : Finset K}
theorem top_cut71 (hg : Pond71 r g u a) (hsu : t ⊆ u) (hd : a ≤ 131500)
    (V : Cloud W g t)
    (hp : WeightCap W.wt (W.wt i+W.slack) p)
    (hmax : ∀ j ∈ p.vars, j.val ≤ i.val)
    (hs : 2*W.slack + W.rise ≤ 2*W.s)
    (hv : ∀ z ∈ t, eval (jet g z) p = 0) : i ∉ p.vars := by
  intro hi
  have hhi : WeightCap W.wt W.top p := hp.mono (Nat.add_le_add_right (W.wsz i) _)
  have hq : WeightCap W.wt W.slack (pderiv i p) := (hp.pd _).mono (by omega)
  by_cases he : gen (pderiv i p) ∈ V.locus
  · have hdg : (gen p).totalDegree < 2130706433 := by
      refine lt_of_le_of_lt ?_ W.small
      apply Finset.sup_le
      intro e hmem
      have hu := (hhi.mapped toGeneric).decrease (fun _ => 1) W.wpos e hmem
      rwa [←Finsupp.degree_eq_weight_one] at hu
    have hn' : gen (pderiv i p) ≠ 0 := by
      rw [gen,←pderiv_map]
      exact active_partial hdg (by rwa [vars_map_of_injective _ injGeneric])
    obtain ⟨j,q,h⟩ := reduce V hn' he hq _ le_rfl
    exact weak_excludeOn hg hsu hd h
  have hx : Rule V i p := by
    refine ⟨hp,?_,he,hmax⟩
    intro z hz
    rw [curve_eq hmax]
    exact hv _ (V.sub hz)
  exact excludeOn (doubled hx hs) hg hsu hd
end Koala73.Slices.Orbit.LakeRidge71
end
end

/- LakeCove71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (J Space Series Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
structure Frame where
  wt : J → ℕ
  s : ℕ
  spos : 0 < s
  pos : ∀ i, 0 < wt i
  sz : ∀ i, wt i ≤ 10*s
  small : 10*s < 2130706433
  room : (235900*s)^3*3 < 137187514797812248 * ∏ i, wt i
namespace Frame
variable (W : Frame)
def cost (k : Fin 2) : J → ℕ := fun j => W.wt j * colour group k j
def budget := 235900 * W.s
def Bound {E : Type} [CommRing E] (n : ℕ) (p : Sail.Space E) : Prop :=
  ∀ k : Fin 2, WeightCap (W.cost k) n p
theorem wchar (i : J) : (W.wt i : Generic) ≠ 0 :=
  fun hz => Nat.not_dvd_of_pos_of_lt (W.pos i) ((W.sz i).trans_lt W.small)
    ((CharP.cast_eq_zero_iff _ 2130706433 _).mp hz)
theorem color_cap (k : Fin 2) (i : J) : W.cost k i ≤ 10*W.s := by
  unfold cost colour
  split <;> simp [W.sz]
theorem lift_cost {p : Forms} (h : W.Bound n p) (c : At) :
    ∃ Q : ProductRing, Q.totalDegree ≤ n ∧ seg group Q = pull W.wt c p := by
  exact seg_lift (b := group) (fun i => WeightCap.power (h i) c)
end Frame
structure Grid (W : Frame) (g : Decoders) (t : Finset K) where
  c : At
  T : Finset At
  P : Ideal ProductRing
  dense : Concentrated W.budget (T.image (segPoint group)) P
  projected : ∀ x ∈ T, ∃ z ∈ t, project W.wt c x = atJet g z
end Koala73.Slices.Orbit.LakeCove71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (J Space Series Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {W : Frame}
namespace Grid
variable (V : Grid W g t)
abbrev population := V.T.image (segPoint group)
abbrev sample := sites V.population V.P
def labels : Finset K := t.filter fun z =>
  ∃ x, segPoint group x ∈ V.sample ∧ project W.wt V.c x = atJet g z
theorem sub : V.labels ⊆ t := filter_subset _ _
theorem labelled (y : Seg → Generic) (hy : y ∈ V.sample) :
    ∃ z ∈ V.labels, ∃ x, y = segPoint group x ∧ project W.wt V.c x = atJet g z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  obtain ⟨z,hz,hp⟩ := V.projected x hx
  exact ⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
set_option linter.unusedSectionVars false in
include V in
theorem large : (Fintype.card (Fin 2) : ℚ) < W.budget := by
  rw [Fintype.card_fin]
  exact_mod_cast (show 2 < W.budget by have := W.spos; unfold Frame.budget; omega)
set_option linter.unusedSectionVars false in
include V in
theorem one_lt : 1 < (W.budget : ℚ) := by
  exact_mod_cast (show 1 < W.budget by have := W.spos; unfold Frame.budget; omega)
set_option linter.unusedSectionVars false in
include V in
theorem pay_pos : 0 < (W.budget : ℚ) := by linarith [V.one_lt]
def floor : Ideal (Forms) := V.P.comap (lineLift group)
def locus : Ideal (Forms) := downstairs W.wt V.c V.floor
variable {p : Forms}
theorem identity (h : W.Bound n p) (he : n < W.budget) (hv : ∀ z ∈ V.labels, eval (atJet g z) p = 0) : p ∈ V.locus := by
  obtain ⟨Q,hQ,hq⟩ := W.lift_cost h V.c
  have hm : Q ∈ V.P := by
    refine V.dense.impose V.pay_pos (by decide : 0 < 1) ?_ ?_
    · intro y hy
      obtain ⟨z,hz,x,rfl,hx⟩ := V.labelled y hy
      rw [thick_one,aeval_eq_eval,seg_eval,hq,eval_pull,hx,hv z hz]
    · rw [Nat.cast_one,mul_one]; exact_mod_cast hQ.trans_lt he
  have hm' := V.dense.graph_mod V.one_lt V.large Q
  rw [hq] at hm'
  change lineLift group (pull W.wt V.c p) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hm hm'
theorem dim_locus : dim V.locus = dim V.P := by
  rw [locus,down_dim _ W.pos]
  let g : Forms ⧸ V.floor →ₐ[Generic] ProductRing ⧸ V.P :=
    Ideal.quotientMapₐ V.P (lineLift group) le_rfl
  have hg (p : Forms) : g (Ideal.Quotient.mk V.floor p) =
      Ideal.Quotient.mk V.P (lineLift group p) := rfl
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Ideal.Quotient.mk V.floor (seg group P),?_⟩
    exact (Ideal.Quotient.eq.mpr (V.dense.graph_mod V.one_lt V.large P)).symm
  · intro a b hab
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hg,hg,Ideal.Quotient.eq] at hab
    rw [Ideal.Quotient.eq]
    change lineLift group (u-v) ∈ V.P
    rwa [map_sub]
theorem different (y : K) : ∃ z ∈ V.labels, g z ≠ g y := by
  by_contra! hn
  have hv : 0 < dim V.locus := V.dense.positive.trans_eq V.dim_locus.symm
  obtain ⟨i,hi⟩ := Screen.varying hv (atJet g)
  apply hi y
  apply V.identity (n:=10*W.s)
  · intro k
    exact ((WeightCap.var _).mono (W.color_cap k i)).sub ((WeightCap.const _).mono (by omega))
  · unfold Frame.budget; have := W.spos; omega
  intro z hz
  have he : atJet g z = atJet g y := by funext l; simp [atJet,jet,hn z hz]
  rw [map_sub,eval_X,eval_C,he,sub_self]
end Grid
end Koala73.Slices.Orbit.LakeCove71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (J Space Series Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {W : Frame} {p q : Series}
structure Travel (W : Frame) where
  base : Series
  drift : Series
  step : J → Series
  low : W.Bound (2*W.s) base
  low' : W.Bound (2*W.s) drift
  costs : ∀ i j, WeightCap (W.cost i) (W.cost i j + 2*W.s) (step j)
namespace Travel
variable (M : Travel W)
def field (k : Fin 2) : Motion (W.cost k) (2*W.s) K :=
  ⟨M.base,M.drift,M.step,M.low k,M.low' k,M.costs k⟩
def reader (j : ℕ) : Forms :=
  C (toGeneric (Polynomial.C (j.factorial : K)⁻¹)) *
    Sail.gen ((M.field 0).follow (MvPolynomial.X 0) j)
theorem free (j : ℕ) (i : Fin 2) :
    (M.field 0).follow (MvPolynomial.X 0) j = (M.field i).follow (MvPolynomial.X 0) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Motion.follow,Motion.follow,ih];rfl
theorem read_cost (j : ℕ) : W.Bound (10*W.s+j*(2*W.s)) (M.reader j) := by
  intro k
  rw [reader,M.free j k]
  exact (((M.field k).follow_bound (m:=10*W.s) ((WeightCap.var _).mono (W.color_cap k 0)) j).mapped _).scal _
theorem read_path (h : (M.field 0).Path (jet g z)) (j : ℕ) (hj : j ≤ 131500) :
    eval (atJet g z) (M.reader j) =
      eval (atJet g z) (Sail.gen M.base) ^ j * toGeneric (Polynomial.hasseDeriv j (g z)) := by
  rw [reader,map_mul,eval_C,Sail.to_curve,Motion.follow_apply _ h,eval_X,jet0,Sail.to_curve,
    ←hasse_from_iterate (Early.fac7 (hj.trans_lt (by decide))),map_mul,map_pow,map_mul]
  unfold field
  ring
open Screen LakeScreen71
theorem costed (l : Slots71) :
    W.Bound (width71 (10*W.s) (2*W.s) l) (pack71 (Sail.gen M.base) M.reader l) := by
  cases l with
  | none => exact fun k => (M.low k).mapped _
  | some l => exact M.read_cost l.val
end Travel
end Koala73.Slices.Orbit.LakeCove71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (J Space Series Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {W : Frame} {p q : Series}
def move := LakeRidge71.stride (2 : J)
theorem move_eval (g : Decoders) (z : K) (j : J) (hne : j ≠ 2) :
    eval (jet g z) (move j) = Polynomial.derivative (jet g z j) := by
  have hh : LakeRidge71.curve (2 : J) g z = jet g z := by
    funext j
    rw [LakeRidge71.curve,ite_eq_left (show j.val ≤ (2 : J).val by exact Nat.le_of_lt_succ j.isLt)]
    rfl
  have h := LakeRidge71.stride_eval (2 : J) g z j hne
  rw [hh] at h
  exact h
structure Drive (W : Frame) (p q : Series) : Prop where
  gain : ∀ i, W.cost i 2 = 2 * W.cost i 1
  pace : ∀ i, W.cost i 1 ≤ 2*W.s
  base : ∀ i, WeightCap (W.cost i) (2*W.s-W.cost i 1) p
  far : ∀ i, WeightCap (W.cost i) (W.cost i 2+2*W.s) q
  last : (2:J) ∉ p.vars
namespace Drive
variable (h : Drive W p q)
include h
theorem shift (i : Fin 2) (j : J) :
    WeightCap (W.cost i) (W.cost i j + W.cost i 1) (move j) := by
  rw [move,LakeRidge71.stride]
  split
  next hj =>
    refine ((WeightCap.var (w:=W.cost i) _).scal _).mono ?_
    have he := h.gain i
    fin_cases j
    · exact Nat.le_add_left ..
    · change W.cost i 2 ≤ W.cost i 1 + W.cost i 1;omega
    · contradiction
  exact WeightCap.zero
theorem fee : W.Bound (2*W.s) (along move p) := by
  intro i
  have h₁ := h.base i
  apply ((h₁.via (dotC_support p)).mono (Nat.sub_le ..)).add
  apply WeightCap.sum
  intro j _
  exact (h₁.pd_mul j (h.shift i j)).mono (by have := h.pace i;omega)
def drive (h : Drive W p q) : Travel W where
  base := p
  drift := along move p
  step := fun j => if j=2 then q else p * move j
  low := fun i => (h.base i).mono (Nat.sub_le ..)
  low' := h.fee
  costs := by
    intro i j
    split
    next h₂ => subst j; exact h.far i
    exact ((h.base i).mul (h.shift i j)).mono (by have := h.pace i;omega)
theorem path (he : eval (jet g z) q =
    eval (jet g z) p * Polynomial.derivative (jet g z 2)) :
    ((drive h).field 0).Path (jet g z) := by
  constructor
  · apply LakeRidge71.along_at
    exact fun j hj => move_eval g z j (fun he => h.last (he ▸ hj))
  intro j
  change eval (jet g z) (if j=2 then q else p * move j) = eval (jet g z) p * _
  split
  next h₂ => subst j; exact he
  next h₂ => rw [map_mul,move_eval g z j h₂]
end Drive
end Koala73.Slices.Orbit.LakeCove71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (J Space Series Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
abbrev Quad := MvPolynomial (Fin 4) (Polynomial K)
variable {f : Quad} {q : Series} {b w : ℕ}
theorem total {σ E : Type} [CommRing E] {P : MvPolynomial σ E}
    (h : WeightCap (fun _ => 1) n P) : P.totalDegree ≤ n := by
  apply Finset.sup_le
  intro e he
  have ht := h e he
  rwa [←Finsupp.degree_eq_weight_one] at ht
theorem absent {σ : Type} {P : MvPolynomial σ (Polynomial K)} {j : σ}
    (ht : P.totalDegree < 2130706433) (hd : pderiv j P = 0) : j ∉ P.vars := by
  intro hj
  have hne := active_partial (l:=2130706433) (p:=MvPolynomial.map toGeneric P)
    ((total ((WeightCap.of_total le_rfl).mapped toGeneric)).trans_lt ht)
    (by rwa [vars_map_of_injective _ injGeneric])
  apply hne
  rw [pderiv_map,hd,map_zero]
theorem low_index {l : ℕ} {j : Fin (l+1)} {P : MvPolynomial (Fin (l+1)) (Polynomial K)}
    (ht : P.totalDegree < 2130706433) (hw : WeightCap Fin.val w P)
    (hj : w < j.val) : j ∉ P.vars := by
  apply absent ht
  by_contra hn
  obtain ⟨e,he⟩ := support_nonempty.mpr hn
  have hx : e + Finsupp.single j 1 ∈ P.support := by
    rw [mem_support_iff]
    exact left_ne_zero_of_mul (by rw [←coeff_pderiv]; exact mem_support_iff.mp he)
  have hb := hw _ hx
  rw [map_add,Finsupp.weight_single,one_smul] at hb
  omega
def drop (i : Fin 4) : J := if h : i.val < 3 then ⟨i.val,h⟩ else 0
def shrink : Quad →ₐ[Polynomial K] Series := rename drop
theorem shrink_weight (hw : WeightCap Fin.val w f) : WeightCap Fin.val w (shrink f) := by
  apply hw.substitute shrink.toRingHom
  · intro c
    change WeightCap Fin.val 0 (rename drop (C c))
    rw [rename_C];exact WeightCap.const _
  intro i
  change WeightCap Fin.val i.val (rename drop (MvPolynomial.X i))
  rw [rename_X]
  exact (WeightCap.var (w:=Fin.val) _).mono (by fin_cases i <;> decide)
theorem shrink_degree (h : f.totalDegree ≤ b) : (shrink f).totalDegree ≤ b :=
  (totalDegree_rename_le _ _).trans h
theorem stay (h : (3 : Fin 4) ∉ f.vars) (j : Fin 4) (hj : j ∈ f.vars) :
    (drop j).castSucc = j := by
  have hh : j ≠ 3 := fun he => h (he ▸ hj)
  have hs : j.val < 3 := by fin_cases j <;> first | decide | contradiction
  exact Fin.ext (by simp [drop,hs])
theorem unshrink (h : (3 : Fin 4) ∉ f.vars) :
    rename Fin.castSucc (shrink f) = f := by
  rw [shrink,rename_rename]
  suffices (rename (Fin.castSucc ∘ drop)).toRingHom f = (RingHom.id Quad) f from this
  apply hom_congr_vars ?_ ?_ rfl
  · apply RingHom.ext;intro c;simp
  intro j hj _
  simp [stay h j hj]
theorem shrink_eval (h : (3 : Fin 4) ∉ f.vars) (g : Decoders) (z : K) :
    eval (jet g z) (shrink f) = eval (LakeRidge71.jet g z) f := by
  conv_rhs => rw [←unshrink h,eval_rename]
  rfl
end Koala73.Slices.Orbit.LakeCove71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (J Space Series Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {f : Quad} {q : Series} {b w : ℕ}
structure Fraction (b w : ℕ) (p q : Series) : Prop where
  ne : p ≠ 0
  den : p.totalDegree ≤ b-1
  dlo : WeightCap Fin.val (w-3) p
  num : q.totalDegree ≤ b
  nlo : WeightCap Fin.val w q
def remainder (f : Quad) : Quad := f - MvPolynomial.X 3 * pderiv 3 f
theorem separate (ht : f.totalDegree ≤ b) (hb : b ≤ 48)
    (hw : WeightCap Fin.val w f) (hlo : 3 ≤ w) (hhi : w ≤ 4)
    (h : (3 : Fin 4) ∈ f.vars) :
    Fraction b w (shrink (pderiv 3 f)) (C (-3)*shrink (remainder f)) ∧
    ∀ (g : Decoders) (z : K), eval (LakeRidge71.jet g z) f = 0 →
      eval (jet g z) (C (-3)*shrink (remainder f)) =
        eval (jet g z) (shrink (pderiv 3 f)) * Polynomial.derivative (jet g z 2) := by
  have hd : pderiv 3 f ≠ 0 := fun he => absent (show f.totalDegree < 2130706433 by omega) he h
  have hp : (pderiv 3 f).totalDegree ≤ b-1 := total ((WeightCap.of_total ht).pd 3)
  have ht' : 0 < b := by
    by_contra! hz
    have h0 := degreeOf_le_totalDegree f 3
    exact (mem_vars_iff_degreeOf_ne_zero.mp h) (by omega)
  have hw' : WeightCap Fin.val (w-3) (pderiv 3 f) := hw.pd _
  have hn : (3 : Fin 4) ∉ (pderiv 3 f).vars :=
    low_index (hp.trans_lt (by omega)) hw' (show w-3 < (3 : Fin 4).val by change w-3 < 3;omega)
  have hd' : (remainder f).totalDegree ≤ b := by
    apply total
    exact (WeightCap.of_total ht).sub
      (((WeightCap.var _).mul (WeightCap.of_total hp)).mono (by omega))
  have hw'' : WeightCap Fin.val w (remainder f) :=
    hw.sub (((WeightCap.var _).mul hw').mono (by change 3+(w-3) ≤ w;omega))
  have hn' : (3 : Fin 4) ∉ (remainder f).vars := by
    apply absent (hd'.trans_lt (by omega))
    rw [remainder,map_sub,pderiv_mul,pderiv_X_self,pderiv_eq_zero_of_notMem_vars hn]
    ring
  constructor
  · refine ⟨?_,shrink_degree hp,shrink_weight hw',total ?_,(shrink_weight hw'').scal _⟩
    · intro he
      apply hd
      rw [←unshrink hn,he,map_zero]
    · exact (WeightCap.of_total (shrink_degree hd')).scal _
  intro g z hz
  rw [map_mul,eval_C,shrink_eval hn',shrink_eval hn,remainder,map_sub,map_mul,eval_X,hz]
  have hv : Polynomial.derivative (jet g z 2) = 3 * LakeRidge71.jet g z (3 : Fin 4) := by
    have h1 := DFunLike.congr_fun (Polynomial.hasseDeriv_comp 1 2) (g z)
    rw [Polynomial.hasseDeriv_one,add_comm 1,Nat.choose_one_right] at h1
    rw [LinearMap.comp_apply,LinearMap.smul_apply,nsmul_eq_mul] at h1
    norm_num at h1
    exact h1
  rw [hv]
  ring
end Koala73.Slices.Orbit.LakeCove71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (J Space Series Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {f : Quad} {q : Series} {b w : ℕ}
variable {W : Frame} {p : Series}
structure Price (W : Frame) (b w : ℕ) : Prop where
  gain : ∀ i, W.cost i 2 = 2 * W.cost i 1
  pace : ∀ i, W.cost i 1 ≤ 2*W.s
  x : ∀ j, W.cost 0 j ≤ W.wt 0 * 1
  y : ∀ j, W.cost 1 j ≤ W.wt 1 * j.val
  dx : W.wt 0 * (b-1) ≤ 2*W.s-W.cost 0 1
  dy : W.wt 1 * (w-3) ≤ 2*W.s-W.cost 1 1
  nx : W.wt 0 * b ≤ W.cost 0 2+2*W.s
  ny : W.wt 1 * w ≤ W.cost 1 2+2*W.s
  hi : b ≤ 48
  cap : w ≤ 4
  lo : 3 ≤ w
end Koala73.Slices.Orbit.LakeCove71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (J Space Series Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {W : Frame} {p q : Series}
variable {N : ℕ}
def allowsRest (W : Frame) (N : ℕ) : Prop :=
  W.budget^3 * 3 < N * ∏ i, W.wt i
theorem sampleRest (W : Frame) (hw : allowsRest W N) (hg : Pond71 r g t a) (hs : u ⊆ t)
    (hl : N ≤ u.card) : Nonempty (Grid W g u) := by
  obtain ⟨c,T,hT,hproj⟩ := full_fibres W.pos W.wchar (u.image (atJet g))
  rw [card_image_of_injOn ((Sail.injective hg.toPacket).mono
    (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hT
  let p : ℕ → ℚ := fun i => (W.budget : ℚ)^i
  have hbudget : 0 < W.budget := Nat.mul_pos (by decide) W.spos
  have hp (i : ℕ) : 0 < p i := by unfold p;positivity
  have hc : W.budget^3 * 3 < T.card := by
    rw [hT]
    exact Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_right _ hl)
  obtain ⟨P,hcl,_⟩ := Sail.bill.choose (T:=T) (p:=p) (by simp [p]) hp
    (by rw [Sail.axis_size];unfold p;exact_mod_cast hc)
  refine ⟨⟨c,T,P,⟨p,hp,?_,hcl⟩,?_⟩⟩
  · unfold p
    rw [←pow_succ,Nat.sub_add_cancel hcl.positive]
  · intro x hx
    obtain ⟨z,hz,he⟩ := mem_image.mp (hproj x hx)
    exact ⟨z,hz,he.symm⟩
namespace Travel
variable (M : Travel W)
open Screen
theorem capRest (hw : allowsRest W N) (hg : Pond71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t)
    (hv : ∀ z ∈ u, (M.field 0).Path (jet g z))
    (hn : ∀ z ∈ u, eval (jet g z) M.base ≠ 0) : u.card < N := by
  by_contra! hl
  obtain ⟨V⟩ := sampleRest W hw hg hs hl
  have hc : OnCurve (atJet g) g V.labels (Sail.gen M.base) M.reader 131500 :=
    fun z hz _ hj => M.read_path (hv z (V.sub hz)) _ hj
  choose F hf he using fun l => W.lift_cost (M.costed l) V.c
  have hx (y : At) (z : K) (hy : project W.wt V.c y = atJet g z) (l : LakeScreen71.Slots71) :
      eval (segPoint group y) (F l) = LakeScreen71.coords71 (atJet g) (Sail.gen M.base) M.reader z l := by
    rw [seg_eval,he,eval_pull,hy]
    rfl
  apply LakeScreen71.by_lift71 hg.toPacket hd hg.full (V.sub.trans hs) hc (s:=W.s) W.spos le_rfl le_rfl
    _ V.dense (by simp [Frame.budget]) hf
  · intro v hh
    obtain ⟨z,hz,y,rfl,hy⟩ := V.labelled v hh
    exact ⟨z,hz,hx y z hy⟩
  · intro z hz
    obtain ⟨y,hy,hy'⟩ := (mem_filter.mp hz).2
    exact ⟨_,hy,hx y z hy'⟩
  · intro y
    obtain ⟨z,hz,hne⟩ := V.different y
    refine ⟨z,mem_filter.mpr ⟨hz,?_⟩,hne⟩
    rw [Sail.to_curve]; exact (map_ne_zero_iff _ injGeneric).mpr (hn z (V.sub hz))
end Travel
namespace Drive
variable (h : Drive W p q)
include h
theorem rejectRest (hr : allowsRest W N) (hg : Pond71 r g t a) (hd : a ≤ 131500) (hsu : u ⊆ t) (hl : N + 72000000000000 ≤ u.card)
    (hne : p ≠ 0) (ht : p.totalDegree ≤ 48) (hw : WeightCap Fin.val 1 p)
    (hv : ∀ z ∈ u, eval (jet g z) q =
      eval (jet g z) p * Polynomial.derivative (jet g z 2)) : False := by
  let U := u.filter fun z => eval (jet g z) p = 0
  have hu := LakeRidge71.margin (u:=U) hg ((filter_subset _ _).trans hsu) hd hne ht hw
    (fun z hz => (mem_filter.mp hz).2)
  have he : (u \ U).card < N := by
    apply Travel.capRest (drive h) hr hg hd (show u \ U ⊆ t from sdiff_subset.trans hsu)
    · exact fun z hz => h.path (hv _ (mem_sdiff.mp hz).1)
    · exact fun z hz he => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩)
  rw [card_sdiff_of_subset (show U ⊆ u from filter_subset _ _)] at he
  omega
end Drive
variable {f : Quad} {b w : ℕ}
theorem Fraction.avoidRest (hr : allowsRest W N) (h : Fraction b w p q) (hs : Price W b w)
    (hg : Pond71 r g t a) (hd : a ≤ 131500) (hsu : u ⊆ t) (hl : N + 72000000000000 ≤ u.card)
    (hv : ∀ z ∈ u, eval (jet g z) q =
      eval (jet g z) p * Polynomial.derivative (jet g z 2)) : False := by
  have hw : WeightCap Fin.val 1 p := h.dlo.mono (by have := hs.cap;omega)
  have ht : p.totalDegree ≤ 48 := h.den.trans ((Nat.sub_le ..).trans hs.hi)
  have hh : Drive W p q := by
    refine ⟨hs.gain,hs.pace,?_,?_,low_index (ht.trans_lt (by decide)) hw (by decide)⟩
    · intro i
      fin_cases i
      · exact (((WeightCap.of_total h.den).scale _).decrease _ hs.x).mono hs.dx
      · exact ((h.dlo.scale _).decrease _ hs.y).mono hs.dy
    intro i
    fin_cases i
    · exact (((WeightCap.of_total h.num).scale _).decrease _ hs.x).mono hs.nx
    · exact ((h.nlo.scale _).decrease _ hs.y).mono hs.ny
  exact hh.rejectRest hr hg hd hsu hl h.ne ht hw hv
def edgeRest : LakeRidge71.Scale 2 :=
  ⟨1,2,23,24,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
theorem roomRest (hl : 1000000000000000 ≤ u.card) : edgeRest.room u.card := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, edgeRest.wt i) hl)
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  decide +kernel
theorem blockedRest (hN : 1000000000000000 ≤ N) (hb : b≤16) (hi : w≤4) (hr : allowsRest W N) (hs : Price W b w) (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hsu : u ⊆ t) (hl : N + 72000000000000 ≤ u.card)
    (ht : f.totalDegree ≤ b) (hw : WeightCap Fin.val w f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0) : f = 0 := by
  by_cases hj : (3 : Fin 4) ∈ f.vars
  · obtain ⟨h,he⟩ := separate ht hs.hi hw hs.lo hs.cap hj
    exact (h.avoidRest hr hs hg hd hsu hl fun z hz => he _ _ (hv z hz)).elim
  have he : shrink f = 0 := by
    apply LakeRidge71.sparseOn hg hsu hd (roomRest (by omega : 1000000000000000 ≤ u.card)) (by decide)
      (LakeRidge71.weight_limit_at (shrink_degree (ht.trans hb)) (shrink_weight (hw.mono hi)) (by decide))
    intro z hz
    exact (shrink_eval hj g z).trans (hv z hz)
  rw [← unshrink hj,he,map_zero]
def restA : Frame :=
  ⟨![2,28,56],14,by decide,by intro i;fin_cases i <;> decide,
    by intro i;fin_cases i <;> decide,by decide,
    by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel⟩
theorem restA_price : Price restA 14 3 := by
  constructor
  all_goals try (intro i;fin_cases i)
  all_goals norm_num [Frame.cost,colour,group,restA,Fin.ext_iff,J]
theorem restA_limit (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hsu : u ⊆ t) (hl : 34531829982375001 ≤ u.card)
    (ht : f.totalDegree ≤ 14) (hw : WeightCap Fin.val 3 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0) : f = 0 :=
  blockedRest (N:=34459829982375001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    restA_price hg hd hsu hl ht hw hv
def restB : Frame :=
  ⟨![2,7,14],7,by decide,by intro i;fin_cases i <;> decide,
    by intro i;fin_cases i <;> decide,by decide,
    by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel⟩
theorem restB_price : Price restB 7 4 := by
  constructor
  all_goals try (intro i;fin_cases i)
  all_goals norm_num [Frame.cost,colour,group,restB,Fin.ext_iff,J]
end Koala73.Slices.Orbit.LakeCove71
end
end

/- LakeAux71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 36000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeAux71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71
open scoped Polynomial Classical
abbrev J := Fin (3+1)
abbrev At := J → Generic
variable {r : I → K} {g : Decoders} {t u : Finset K} {a n j B H : ℕ}
variable {W : LakeRidge71.Scale 3} {T : Finset At} {c : At} {P : Ideal Forms}
variable {q : Forms} {b : ℕ}
theorem fee (W : LakeRidge71.Scale 3) (hc : cap H B q) :
    WeightCap W.wt (W.base*B + W.rise*H) q := by
  intro e he
  have ht := Nat.mul_le_mul_left W.base (hc.1 e he)
  have hu := Nat.mul_le_mul_left W.rise (hc.2 e he)
  rw [Finsupp.weight_eq_sum,Finset.mul_sum] at ht hu
  rw [Finsupp.weight_eq_sum]
  refine le_trans ?_ (Nat.add_le_add ht hu)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [LakeRidge71.Scale.wt,smul_eq_mul]
  exact le_of_eq (by ring)
theorem force (hi : Concentrated (b:ℚ) T P) (hb : 0 < b)
    (hT : ∀ x ∈ T, project W.wt c x ∈ u.image (strand 3 g)) (hs : u ⊆ t)
    (hc : cap H B q) (hv : ∀ z ∈ t, q ∈ thick (strand 3 g z) (j+1))
    (hn : W.base*B + W.rise*H < b*(j+1)) :
    q ∈ downstairs W.wt c P := by
  change pull W.wt c q ∈ P
  apply hi.impose (by positivity) (Nat.succ_pos j)
  · intro x hx
    obtain ⟨z,hz,he⟩ := mem_image.mp (hT _ (mem_filter.mp hx).1)
    apply thick_pull
    rw [←he]
    exact hv z (hs hz)
  exact_mod_cast ((fee W hc).fee c).trans_lt hn
end Koala73.Slices.Orbit.LakeAux71
end
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 37000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeAux71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k l B H C D b e : ℕ}
variable {W : LakeRidge71.Scale 3} {T : Finset At} {c : At} {P : Ideal Forms}
variable {q f h : Forms}
theorem upper (hT : ∀ x ∈ T, project W.wt c x ∈ u.image (strand 3 g)) (hs : u ⊆ t)
    (hi : Concentrated (UpperSelect71.expense b W.budget e (dim P) : ℚ) T P)
    (hlarge : 3 ≤ dim P)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ z ∈ u, q ∈ thick (strand 3 g z) (k+1))
    (hn : W.base*B + W.rise*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : W.base*8082 + W.rise*3300 < b*(l+1))
    (ho : ∀ v, Prime v → Filtration.common (strand 3 g '' (t:Set K)) 3300 8082 (l+1) v → v ∣ h)
    (hout : ∀ z ∈ u, eval (strand 3 g z) h ≠ 0) : False := by
  let R := downstairs W.wt c P
  have hr : dim R = dim P := down_dim _ W.wpos _
  have hrate : e ≤ UpperSelect71.expense b W.budget e (dim P) := by
    unfold UpperSelect71.expense; split_ifs <;> omega
  have hq' : q ∈ R := force hi (he.trans_le hrate) hT (Subset.refl u) hc hv
    (hn.trans_le (Nat.mul_le_mul_right _ hrate))
  have h3 : dim P = 3 := by
    have hle := natDegree_affineHilbertPolynomial_le_of_mem hq hq'
    rw [show Nat.card J = 4 by simp [J]] at hle
    change dim R ≤ 4-1 at hle
    omega
  rw [show UpperSelect71.expense b W.budget e (dim P) = b by simp [h3,UpperSelect71.expense]] at hi
  have hprime : R.IsPrime := prime_down hi.prime
  obtain ⟨v,hv',hp⟩ := top_factor hprime hq hq' (by rw [hr,h3];simp)
  have hdiv : v ∣ h := by
    apply ho v hv'
    intro Q hcap hthick
    exact (hp _).mp (force hi (he.trans_le hb) hT hs hcap
      (fun z hz => hthick _ ⟨z,hz,rfl⟩) hl)
  have hmem : pull W.wt c h ∈ P := (hp _).mpr hdiv
  have hem : (1 : Forms) ∈ P := by
    have hb' := he.trans_le hb
    apply hi.impose (by positivity) (by decide : 0 < 1)
    · intro x hx
      obtain ⟨z,hz,he⟩ := mem_image.mp (hT x (mem_filter.mp hx).1)
      have hx' := mem_zeroLocus_iff.mp (mem_filter.mp hx).2 _ hmem
      rw [aeval_eq_eval,eval_pull,←he] at hx'
      exact (hout z hz hx').elim
    simp; positivity
  apply hi.prime.ne_top
  apply top_unique
  intro q _
  simpa using P.mul_mem_left q hem
end Koala73.Slices.Orbit.LakeAux71
end
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCount71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k l B H C D b e n : ℕ}
variable {q f h : Forms}
def frame (n : ℕ) (hn : 27≤n) (hu : n≤300) : LakeRidge71.Scale 3 :=
  ⟨1,5,n-16,n-13,by decide,by omega,by omega,.inr (by omega),by omega,by omega,by decide⟩
def lower (n : ℕ) (hn : 27≤n) (hu : n≤300) : LakeRidge71.Scale 2 :=
  ⟨1,5,n,n+3,by decide,by omega,by omega,.inr (by omega),by omega,by omega,by decide⟩
theorem product (hn : 27≤n) (hu : n≤300) :
    ∏ i, (frame n hn hu).wt i = 1056 := by
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  rfl
theorem room (hn : 27≤n) (hu : n≤300)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*e)
    (hx : 235900*(n-13)*(235900*(n-13))*b*e < u.card * 1056) :
    (lower n hn hu).room u.card := by
  have h := Nat.mul_le_mul_left (235900*235900) hp
  unfold LakeRidge71.Scale.room
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  simp only [allowance,LakeRidge71.Scale.rate,lower,LakeRidge71.Scale.top, Nat.reduceAdd,ite_true,
    show ¬(1:ℕ)=3 by decide,show ¬(2:ℕ)=3 by decide,ite_false]
  change 1*(235900*(n+3))*(235900*(n+3))*(1+2*5+n+1) < u.card * 66
  nlinarith only [h,hx]
end Koala73.Slices.Orbit.LakeCount71
end
end
