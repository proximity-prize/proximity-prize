import ProximityPrize.SubmissionLower.Tiny7101

/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false

namespace Koala73.Slices.Orbit
open Koala73.Protocol
structure Glen7101 (r : I → K) (g : Decoders) (t : Finset K) (a : ℕ) : Prop extends Sprig7101 r g t a where
  full : ∀ z ∈ t, 178460 ≤ (marks r (g z)).card
end Koala73.Slices.Orbit
/- MereRidge7101 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge7101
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
def rate (i : ℕ) := if i=k+1 then W.top+1 else 227800*W.s
def budget := 227800*W.s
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
end Koala73.Slices.Orbit.MereRidge7101
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge7101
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
end Koala73.Slices.Orbit.MereRidge7101
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge7101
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
end Koala73.Slices.Orbit.MereRidge7101
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge7101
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
end Koala73.Slices.Orbit.MereRidge7101
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge7101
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
end Koala73.Slices.Orbit.MereRidge7101
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge7101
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
end Koala73.Slices.Orbit.MereRidge7101
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge7101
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
end Koala73.Slices.Orbit.MereRidge7101
end
end

/- MereBridge71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge7101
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
theorem glen_injective (h : Sprig7101 r g t a) : Set.InjOn (atJet (k:=k) g) (t : Set K) := by
  intro x hx y hy he
  have hv : toGeneric (jet g x (0 : J)) = toGeneric (jet g y (0 : J)) := congrFun he 0
  rw [jet0,jet0] at hv
  exact h.inj hx hy (injGeneric hv)
theorem glen_selectOn (h : Sprig7101 r g u a) (hs : t ⊆ u) (hr : W.room t.card) :
    ∃ j, 0 < j ∧ j ≤ k+1 ∧ ∃ V : SpaceSample W g t (W.rate j), dim V.P = j := by
  obtain ⟨c,T,hT,hp⟩ := full_fibres W.wpos W.wchar (t.image (atJet g))
  have hJ : Nat.card J = k+1 := by simp
  have hc : allowance W.rate (Nat.card J) < T.card := by
    rw [hJ,hT,card_image_of_injOn ((glen_injective h).mono (show (t : Set K) ⊆ (u : Set K) from fun _ hz => hs hz))]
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
theorem glen_sampleOn (h : Sprig7101 r g u a) (hs : t ⊆ u) (hr : W.room t.card) {p : Series}
    (hn : p ≠ 0) (hc : WeightCap W.wt W.top p) (hv : ∀ z ∈ t, eval (jet g z) p = 0) :
    Nonempty (Cloud W g t) := by
  obtain ⟨j,hp,hs,V,hj⟩ := glen_selectOn h hs hr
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
theorem glen_excludeOn (h : Witness V i p) (hg : Glen7101 r g u a) (hs : t ⊆ u) (hd : a ≤ 131072) : False := by
  let G := fun j => reader h j j
  have hv : Screen.OnCurve (atJet g) g V.labels (gate i p) G 131072 :=
    fun _ hz _ hj => reader_apply h le_rfl (hj.trans_lt (by decide)) hz
  apply MereScreen7101.ban71 hg.toSprig7101 hd hg.full (fun _ hz => hs (V.sub hz)) hv (s := W.s) (m := W.base+k*W.rise) (n := 2*W.s)
    W.s_pos W.width le_rfl W.wsz (gate_cost h) (fun l _ => reader_cost h le_rfl)
    V.dense (by simp [Scale.budget]) W.wpos (c:=V.c) _ (fun _ hq _ hx => V.on hq hx)
    (gate_active h)
  intro y hy
  obtain ⟨z,hz,hx⟩ := V.proj y (mem_filter.mp hy).1
  exact ⟨z,mem_filter.mpr ⟨hz,y,hy,hx⟩,hx⟩
theorem weak_glen_excludeOn (hg : Glen7101 r g u a) (hs : t ⊆ u) (hd : a ≤ 131072)
    (h : Regular V i p) : False := by
  rcases W.limit with hb|hsmall
  · let l : J := ⟨i.val+1,Nat.succ_lt_succ (h.next_index hb)⟩
    exact glen_excludeOn (carry h (l:=l) rfl) hg hs hd
  have he : Rule V i p := by
    refine ⟨h.cap.mono (Nat.le_add_left ..),?_,h.diff,h.last⟩
    intro z hz
    rw [curve_eq h.last]
    have hu := V.on h.zero hz
    rw [to_curve] at hu
    exact (map_eq_zero_iff _ injGeneric).mp hu
  exact glen_excludeOn (doubled he hsmall) hg hs hd
theorem glen_highestOn (hg : Glen7101 r g u a) (hs : t ⊆ u) (hd : a ≤ 131072) (hr : W.room t.card)
    (hp : WeightCap W.wt (W.wt i+W.slack) p)
    (hmax : ∀ j ∈ p.vars, j.val ≤ i.val)
    (hdbl : i = Fin.last k ∨ 2*W.slack + W.rise ≤ 2*W.s)
    (hv : ∀ z ∈ t, eval (jet g z) p = 0) : i ∉ p.vars := by
  intro hi
  have hn : p ≠ 0 := by intro h; rw [h] at hi; simp [MvPolynomial.vars] at hi
  have hhi : WeightCap W.wt W.top p := hp.mono (Nat.add_le_add_right (W.wsz i) _)
  obtain ⟨V⟩ := glen_sampleOn hg.toSprig7101 hs hr hn hhi hv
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
    exact weak_glen_excludeOn hg hs hd h
  have hx : Rule V i p := by
    refine ⟨hp,?_,he,hmax⟩
    intro z hz
    rw [curve_eq hmax]
    exact hv _ (V.sub hz)
  by_cases hsmall : 2*W.slack + W.rise ≤ 2*W.s
  · exact glen_excludeOn (doubled hx hsmall) hg hs hd
  obtain rfl := hdbl.resolve_right hsmall
  have ht : Affine V (Fin.last k) p :=
    ⟨hp,no_deriv hq (W.limit.resolve_right hsmall),hx.vanish,he⟩
  exact glen_excludeOn (top ht) hg hs hd
end Koala73.Slices.Orbit.MereRidge7101
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge7101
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
theorem glen_sparseOn (hg : Glen7101 r g t a) (hs : u ⊆ t) (hd : a ≤ 131072)
    (hr : W.room u.card) (hbig : 2*W.slack+W.rise ≤ 2*W.s)
    (hp : WeightCap W.wt (W.base + W.slack) p)
    (hv : ∀ z ∈ u, eval (jet g z) p = 0) : p = 0 := by
  by_cases hh : p.vars.Nonempty
  · let j := p.vars.max' hh
    have h₁ : ∀ l ∈ p.vars, l.val ≤ j.val := fun l hl => show l ≤ j from le_max' _ _ hl
    have h₂ : W.base + W.slack ≤ W.wt j + W.slack :=
      Nat.add_le_add_right (Nat.le_add_right ..) _
    exact (glen_highestOn hg hs hd hr (hp.mono h₂) h₁ (Or.inr hbig) hv (max'_mem _ hh)).elim
  have he : p = C (p.coeff 0) :=
    vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hh)
  have hu : 0 < u.card := by
    by_contra! hh
    simp [Scale.room,Nat.eq_zero_of_le_zero hh] at hr
  obtain ⟨z,hz⟩ := card_pos.mp hu
  have hc := hv z hz
  rw [he,eval_C] at hc
  rw [he,hc,map_zero]
end Koala73.Slices.Orbit.MereRidge7101
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.MereRidge7101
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
theorem glen_top_cut71 (hg : Glen7101 r g u a) (hsu : t ⊆ u) (hd : a ≤ 131072)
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
    exact weak_glen_excludeOn hg hsu hd h
  have hx : Rule V i p := by
    refine ⟨hp,?_,he,hmax⟩
    intro z hz
    rw [curve_eq hmax]
    exact hv _ (V.sub hz)
  exact glen_excludeOn (doubled hx hs) hg hsu hd
end Koala73.Slices.Orbit.MereRidge7101
end
end

