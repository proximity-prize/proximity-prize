-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary010

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- DuneScreen71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.DuneScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
theorem pair_bound71 (hg : Packet r g t a) (hd : a ≤ 131247)
    {y : K} (hz : z ∈ t) (hy : y ∈ t) (hne : y ≠ z) :
    (marks r (g z) ∩ marks r (g y)).card ≤ 131247 := by
  have hp : (marks r (g z) ∩ marks r (g y)).card ≤ (g z - g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (fun he => hne (hg.inj hy hz he.symm))) P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
      (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
  exact hp.trans ((Polynomial.natDegree_sub_le ..).trans
    ((max_le (hg.degree _ hz) (hg.degree _ hy)).trans hd))
theorem except_one71 (hg : Packet r g t a) (hd : a ≤ 131247) :
    ∃ y : K, ∀ z ∈ t, z ≠ y → (marks r (g z)).card ≤ 197000 := by
  by_cases h : ∃ y ∈ t, 197000 < (marks r (g y)).card
  · obtain ⟨y,hy,hμ⟩ := h
    refine ⟨y,fun z hz hne => ?_⟩
    have hp := pair_bound71 hg hd hy hz hne
    have hs := card_le_univ (marks r (g y) ∪ marks r (g z))
    rw [IRSProfile.card_index] at hs
    have ht := card_union_add_card_inter (marks r (g y)) (marks r (g z))
    omega
  push Not at h
  exact ⟨0,fun z hz _ => h z hz⟩
theorem on_marks71 (hg : Packet r g t a) (hd : a ≤ 131247) (hs : u ⊆ t)
    (hc : OnCurve x g u B G 131247) (hz : z ∈ u) (hb : eval (x z) B ≠ 0) (i : I) :
    eval (x z) (tests 131247 shift (baseF ∘ r) B G i) = 0 ↔ i ∈ marks r (g z) := by
  change eval (x z) (readErrors _ r B G i) = 0 ↔ _
  rw [value hc hz ((hg.degree _ (hs hz)).trans hd),mul_eq_zero,
    (map_eq_zero_iff _ baseF.injective),sub_eq_zero,marks,mem_filter]
  simp only [mem_univ,true_and,(pow_ne_zero _ hb),false_or]
end Koala73.Slices.Orbit.DuneScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.DuneScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
theorem no_distribution71 (hg : Packet r g t a) (hd : a ≤ 131247) (hfull : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (hs : u ⊆ t)
    (hc : OnCurve x g u B G 131247)
    (hμ : 0 < s) (hm : m ≤ 10*s) (hn : n ≤ 2*s)
    (hB : WeightCap v n B) (hG : ∀ l ≤ 131247, WeightCap v (m+l*n) (G l))
    (hp : P.IsPrime) (hon : ∀ q ∈ P, ∀ z ∈ u, eval (x z) q = 0)
    (hb : B ∉ P) (i : J) (hi : v i ≤ m) (hv : ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P)
    (W : Weights u x v P 262144) (hw : 234600*(s : ℚ) ≤ W.total) : False := by
  obtain ⟨y,hy⟩ := except_one71 hg hd
  let c := u.filter fun z => eval (x z) B ≠ 0 ∧ z ≠ y
  have hu : c ⊆ u := filter_subset _ _
  have hf (z : K) (hz : z ∈ c) : eval (x z) B ≠ 0 ∧ z ≠ y := (mem_filter.mp hz).2
  have h : Dune71.Codes c univ (fun z => marks r (g z)) := by
    refine ⟨by rw [card_univ,IRSProfile.card_index],fun _ _ => subset_univ _,
      fun z hz => hfull _ (hs (hu hz)),fun z hz => hy z (hs (hu hz)) (hf z hz).2,
      fun z hz z' hz' hne => pair_bound71 hg hd (hs (hu hz)) (hs (hu hz')) hne⟩
  have hL (z : K) : WeightCap v m (MvPolynomial.X i - C (x z i)) :=
    ((WeightCap.var (w := v) _).mono hi).sub ((WeightCap.const _).mono (Nat.zero_le _))
  have hh : B * (MvPolynomial.X i - C (x y i)) ∉ P :=
    fun hh => (hv y) ((hp.mem_or_mem hh).resolve_left hb)
  let D := W.trim hu
  have hs' : (1 : ℚ) ≤ s := by exact_mod_cast hμ
  have hm' : (m : ℚ) ≤ 10*s := by exact_mod_cast hm
  have hn' : (n : ℚ) ≤ 2*s := by exact_mod_cast hn
  have ht : 234500*(s : ℚ) ≤ D.total := by
    have hq := W.retain hu (by decide) hh (hB.mul (hL y)) (by
      intro z hz hu'
      rw [map_mul,map_sub,eval_X,eval_C]
      by_cases he : eval (x z) B = 0
      · rw [he,zero_mul]
      have hzy : z = y := by
        by_contra hne
        exact hu' (mem_filter.mpr ⟨hz,he,hne⟩)
      rw [hzy,sub_self,mul_zero])
    change W.total - ((↑(n+m) : ℚ)+1) ≤ D.total at hq
    push_cast at hq
    linarith only [hw,hq,hs',hm',hn']
  have ha (z : K) (hz : z ∈ c) : 1000*D.m z ≤ D.total := by
    have he := D.atom (by decide) (hv z) (hL z) hz (by rw [map_sub,eval_X,eval_C,sub_self])
    linarith only [he,ht,hs',hm']
  exact D.contradiction_dune71 h hμ hm hn ht ha shift (baseF ∘ r) shift_inj (fun i _ => shift_ne i)
    (fun z hz => (hf z hz).1) (fun q hq z hz => hon _ hq _ (hu hz))
    (fun z hz i _ => on_marks71 hg hd hs hc (hu hz) (hf _ hz).1 i) hB hG
end Koala73.Slices.Orbit.DuneScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.DuneScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
end Koala73.Slices.Orbit.DuneScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.DuneScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
abbrev Slots71 := Option (Fin (131247+1))
def width71 (m n : ℕ) : Slots71 → ℕ
  | none => n
  | some l => m + l.val*n
def pack71 (B : Forms J) (G : ℕ → Forms J) : Slots71 → Forms J
  | none => B
  | some l => G l.val
def slot71 (l : ℕ) : Slots71 := some ⟨min l 131247,Nat.lt_succ_of_le (min_le_right _ _)⟩
def coords71 (x : K → J → Generic) (B : Forms J) (G : ℕ → Forms J) (z : K) (i : Slots71) :=
  eval (x z) (pack71 B G i)
theorem pack_slot71 (hl : m ≤ 131247) : pack71 B G (slot71 m) = G m := by
  simp only [slot71,pack71,min_eq_left hl]
theorem price_slot71 (m n : ℕ) (l : ℕ) : width71 m n (slot71 l) ≤ m + l*n := by
  simp only [slot71,width71]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_left _ _)) _
theorem from_coordinates71 (hc : OnCurve x g u B G 131247) :
    OnCurve (coords71 x B G) g u (MvPolynomial.X none)
      (fun l => MvPolynomial.X (slot71 l)) 131247 := by
  intro z hz l hl
  rw [eval_X,eval_X,coords71,coords71,pack_slot71 hl]
  exact hc z hz l hl
theorem moves71 (hc : OnCurve x g u B G 131247) (hz : z ∈ u) :
    coords71 x B G z (slot71 0) = toGeneric (g z) := by
  rw [coords71,pack_slot71 (by decide),hc z hz _ (by decide)]
  simp
end Koala73.Slices.Orbit.DuneScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.DuneScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
theorem by_lift71 {σ : Type} [Finite σ] {s : ℕ}
    (hg : Packet r g t a) (hd : a ≤ 131247) (hfull : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (hs : u ⊆ t)
    (hc : OnCurve x g u B G 131247)
    (hμ : 0 < s) (hm : m ≤ 10*s) (hn : n ≤ 2*s)
    (hv : ∀ y, ∃ z ∈ sees x B u, g z ≠ g y)
    {T : Finset (σ → Generic)} {P : Ideal (Forms σ)} {b : ℚ} {F : Slots71 → Forms σ}
    (h : Concentrated b T P) (hb : 234600*(s : ℚ) ≤ b)
    (hf : ∀ i, (F i).totalDegree ≤ width71 m n i)
    (hj : ∀ x₀ ∈ sites T P, ∃ z ∈ u, ∀ i, eval x₀ (F i) = coords71 x B G z i)
    (hr : ∀ z ∈ u, ∃ x₀ ∈ sites T P, ∀ i, eval x₀ (F i) = coords71 x B G z i) : False := by
  let Q : Ideal (Forms Slots71) := P.comap (aeval (R:=Generic) F).toRingHom
  have hon (q : Forms Slots71) (hq : q ∈ Q) (z : K) (hz : z ∈ u) :
      eval (coords71 x B G z) q = 0 := by
    obtain ⟨x₀,hX,hX'⟩ := hr z hz
    rw [←mapped_eval hX',←aeval_eq_eval]
    exact (mem_filter.mp hX).2 _ hq
  obtain ⟨W,hW⟩ := h.mapped_weights (lt_of_lt_of_le (by positivity) hb) 262144 hf hj
  apply no_distribution71 hg hd hfull hs (from_coordinates71 hc) hμ hm hn
    (WeightCap.var (w := width71 m n) none)
    (fun l _ => (WeightCap.var (w := width71 m n) _).mono (price_slot71 m n l))
    (h.prime.comap _) hon _ (slot71 0) (by exact (price_slot71 m n 0).trans (by simp)) _
    W (hb.trans_eq hW.symm)
  · intro he
    obtain ⟨z,hz,_⟩ := hv 0
    obtain ⟨hz,hnz⟩ := mem_filter.mp hz
    have h0 := hon _ he _ hz
    rw [eval_X] at h0
    exact hnz h0
  · intro y he
    obtain ⟨z,hz,_⟩ := hv y
    have hz' := (mem_filter.mp hz).1
    obtain ⟨z',hz₁,hne⟩ := hv z
    have hz₂ := (mem_filter.mp hz₁).1
    have h0 := hon _ he _ hz'
    have h1 := hon _ he _ hz₂
    rw [map_sub,eval_X,eval_C,moves71 hc hz'] at h0
    rw [map_sub,eval_X,eval_C,moves71 hc hz₂] at h1
    exact hne (injGeneric ((sub_eq_zero.mp h1).trans (sub_eq_zero.mp h0).symm))
end Koala73.Slices.Orbit.DuneScreen71
end
end

/- DunePack71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Dune71
open MvPolynomial Finset Filter
open scoped Classical
abbrev J := Fin 4
abbrev Vec := J →₀ ℕ
variable {n a b c d : ℕ}
def vec (a b c d : ℕ) : Vec := Finsupp.equivFunOnFinite.symm ![a,b,c,d]
theorem deg (x : Vec) : x.degree = x 0 + x 1 + x 2 + x 3 := by
  rw [Finsupp.degree_eq_sum]
  simp [J,Fin.sum_univ_succ]
  omega
theorem wt (x : Vec) : Finsupp.weight Fin.val x = x 1+2*x 2+3*x 3 := by
  rw [Finsupp.weight_eq_sum]
  simp [J,Fin.sum_univ_succ,smul_eq_mul]
  omega
theorem eta (x : Vec) : vec (x 0) (x 1) (x 2) (x 3) = x := by
  ext i
  fin_cases i <;> rfl
def Box (n : ℕ) (x : Vec) : Prop :=
  x.degree ≤ 10*n ∧ Finsupp.weight Fin.val x ≤ 6*n
abbrev Exps (n : ℕ) := {x : Vec // Box n x}
instance : Fintype (Exps n) := by
  let f : Exps n → ↥(Finsupp.degreeLEFinset J (10*n)) :=
    fun x => ⟨x.val,Finsupp.mem_degreeLEFinset.mpr x.property.1⟩
  exact Fintype.ofInjective f (fun _ _ he => Subtype.ext (congrArg (fun y => (y.1 : Vec)) he))
end Koala73.Geometry.Dune71
end
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Dune71
open MvPolynomial Finset
open scoped Classical
variable {a b c d n : ℕ}
theorem portion (h : b+2*c+3*d ≤ 6*(n+1)) :
    ∃ r s t : ℕ, r ≤ b ∧ s ≤ c ∧ t ≤ d ∧ r+2*s+3*t ≤ 6 ∧
      b-r+2*(c-s)+3*(d-t) ≤ 6*n := by
  by_cases h₀ : b+2*c+3*d ≤ 6
  · exact ⟨b,c,d,by omega⟩
  by_cases h₁ : 2 ≤ d
  · exact ⟨0,0,2,by omega⟩
  by_cases h₂ : 3 ≤ c
  · exact ⟨0,3,0,by omega⟩
  by_cases h₃ : 6 ≤ b
  · exact ⟨6,0,0,by omega⟩
  by_cases h₄ : 1 ≤ d ∧ 3 ≤ b
  · exact ⟨3,0,1,by omega⟩
  by_cases h₅ : 2 ≤ c ∧ 2 ≤ b
  · exact ⟨2,2,0,by omega⟩
  by_cases h₆ : 1 ≤ c ∧ 4 ≤ b
  · exact ⟨4,1,0,by omega⟩
  exact ⟨0,0,1,by omega⟩
theorem split {x : Vec} (h : Box (n+1) x) :
    ∃ u v : Vec, x = u+v ∧ Box n u ∧ Box 1 v := by
  obtain ⟨hu,hv⟩ := h
  rw [deg] at hu
  rw [wt] at hv
  obtain ⟨r,s,t,hr,hs,ht,hi,hj⟩ := portion hv
  let q := min (x 0) (10-r-s-t)
  refine ⟨vec (x 0-q) (x 1-r) (x 2-s) (x 3-t),vec q r s t,?_,?_,?_⟩
  · ext i
    fin_cases i
    · change x 0 = x 0-q+q
      unfold q;omega
    · change x 1 = x 1-r+r
      omega
    · change x 2 = x 2-s+s
      omega
    · change x 3 = x 3-t+t
      omega
  · rw [Box,deg,wt]
    refine ⟨?_,hj⟩
    change x 0-q+(x 1-r)+(x 2-s)+(x 3-t) ≤ 10*n
    unfold q;omega
  · rw [Box,deg,wt]
    refine ⟨?_,hi⟩
    change q+r+s+t ≤ 10
    unfold q;omega
end Koala73.Geometry.Dune71
end
end

/- DuneMap71 -/
section
/- The affine chart proof is adapted from the 73-bit Segre modules. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Dune71
open MvPolynomial Finset Filter
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {m n : ℕ}
abbrev Corners := Exps 1
def tileUnit (j : J) : Corners := ⟨Finsupp.single j 1,by
  rw [Box,Finsupp.degree_single,Finsupp.weight_single,one_smul]
  exact ⟨by decide,by have := j.isLt;change j.val < 4 at this;omega⟩⟩
def tile : MvPolynomial (Corners) k →ₐ[k] R :=
  aeval (fun a => monomial a.val 1)
def tilePoint (x : J → k) : Corners → k :=
  fun i => eval x (monomial i.val 1)
theorem tile_X (i : Corners) :
    tile («X» i : MvPolynomial (Corners) k) = monomial i.val 1 := by simp [tile]
theorem tile_unit (j : J) : tile («X» (tileUnit j) : MvPolynomial (Corners) k) = «X» j := by
  rw [tile_X]; rfl
@[simp] theorem tile_coord (x : J → k) (j : J) : tilePoint x (tileUnit j) = x j :=
  by change eval x («X» j) = _; rw [eval_X]
theorem tilePoint_inj : Function.Injective (tilePoint (k := k)) := by
  intro x y h
  exact funext fun j => by simpa using congrFun h (tileUnit j)
theorem tile_eval (x : J → k) (Q : MvPolynomial (Corners) k) :
    eval (tilePoint x) Q = eval x (tile Q) := by
  have he : (aeval (tilePoint x) : MvPolynomial (Corners) k →ₐ[k] k) = (aeval x).comp (tile (k := k)) := by
    ext i; rw [aeval_X,AlgHom.comp_apply,tile_X,aeval_eq_eval]; rfl
  simpa only [aeval_eq_eval, AlgHom.comp_apply] using DFunLike.congr_fun he Q
theorem tile_surj : Function.Surjective (tile (k := k)) := by
  have he : (tile (k := k)).comp (rename (tileUnit)) = AlgHom.id k R := by
    ext i
    rw [AlgHom.comp_apply,rename_X,tile_unit,AlgHom.id_apply]
  exact fun g => ⟨_,DFunLike.congr_fun he g⟩
theorem tile_monomial {a : J →₀ ℕ} (ha : Box n a) (c : k) :
    ∃ Q : MvPolynomial (Corners) k, Q.totalDegree ≤ n ∧ tile Q = monomial a c := by
  induction n generalizing a with
  | zero =>
    have he : a = 0 := by
      exact (Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero ha.1)
    subst a
    exact ⟨C c,by simp, by simp [monomial_zero']⟩
  | succ n ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := split ha
    obtain ⟨Q,hq,he⟩ := ih hu
    refine ⟨Q * «X» ⟨v,hv⟩, (totalDegree_mul _ _).trans
      (Nat.add_le_add hq (totalDegree_X _).le),?_⟩
    rw [map_mul,tile_X,he,monomial_mul_monomial,mul_one]
theorem tile_lift {p : R} (ht : WeightCap (fun _ => 1) (10*n) p) (hw : WeightCap Fin.val (6*n) p) :
    ∃ Q : MvPolynomial Corners k, Q.totalDegree ≤ n ∧ tile Q = p := by
  choose f hf he using fun a : ↥p.support => tile_monomial (n := n) (a := a.val)
    ⟨by rw [Finsupp.degree_eq_weight_one];exact ht _ a.property, hw _ a.property⟩ (p.coeff a.val)
  refine ⟨∑ a, f a,totalDegree_finsetSum_le (fun i _ => hf i),?_⟩
  rw [map_sum]
  simp_rw [he]
  exact (sum_attach p.support (fun a => monomial a (p.coeff a))).trans (as_sum p).symm
theorem tile_weight {Q : MvPolynomial Corners k} (hq : Q.totalDegree ≤ n) {w : J → ℕ} {c : ℕ}
    (ht : ∀ j : Corners, Finsupp.weight w j.val ≤ c) :
    WeightCap w (c*n) (tile Q) := by
  rw [as_sum Q,map_sum]
  refine WeightCap.sum fun a ha => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod,show tile (C (Q.coeff a)) = C (Q.coeff a) from tile.commutes _]
  apply WeightCap.scal
  have hb : Finsupp.degree a ≤ n := (le_totalDegree ha).trans hq
  rw [Finsupp.degree_eq_sum] at hb
  suffices hw : ∀ S : Finset Corners,
      WeightCap w (c*(∑ j ∈ S, a j)) (∏ j ∈ S, tile («X» j ^ a j : MvPolynomial Corners k)) from
    (hw _).mono (Nat.mul_le_mul_left _ hb)
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty,mul_zero]; exact WeightCap.one
  | @insert j S hj ih =>
    rw [sum_insert hj,prod_insert hj,map_pow,tile_X,mul_add]
    have hw : WeightCap w c (monomial j.val (1:k)) := by
      intro e he
      rw [mem_singleton.mp (support_monomial_subset he)]
      exact ht j
    exact ((hw.pow _).mono (by simp [mul_comm])).mul ih
end Koala73.Geometry.Dune71
end
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Dune71
open MvPolynomial Finset Filter
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {m n : ℕ}
def torus (k : Type*) [Field k] := RingHom.ker (tile (k := k))
theorem torus_dim : dim (torus k) = Nat.card J := by
  let g : MvPolynomial (Corners) k ⧸ torus k →ₐ[k] R ⧸ (⊥ : Ideal R) :=
    Ideal.quotientMapₐ ⊥ (tile) (by
      intro p hp; exact RingHom.mem_ker.mp hp)
  have he (p) : g (Ideal.Quotient.mk (torus k) p) = Ideal.Quotient.mk ⊥ (tile p) := rfl
  rw [← natDegree_affineHilbertPolynomial_bot (k := k)]
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := tile_surj x
    exact ⟨_, he y⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [he,he,Ideal.Quotient.eq] at h
    rw [Ideal.Quotient.eq,torus,RingHom.mem_ker,map_sub]
    exact h
theorem torus_thick (x : J → k) (N : ℕ) :
    thick (tilePoint x) N ≤ (thick x N).comap (tile) := by
  have hm : (thick (tilePoint x) 1).map (tile) ≤ thick x 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change tile p ∈ thick x 1
    rw [thick_one,aeval_eq_eval,←tile_eval,←aeval_eq_eval]
    exact thick_one.mp hp
  rw [← Ideal.map_le_iff_le_comap,thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
  exact Ideal.pow_right_mono hm _
end Koala73.Geometry.Dune71
end
end

/- DuneShell71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
noncomputable section
namespace Koala73.Geometry.Dune71
open MvPolynomial Finset
open scoped Classical
variable {n a b c d : ℕ}
def Inner (n : ℕ) (x : Vec) : Prop :=
  x.degree + 7200 ≤ 10*n ∧ Finsupp.weight Fin.val x + 6000 ≤ 6*n
abbrev Core (n : ℕ) := {x : Vec // Inner n x}
abbrev Shell (n : ℕ) := {x : Exps n // ¬ Inner n x.val}
def outer (x : Core n) : Exps n :=
  ⟨x.val,by have := x.property;unfold Inner at this;unfold Box;omega⟩
instance : Fintype (Core n) :=
  Fintype.ofInjective outer (fun _ _ he => Subtype.ext (congrArg (fun y => (y.1 : Vec)) he))
abbrev Site (n : ℕ) := ↥(Finsupp.degreeLEFinset (Fin 3) n)
def site (a b c : ℕ) (h : a+b+c ≤ n) : Site n :=
  ⟨Finsupp.equivFunOnFinite.symm ![a,b,c],Finsupp.mem_degreeLEFinset.mpr (by
    rw [Finsupp.degree_eq_sum]
    simpa [Fin.sum_univ_succ,add_assoc] using h)⟩
def back (n : ℕ) (l : Fin 19) (x : Site n) : ℕ × ℕ × ℕ :=
  let i := x.val 0
  let j := x.val 1
  let k := x.val 2
  if l.val < 4 then (4*k+l.val,i,j)
  else if l.val < 11 then (4*(n-i-j-k)+7*k+(l.val-4),i+k,j)
  else (4*(n-i-j-k)+7*i+8*k+(l.val-11),i,j+k)
theorem triples (h : b+c ≤ n) (h₁ : a < 4*(n-b-c)+7*b+8*c) :
    ∃ l : Fin 19, ∃ x : Site n, back n l x = (a,b,c) := by
  by_cases he : a < 4*(n-b-c)
  · refine ⟨⟨a%4,by omega⟩,site b c (a/4) (by omega),?_⟩
    rw [back,ite_eq_left (by dsimp;omega)]
    change (4*(a/4)+a%4,b,c) = _
    rw [show 4*(a/4)+a%4=a by omega]
  let r := a-4*(n-b-c)
  by_cases hx : r < 7*b
  · refine ⟨⟨4+r%7,by omega⟩,site (b-r/7) c (r/7) (by omega),?_⟩
    rw [back,ite_eq_right (by dsimp;omega),ite_eq_left (by dsimp;omega)]
    change (4*(n-(b-r/7)-c-r/7)+7*(r/7)+(4+r%7-4),b-r/7+r/7,c) = _
    simp only [Prod.mk.injEq]; refine ⟨?_,?_,?_⟩
    all_goals first | trivial | omega
  let v := r-7*b
  refine ⟨⟨11+v%8,by omega⟩,site b (c-v/8) (v/8) (by omega),?_⟩
  rw [back,ite_eq_right (by dsimp;omega),ite_eq_right (by dsimp;omega)]
  change (4*(n-b-(c-v/8)-v/8)+7*b+8*(v/8)+(11+v%8-11),b,c-v/8+v/8) = _
  simp only [Prod.mk.injEq]; refine ⟨?_,?_,?_⟩
  all_goals first | trivial | omega
abbrev Code (n : ℕ) :=
  (Fin 7200 × Fin 6 × Fin 3 × Fin 2 × Site (n+6000)) ⊕
  (Fin 6000 × Fin 3 × Fin 2 × Fin 19 × Site (n+6000))
def decode (n : ℕ) : Code n → Vec
  | .inl (e,r,s,t,x) =>
    let b := 6*x.val 0+r.val
    let c := 3*x.val 1+s.val
    let d := 2*x.val 2+t.val
    vec (10*n-e.val-b-c-d) b c d
  | .inr (e,s,t,l,x) =>
    let y := back (n+6000) l x
    let c := 3*y.2.1+s.val
    let d := 2*y.2.2+t.val
    vec y.1 (6*n-e.val-2*c-3*d) c d
theorem covers {x : Vec} (h : Box n x) (he : ¬ Inner n x) :
    ∃ i : Code n, decode n i = x := by
  rw [Box,deg,wt] at h
  rw [Inner,deg,wt] at he
  by_cases hh : 10*n < x 0+x 1+x 2+x 3+7200
  · refine ⟨.inl (⟨10*n-(x 0+x 1+x 2+x 3),by omega⟩,⟨x 1%6,by omega⟩,
      ⟨x 2%3,by omega⟩,⟨x 3%2,by omega⟩,site (x 1/6) (x 2/3) (x 3/2) (by omega)),?_⟩
    change vec (10*n-(10*n-(x 0+x 1+x 2+x 3))-(6*(x 1/6)+x 1%6)-
        (3*(x 2/3)+x 2%3)-(2*(x 3/2)+x 3%2))
        (6*(x 1/6)+x 1%6) (3*(x 2/3)+x 2%3) (2*(x 3/2)+x 3%2) = x
    refine Eq.trans ?_ (eta x)
    congr 1 <;> omega
  obtain ⟨l,v,hv⟩ := triples (a:=x 0) (b:=x 2/3) (c:=x 3/2) (n:=n+6000)
    (by omega) (by omega)
  refine ⟨.inr (⟨6*n-(x 1+2*x 2+3*x 3),by omega⟩,⟨x 2%3,by omega⟩,
    ⟨x 3%2,by omega⟩,l,v),?_⟩
  simp only [decode,hv]
  refine Eq.trans ?_ (eta x)
  congr 1 <;> omega
theorem shell_card (n : ℕ) : Fintype.card (Shell n) ≤ 943200*(n+6000+3).choose 3 := by
  choose f hf using fun x : Shell n => covers x.val.property x.property
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Subtype.ext ((hf x).symm.trans ((congrArg (decode n) h).trans (hf y))))
  refine (Fintype.card_le_of_injective f hi).trans ?_
  simp [Code,Site,Finsupp.card_degreeLEFinset]
  <;> omega
theorem gap (n : ℕ) : Fintype.card (Exps n) - Fintype.card (Core n) ≤
    943200*(n+6000+3).choose 3 := by
  let e : Core n ≃ {x : Exps n // Inner n x.val} :=
    ⟨fun x => ⟨outer x,x.property⟩,fun x => ⟨x.val.val,x.property⟩,
      fun x => rfl,fun x => rfl⟩
  rw [Fintype.card_congr e,←Fintype.card_subtype_compl]
  exact shell_card n
end Koala73.Geometry.Dune71
end
end

/- DuneHilbert71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Dune71
open MvPolynomial Finset Filter Module
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {f : MvPolynomial J k} {n : ℕ}
def surface (f : R) := Ideal.comap tile (Ideal.span {f})
theorem surface_dim (hn : f ≠ 0) : dim (surface f) ≤ 3 := by
  obtain ⟨Q,rfl⟩ := tile_surj f
  have hP : (torus k).IsPrime := RingHom.ker_isPrime _
  have hne : Q ∉ torus k := fun hz => hn (RingHom.mem_ker.mp hz)
  have hu := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hP (f := Q) hne le_rfl).1
  have h₁ : torus k ≤ surface (tile Q) := by
    intro x hx
    change tile x ∈ Ideal.span {tile Q}
    rw [RingHom.mem_ker.mp hx]
    exact Ideal.zero_mem _
  have h₂ : Q ∈ surface (tile Q) := Ideal.subset_span (Set.mem_singleton _)
  have hr : dim (surface (tile Q)) ≤ dim (torus k ⊔ Ideal.span {Q}) :=
    natDegree_affineHilbertPolynomial_le_of_le
      (sup_le h₁ ((Ideal.span_singleton_le_iff_mem _).mpr h₂))
  exact (hr.trans hu).trans_eq (by change dim (torus k) - 1 = 3;rw [torus_dim];simp [J])
abbrev big (k : Type*) [Field k] (n : ℕ) := restrictSupport k {a : Vec | Box n a}
abbrev small (k : Type*) [Field k] (n : ℕ) := restrictSupport k {a : Vec | Inner n a}
theorem big_mem {p : R} (hp : p ∈ small k n)
    (ht : WeightCap (fun _ => 1) 7200 f) (hw : WeightCap Fin.val 6000 f)
    (hn : 1000 ≤ n) : p*f ∈ big k n := by
  have h : ∀ a ∈ p.support, Inner n a := fun _ ha => (mem_restrictSupport_iff k).mp hp ha
  have h₁ : WeightCap (fun _ => 1) (10*n-7200) p := by
    intro a ha
    rw [←Finsupp.degree_eq_weight_one]
    exact Nat.le_sub_of_add_le (h a ha).1
  have h₂ : WeightCap Fin.val (6*n-6000) p := fun a ha => Nat.le_sub_of_add_le (h a ha).2
  apply (mem_restrictSupport_iff k).mpr
  intro a ha
  refine ⟨?_,?_⟩
  · rw [Finsupp.degree_eq_weight_one]
    exact (h₁.mul ht a ha).trans (by omega)
  · exact (h₂.mul hw a ha).trans (by omega)
def project (f : R) (n : ℕ) : big k n →ₗ[k] R ⧸ Ideal.span {f} :=
  (Ideal.Quotient.mkₐ k (Ideal.span {f})).toLinearMap.comp (big k n).subtype
theorem ker_bound (hf : f ≠ 0) (ht : WeightCap (fun _ => 1) 7200 f)
    (hw : WeightCap Fin.val 6000 f) (hn : 1000 ≤ n) :
    Fintype.card (Core n) ≤ finrank k (LinearMap.ker (project f n)) := by
  let _ : Fintype {a : Vec | Box n a} := inferInstanceAs (Fintype (Exps n))
  let _ : Fintype {a : Vec | Inner n a} := inferInstanceAs (Fintype (Core n))
  let _ : Module.Finite k (big k n) := Module.Finite.of_basis (basisRestrictSupport k _)
  let g : small k n →ₗ[k] big k n :=
    ((LinearMap.mulRight k f).comp (small k n).subtype).codRestrict _ fun p =>
      big_mem p.property ht hw hn
  let j := g.codRestrict (LinearMap.ker (project f n)) fun p => by
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk (Ideal.span {f}) (p.val * f) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  have hi : Function.Injective j := fun _ _ h =>
    Subtype.ext (mul_right_cancel₀ hf (congrArg (fun v => v.val.val) h))
  have he : finrank k (small k n) = Fintype.card (Core n) :=
    Module.finrank_eq_card_basis (basisRestrictSupport k {a : Vec | Inner n a})
  exact he.symm.trans_le (LinearMap.finrank_le_finrank_of_injective hi)
theorem image_bound (f : R) (n : ℕ) :
    affineHilbertFunction (surface f) n ≤ finrank k (LinearMap.range (project f n)) := by
  let _ : Fintype {a : Vec | Box n a} := inferInstanceAs (Fintype (Exps n))
  let _ : Module.Finite k (big k n) := Module.Finite.of_basis (basisRestrictSupport k _)
  let V := quotientDegreeLE (surface f) n
  let g : MvPolynomial Corners k ⧸ surface f →ₐ[k] R ⧸ Ideal.span {f} :=
    Ideal.quotientMapₐ _ tile le_rfl
  have he (p) : g (Ideal.Quotient.mk (surface f) p) = Ideal.Quotient.mk _ (tile p) := rfl
  have hi : Function.Injective g := by
    intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [he,he,Ideal.Quotient.eq] at h
    rw [Ideal.Quotient.eq,surface,Ideal.mem_comap,map_sub]
    exact h
  let j := (g.toLinearMap.comp V.subtype).codRestrict (LinearMap.range (project f n)) fun x => by
    obtain ⟨p,hp,hp'⟩ := mem_quotientDegreeLE.mp x.property
    have hb : tile p ∈ big k n := by
      apply (mem_restrictSupport_iff k).mpr
      intro a ha
      refine ⟨?_,?_⟩
      · rw [Finsupp.degree_eq_weight_one]
        exact tile_weight hp (w:=fun _ => 1) (fun j => by rw [←Finsupp.degree_eq_weight_one];exact j.property.1) a ha
      · exact tile_weight hp (w:=Fin.val) (fun j => j.property.2) a ha
    refine ⟨⟨tile p,hb⟩,?_⟩
    change Ideal.Quotient.mk _ (tile p) = g x.val
    rw [←hp',he]
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  exact LinearMap.finrank_le_finrank_of_injective hj
theorem surface_hf (hf : f ≠ 0) (ht : WeightCap (fun _ => 1) 7200 f)
    (hw : WeightCap Fin.val 6000 f) (hn : 1000 ≤ n) :
    affineHilbertFunction (surface f) n ≤ 943200*(n+6000+3).choose 3 := by
  let _ : Fintype {a : Vec | Box n a} := inferInstanceAs (Fintype (Exps n))
  let _ : Module.Finite k (big k n) := Module.Finite.of_basis (basisRestrictSupport k _)
  have he : finrank k (big k n) = Fintype.card (Exps n) :=
    Module.finrank_eq_card_basis (basisRestrictSupport k {a : Vec | Box n a})
  have := (project f n).finrank_range_add_finrank_ker
  have := ker_bound hf ht hw hn
  have := image_bound f n
  have := gap n
  omega
end Koala73.Geometry.Dune71
end
end

/- DuneLocal71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Dune71
open MvPolynomial Finset Filter Module
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {f : MvPolynomial J k} {n : ℕ}
local notation "R₃" => MvPolynomial (Fin 3) k
theorem bottom (x : J → k) (n : ℕ) :
    localSize ⊥ x n = (n+4).choose 4 := by
  rw [localSize,bot_sup_eq,← (thick_equiv x n).some.finrank_eq]
  change affineHilbertFunction (⊥ : Ideal R) n = _
  rw [affineHilbertFunction_bot]
  simp [J]
theorem cut_local (x : J → k) (hx : eval x f = 0) (n : ℕ) :
    affineHilbertFunction (⊥ : Ideal R₃) (n+1) ≤ localSize (Ideal.span {f}) x (n+1) := by
  have hg : f ∈ thick x 1 := by rwa [thick_one,aeval_eq_eval]
  have h := local_step ⊥ ⊥ f x n 1 bot_le hg
  rw [bot_sup_eq,bottom,bottom,show n+1+4=n+4+1 by omega,Nat.choose_succ_succ' (n+4) 3] at h
  rw [affineHilbertFunction_bot]
  simpa using Nat.le_of_add_le_add_right h
theorem surface_local (x : J → k) (hx : eval x f = 0) (n : ℕ) :
    affineHilbertFunction (⊥ : Ideal R₃) (n+1) ≤ localSize (surface f) (tilePoint x) (n+1) := by
  let A := surface f ⊔ thick (tilePoint x) (n+1+1)
  let «Y» := Ideal.span {f} ⊔ thick x (n+1+1)
  let g : MvPolynomial Corners k ⧸ A →ₐ[k] R ⧸ «Y» :=
    Ideal.quotientMapₐ _ tile (sup_le
      (Ideal.comap_mono (show Ideal.span {f} ≤ «Y» from le_sup_left))
      ((torus_thick x _).trans (Ideal.comap_mono le_sup_right)))
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q,rfl⟩ := tile_surj p
    exact ⟨Ideal.Quotient.mk A q,rfl⟩
  exact (cut_local x hx n).trans (LinearMap.finrank_le_finrank_of_surjective (f := g.toLinearMap) hg)
theorem surface_volume {T : Finset (J → k)} (hx : ∀ x ∈ T, eval x f = 0)
    (hn : 0 < n) : T.card * affineHilbertFunction (⊥ : Ideal R₃) n ≤
      volume (surface f) (T.image tilePoint) n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [volume,sum_image tilePoint_inj.injOn]
  simpa using sum_le_sum (s := T) fun x hx' => surface_local x (hx x hx') m
end Koala73.Geometry.Dune71
end
end

/- DuneMass71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Dune71
open MvPolynomial Finset Filter Module
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {f : MvPolynomial J k} {n : ℕ}
local notation "R₃" => MvPolynomial (Fin 3) k
variable {p : ℕ → ℚ}
theorem surface_leading (hf : f ≠ 0) (ht : WeightCap (fun _ => 1) 7200 f)
    (hw : WeightCap Fin.val 6000 f) :
    (affineHilbertPolynomial (surface f)).coeff 3 ≤
      943200 * (affineHilbertPolynomial (⊥ : Ideal R₃)).leadingCoeff := by
  let A := surface f
  let H := affineHilbertPolynomial (⊥ : Ideal R₃)
  let D := Polynomial.X + Polynomial.C (6000 : ℚ)
  let P := Polynomial.C (943200 : ℚ) * H.comp D
  have dh : H.natDegree = 3 := by
    rw [show H = _ from rfl,natDegree_affineHilbertPolynomial_bot]
    simp
  have dd : D.natDegree = 1 := Polynomial.natDegree_X_add_C _
  have dg : (H.comp D).natDegree = 3 := by rw [Polynomial.natDegree_comp,dh,dd,mul_one]
  have hf' : P.natDegree ≤ 3 := (Polynomial.natDegree_C_mul_le _ _).trans_eq dg
  by_contra! hh
  have heq : (H.comp D).coeff 3 = H.leadingCoeff := by
    rw [←dg,Polynomial.coeff_natDegree,Polynomial.leadingCoeff_comp (by omega)]
    simp [D]
  have hl : P.coeff 3 < (affineHilbertPolynomial A).coeff 3 := by
    rw [Polynomial.coeff_C_mul,heq]
    exact hh
  obtain ⟨b,hb⟩ := eventually_atTop.1 (eventually_eval_affineHilbertPolynomial (⊥ : Ideal R₃))
  obtain ⟨n,hn,hg,hb',ht'⟩ := ((cap_lower hf' (surface_dim hf) hl).and
    ((eventually_eval_affineHilbertPolynomial A).and
      ((eventually_ge_atTop b).and (eventually_ge_atTop 1000)))).exists
  have hu := hb (n+6000) (by omega)
  have hcast : (↑(n+6000 : ℕ) : ℚ) = (n:ℚ)+6000 := by push_cast; rfl
  rw [hcast] at hu
  rw [hg,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,
    show D = _ from rfl,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
    show H = _ from rfl,hu] at hn
  have hc : affineHilbertFunction A n ≤ 943200 * affineHilbertFunction (⊥ : Ideal R₃) (n+6000) := by
    rw [affineHilbertFunction_bot]
    simpa using surface_hf hf ht hw ht'
  exact hn.not_ge (by exact_mod_cast hc)
theorem surface_large {T : Finset (J → k)} (hf : f ≠ 0)
    (ha : WeightCap (fun _ => 1) 7200 f) (hw : WeightCap Fin.val 6000 f)
    (hx : ∀ x ∈ T, eval x f = 0) (hp : ∀ n, 0 < p n) (ht : p 3 * 943200 < (T.card : ℚ)) :
    ¬ Low p (T.image tilePoint) (surface f) := by
  intro h
  obtain ⟨Q,hq,hc,he⟩ := h.at_degree (surface_dim hf)
  let H := affineHilbertPolynomial (⊥ : Ideal R₃)
  let M := Polynomial.C (T.card : ℚ) * H
  have hd : H.natDegree = 3 := by
    rw [show H = _ from rfl,natDegree_affineHilbertPolynomial_bot]
    simp
  have hm : M.natDegree ≤ 3 := (Polynomial.natDegree_C_mul_le _ _).trans_eq hd
  have hh : Q.coeff 3 < M.coeff 3 := by
    refine hc.trans_lt ?_
    rw [Polynomial.coeff_C_mul,←hd,Polynomial.coeff_natDegree,hd]
    refine (mul_le_mul_of_nonneg_left (surface_leading hf ha hw) (hp _).le).trans_lt ?_
    rw [←mul_assoc]
    exact mul_lt_mul_of_pos_right ht (leadingCoeff_affineHilbertPolynomial_pos bot_ne_top)
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := (he.and ((cap_lower hq hm hh).and
    ((eventually_eval_affineHilbertPolynomial (⊥ : Ideal R₃)).and (eventually_gt_atTop 0)))).exists
  apply (not_lt_of_ge h₁)
  rw [Polynomial.eval_mul,Polynomial.eval_C,show H = _ from rfl,h₃] at h₂
  exact h₂.trans_le (by exact_mod_cast surface_volume hx h₄)
theorem surface_choose {T : Finset (J → k)} (hf : f ≠ 0)
    (ha : WeightCap (fun _ => 1) 7200 f) (hw : WeightCap Fin.val 6000 f)
    (hx : ∀ x ∈ T, eval x f = 0) (hz : p 0 = 1) (hp : ∀ n, 0 < p n)
    (ht : p 3 * 943200 < (T.card : ℚ)) :
    ∃ P, Selected p (T.image tilePoint) P ∧ dim P ≤ 3 := by
  obtain ⟨P,hP,hd⟩ := select_under hz hp (surface_large hf ha hw hx hp ht)
  exact ⟨P,hP,hd.trans (surface_dim hf)⟩
end Koala73.Geometry.Dune71
end
end

/- DunePrime71 -/
section
/- The affine chart proof is adapted from the 73-bit Segre modules. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Dune71
open MvPolynomial Finset Filter
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {m n : ℕ}
abbrev pushTile : R →ₐ[k] MvPolynomial (Corners) k := rename (tileUnit)
variable {T : Finset (J → k)} {P : Ideal (MvPolynomial (Corners) k)}
  {B : ℚ}
theorem tile_back (x : J → k) (p : R) :
    eval (tilePoint x) (pushTile p) = eval x p := by
  rw [pushTile, eval_rename]
  have he : tilePoint x ∘ tileUnit = x := by ext i; simp
  rw [he]
theorem tile_axis (h : Concentrated B (T.image (tilePoint)) P)
    (hc : 1 < B) (hd : ((10:ℕ) : ℚ) < B) (i : Corners) :
    MvPolynomial.X i - pushTile (monomial i.val (1:k)) ∈ P := by
  refine h.impose (by linarith) (t := 1) (by decide) ?_ ?_
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    rw [thick_one,aeval_eq_eval,map_sub,eval_X,tile_back]
    exact sub_self _
  · have he : (pushTile (monomial i.val (1:k))).totalDegree ≤ (10:ℕ) :=
      (totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans
        (show i.val.degree ≤ 10 from i.property.1))
    rw [Nat.cast_one,mul_one]
    refine lt_of_le_of_lt (Nat.cast_le.mpr (totalDegree_sub _ _)) ?_
    rw [totalDegree_X,Nat.cast_max,Nat.cast_one]
    exact max_lt hc (lt_of_le_of_lt (Nat.cast_le.mpr he) hd)
theorem tile_mod (h : Concentrated B (T.image (tilePoint)) P)
    (hc : 1 < B) (hd : ((10:ℕ) : ℚ) < B) (Q : MvPolynomial (Corners) k) :
    Q - pushTile (tile Q) ∈ P := by
  let π := Ideal.Quotient.mkₐ k P
  have he : π = π.comp ((pushTile).comp (tile)) := by
    ext i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,tile_X]
    exact Ideal.Quotient.eq.mpr (tile_axis h hc hd i)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he Q)
end Koala73.Geometry.Dune71
end
end

/- CanvasRank71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Pivot71.Tail.Canvas
open MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Filtration Module Geometry
open scoped Classical
variable {F : Type} [Field F] {ι : Type} [Fintype ι] {W B m D L n w b c A : ℕ}
variable {x : ι ↪ F} {y : ι → F} {a : F}
theorem kernel {S : Finset (InExp 3)}
    (hS : S ⊆ source 3 W B L D)
    (hr : Fintype.card ι * (low W m B).card < S.card) (x : ι ↪ F) (y : ι → F) :
    ∃ P : DifferentialPolynomial F 3, P ≠ 0 ∧
      P ∈ layer x y 3 m W B D L ∧ P.support ⊆ S := by
  let V := restrictSupport F (↑S : Set (InExp 3))
  let _ : Module.Finite F V := Module.Finite.of_basis (basisRestrictSupport F (↑S : Set (InExp 3)))
  let f := Filtration.record x y 3 m
  let e := Module.finBasis F V
  let M : Matrix (ι × LowContactIndex 3 m) (Fin (finrank F V)) F :=
    fun i j => f (e j).val i
  have he : V.map f = Submodule.span F (Set.range M.col) := by
    rw [←LinearMap.range_domRestrict,LinearMap.range_eq_map,←e.span_eq,
        Submodule.map_span,←Set.range_comp]
    rfl
  have hV : V ≤ domain F 3 W B D L := by
    intro P hp
    exact (mem_restrictSupport_iff F).mpr fun _ hu =>
      hS ((mem_restrictSupport_iff F).mp hp hu)
  have hf : finrank F (V.map f) ≤ Fintype.card ι * (low W m B).card := by
    rw [he,←Matrix.rank_eq_finrank_span_cols]
    refine (Matrix.rank_prod_rows_le_sum _).trans ?_
    rw [←Finset.card_univ,←smul_eq_mul,←Finset.sum_const]
    apply sum_le_sum
    intro i _
    have hs : ∀ j u, u ∈ (e j).val.support → u ∈ source 3 W B L D :=
      fun j _ h => (mem_restrictSupport_iff F).mp (hV (e j).property) h
    exact Tail.local_bound (m:=m) (x i) (y i) (fun j => (e j).val)
      (fun j u h => (source_bounds (hs j u h)).1)
      (fun j u h => (source_bounds (hs j u h)).2.1)
  have dimV : finrank F V = S.card := by
    rw [←Fintype.card_coe]
    exact Module.finrank_eq_card_basis (basisRestrictSupport F _)
  have hk : V ⊓ LinearMap.ker f ≠ ⊥ := by
    intro hz
    rw [splitting V f,hz,finrank_bot,add_zero] at dimV
    exact hr.not_ge (dimV ▸ hf)
  obtain ⟨P,hp,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨P,hne,⟨hV hp.1,hp.2⟩,fun _ h => (mem_restrictSupport_iff F).mp hp.1 h⟩
end Koala73.Pivot71.Tail.Canvas
end
end

/- CanvasTrim71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Pivot71.Tail.Canvas
open MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Filtration Module Geometry
open scoped Classical
variable {F : Type} [Field F] {ι : Type} [Fintype ι] {W B m D L n w b c A : ℕ}
variable {x : ι ↪ F} {y : ι → F} {a : F}
def combined (c : ℕ) (i : Fin 4) := 1 + i.val*c
def input (c : ℕ) : JetVariable 3 → ℕ
  | none => 0
  | some i => combined c i
theorem input_eq (u : InExp 3) (c : ℕ) :
    u.weight (input c) = totalJetDegree u + c * fullDerivativeJetWeight u := by
  simp only [totalJetDegree,fullDerivativeJetWeight,Finsupp.weight_eq_sum,
    Fintype.sum_option,input,jetDegreeWeight,jetDerivativeWeight,
    smul_eq_mul,mul_zero,zero_add,Finset.mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold combined
  ring
variable {S : Set (Fin (3+1) → F)} {P : DifferentialPolynomial F 3}
omit [Fintype ι] in
theorem project [Infinite F] (ha : ∀ i, x i ≠ a) (hz : realized x y a D A S)
    (hL : L ≤ m*A) (hp : P ∈ layer x y 3 m W B D L)
    (hn : P ≠ 0) (hc : WeightCap (input c) n P) :
    ∃ p : Form F 3, p ≠ 0 ∧ cap W B p ∧ WeightCap (combined c) n p ∧
      ∀ z ∈ S, aeval z p = 0 := by
  induction L generalizing P with
  | zero => exact (hn (drop_zero hp)).elim
  | succ L ih =>
    by_cases hf : face 3 a P = 0
    · have hd := face_dvd a P
      rw [hf,map_zero,sub_zero] at hd
      obtain ⟨q,rfl⟩ := hd
      have hq : q ≠ 0 := right_ne_zero_of_mul hn
      obtain ⟨hu,hv⟩ := layer_iff.mp hp
      refine ih (Nat.le_of_succ_le hL)
        (layer_iff.mpr ⟨remove_point hu,fun i => cancel_local (ha i) (hv i)⟩) hq ?_
      rw [←Loom.cap_equiv,Loom.weight_mul _ (point_ne 3 a) hq] at hc
      exact Loom.cap_equiv.mp (Nat.le_of_add_left_le hc)
    have he : face 3 a P ∈ (layer x y 3 m W B D (L+1)).map (face 3 a).toLinearMap :=
      ⟨P,hp,rfl⟩
    have hv := projected ha hz (Nat.le_add_left A D) (t:=0) (by simpa using hL) he
    refine ⟨_,hf,hv.1,?_,fun z h => thick_one.mp (hv.2 z h)⟩
    apply face_cap_aux
    convert hc using 1
    funext i
    cases i <;> rfl
theorem trim [Infinite F] (ha : ∀ i, x i ≠ a) (hz : realized x y a D A S)
    (T : Finset (InExp 3)) (ht : T ⊆ source 3 W B (m*A) D)
    (hb : ∀ u ∈ T, totalJetDegree u + c * fullDerivativeJetWeight u ≤ n)
    (hr : Fintype.card ι * (low W m B).card < T.card) :
    ∃ p : Form F 3, p ≠ 0 ∧ cap W B p ∧ WeightCap (combined c) n p ∧
      ∀ z ∈ S, aeval z p = 0 := by
  obtain ⟨P,hne,hp,hs⟩ := kernel ht hr x y
  apply project ha hz le_rfl hp hne
  intro u hu
  rw [input_eq]
  exact hb _ (hs hu)
end Koala73.Pivot71.Tail.Canvas
end
end

/- CanvasUnion71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Pivot71.Tail.Canvas
open MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Filtration Module Geometry
open scoped Classical
variable {F : Type} [Field F] {ι : Type} [Fintype ι] {W B m D L n w b c A : ℕ}
variable {x : ι ↪ F} {y : ι → F} {a : F}
def panels (W B w b L D : ℕ) := source 3 w B L D ∪ source 3 W b L D
def volume (W B w b L D : ℕ) : ℕ :=
  srcCost 3 w B L D + srcCost 3 W b L D - srcCost 3 w b L D
theorem panels_card (hw : w ≤ W) (hb : b ≤ B) :
    (panels W B w b L D).card = volume W B w b L D := by
  have he : source 3 w B L D ∩ source 3 W b L D = source 3 w b L D := by
    ext u
    simp only [mem_inter,source_test]
    omega
  have h := card_union_add_card_inter (source 3 w B L D) (source 3 W b L D)
  rw [he,source_card,source_card,source_card] at h
  unfold panels volume
  omega
theorem combine [Infinite F] {S : Set (Fin (3+1) → F)}
    (ha : ∀ i, x i ≠ a) (hz : realized x y a D A S)
    (hw : w ≤ W) (hb : b ≤ B) (h₁ : B + c*w ≤ n) (h₂ : b + c*W ≤ n)
    (hr : Fintype.card ι * (low W m B).card < volume W B w b (m*A) D) :
    ∃ p : Form F 3, p ≠ 0 ∧ cap W B p ∧ WeightCap (combined c) n p ∧
      ∀ z ∈ S, aeval z p = 0 := by
  rw [←panels_card hw hb] at hr
  refine trim ha hz _ ?_ ?_ hr
  · intro u hu
    rcases mem_union.mp hu with h|h
    · obtain ⟨hB,hW,hL⟩ := source_test.mp h
      exact source_test.mpr ⟨hB,hW.trans hw,hL⟩
    obtain ⟨hB,hW,hL⟩ := source_test.mp h
    exact source_test.mpr ⟨hB.trans hb,hW,hL⟩
  intro u hu
  rcases mem_union.mp hu with h|h
  · obtain ⟨hB,hW,_⟩ := source_test.mp h
    exact (Nat.add_le_add hB (Nat.mul_le_mul_left c hW)).trans h₁
  obtain ⟨hB,hW,_⟩ := source_test.mp h
  exact (Nat.add_le_add hB (Nat.mul_le_mul_left c hW)).trans h₂
def Room (W B w b m D : ℕ) :=
  262144 * (low W m B).card < volume W B w b (m*178469) D
end Koala73.Pivot71.Tail.Canvas
end
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Canvas71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71 Pivot71.Tail.Canvas
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a D W B w b m n : ℕ}
def Jet (g : Decoders) (t : Finset K) (n : ℕ) :=
  ∃ f : Forms, f ≠ 0 ∧ WeightCap (combined 5) n f ∧ vanishes71 (strand 3 g '' (t:Set K)) f
theorem jet (hg : Packet r g t a) (hd : a ≤ D)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card)
    (hw : w ≤ W) (hb : b ≤ B) (h₁ : B + 5*w ≤ n) (h₂ : b + 5*W ≤ n)
    (hr : Room W B w b m D) : Jet g t n := by
  have hs : realized pins (fun i => pin (r i)) (toGeneric Polynomial.X) D 178469
      (strand 3 g '' (t : Set K)) := by
    intro v hv
    obtain ⟨q,s,he,hq,hc,hh⟩ := hg.exactSample71 hm v hv
    exact ⟨q,s,he,hq.trans hd,hc,hh⟩
  obtain ⟨p,hp,_,hc,hv⟩ := combine (m:=m) pins_away hs hw hb h₁ h₂
    (by rw [IRSProfile.card_index]; exact hr)
  exact ⟨p,hp,hc,hv⟩
end Koala73.Slices.Orbit.Canvas71
end
end
