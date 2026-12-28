import ProximityPrize.SubmissionLower.Slateord7_10
import ProximityPrize.SubmissionLower.QFinal



import ProximityPrize.SubmissionLower.Joint16Base
import ProximityPrize.SubmissionLower.LinearComplete








import ProximityPrize.SubmissionLower.QuadraticJointTwo
import ProximityPrize.SubmissionLower.QuadraticJoint16
set_option Elab.async false

set_option linter.all false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv



open Bevel Contact.Triple.QuadCut


theorem fourth_above (hu : Raw.index H≤6) (hs : topSlope H≤11) :
    (fourth H).totalDegree≤5 ∧ Raw.index (fourth H)≤0 := by
  have hd' (a b c d : Coord) (ht : 6≤Bevel.slope a+Bevel.slope b+Bevel.slope c+Bevel.slope d) :
      (pd a (pd b (pd c (pd d H)))).totalDegree≤5 := by
    apply le_trans (slope_range _).1
    have ha := weightedTotalDegree_pderiv_le_sub Bevel.slope a (pd b (pd c (pd d H)))
    have hb := weightedTotalDegree_pderiv_le_sub Bevel.slope b (pd c (pd d H))
    have hc := weightedTotalDegree_pderiv_le_sub Bevel.slope c (pd d H)
    have hd := weightedTotalDegree_pderiv_le_sub Bevel.slope d H
    unfold topSlope at hs ⊢
    omega
  have hb (i j q o : Coord) (hv : i.val+j.val+q.val+o.val=6 ∧ 6≤Bevel.slope i+Bevel.slope j+Bevel.slope q+Bevel.slope o) :
      pd i (pd j (pd q (pd o H))) ∈ box k 5 0 0 := by
    have ht := index_lo i (index_lo j (index_lo q (index_lo o hu)))
    exact full_box.mpr ⟨hd' _ _ _ _ hv.2,by omega⟩
  apply full_box.mp
  unfold Aster71.Contact.Triple.fourth
  have step (i j q o : Coord) (hv : i.val+j.val+q.val+o.val=6 ∧ 6≤Bevel.slope i+Bevel.slope j+Bevel.slope q+Bevel.slope o) (t : ℕ) :
      (t:Form k)* pd i (pd j (pd q (pd o H))) ∈ box k 5 0 0 := by
    induction t with
    | zero => rw [Nat.cast_zero,zero_mul];exact Submodule.zero_mem _
    | succ t ih => rw [Nat.cast_succ,add_mul,one_mul];exact Submodule.add_mem _ ih (hb i j q o hv)
  exact (Submodule.add_mem _
    (Submodule.add_mem _
    (Submodule.add_mem _
    (Submodule.add_mem _
    (by simpa only [Nat.cast_ofNat] using step 1 1 2 2 (by decide) 24)
    (by simpa only [Nat.cast_ofNat] using step 0 2 2 2 (by decide) 32))
    (by simpa only [Nat.cast_ofNat] using step 1 1 1 3 (by decide) 24))
    (by simpa only [Nat.cast_ofNat] using step 0 1 2 3 (by decide) 288))
    (by simpa only [Nat.cast_ofNat] using step 0 0 3 3 (by decide) 216))


theorem Trace.lowFourth (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hn : fourth H≠0) (hs : topSlope H≤11)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    6*178344+83800+4*(131071+D.natDegree) ≤
      (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  obtain ⟨hd,hw⟩ := fourth_above hu.le hs
  have hbase : QBase H (fourth H) 4 :=
    ⟨full_box.mpr ⟨hd.trans (by decide),hw⟩,fun P d ht he => fourth_height ht he⟩
  exact τ.collectQ g hh hu hbase hn hd (by decide) 9 3 (μ:=μ)
    (fun i => fourth_drop hu.le (hp i).divides)
end Aster71.Swell
end
end SpotBalance
end

section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section SpotBalance
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv



open Bevel Contact.Triple.QuadCut


open Contact.Triple.QuadCut
variable {F G : Form k}
structure WStep (H F : Form k) (n w : ℕ) : Prop where
  size : F.totalDegree≤11-n
  index : Raw.index F≤w
  height : ∀ d, F≠0 → altitude d F+n*d≤altitude d H

theorem WStep.start (hu : Raw.index H=6) (hb : H.totalDegree≤11) : WStep H H 0 6 :=
  ⟨hb,hu.le,fun d _ => by simp⟩

theorem WStep.step (h : WStep H F n w) (i : Coord) : WStep H (pd i F) (n+1) (w-i.val) := by
  refine ⟨(degree_step i h.size).trans (by omega), index_lo i h.index,?_⟩
  intro d hn
  have ht := h.height d (show F ≠ 0 from fun h => hn (by rw [h,map_zero]))
  have := partial_height i hn d
  rw [Nat.add_mul,one_mul];omega

theorem WStep.base (h : WStep H F (n+1) 0) : QBase H F (n+1) := by
  refine ⟨full_box.mpr ⟨h.size.trans (by omega),h.index⟩,?_⟩
  intro P d hp hn
  have hh := h.height d (show F ≠ 0 from fun h => hn (by rw [h,map_zero]))
  exact (Nat.add_le_add_right (read_degree hp F) _).trans hh

theorem Trace.midEight (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=11) (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hs : iter 0 3 ((10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (45) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (16) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) + (60) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (144) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) + (36) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))=0) (hne : ((10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (45) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (16) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) + (60) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (144) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) + (36) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))≠0) :
    8*(131071+D.natDegree)+618832 ≤ (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  have hx : QBase H ((10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (45) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (16) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) + (60) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (144) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) + (36) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) 8 := by
    simpa only [Nat.cast_ofNat,neg_mul] using (((((((((((((((WStep.start hu hb.le).step 2).step 1).step 1).step 1).step 1).step 0).step 0).step 0).base.times 10).plus ((((((((((WStep.start hu hb.le).step 2).step 2).step 1).step 1).step 0).step 0).step 0).step 0).base.times 45)).plus ((((((((((WStep.start hu hb.le).step 2).step 2).step 2).step 0).step 0).step 0).step 0).step 0).base.times 16)).plus ((((((((((WStep.start hu hb.le).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).base.times 60)).plus ((((((((((WStep.start hu hb.le).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).base.times 144)).plus ((((((((((WStep.start hu hb.le).step 3).step 3).step 0).step 0).step 0).step 0).step 0).step 0).base.times 36))
  have hv := τ.collectQ g hh hu hx hne (hx.small (a:=2) hs) (by decide) 9 6
    (μ:=μ) (fun i => forceeight _ _ hu.le (hp i).divides)
  simpa only [Nat.add_comm (8*(131071+D.natDegree)),Nat.reduceSub,Nat.reduceMul,Nat.reduceAdd] using hv

theorem weightKill10 (hs : topSlope H≤12) (a b c d e f g h i j : Coord)
    (ha : Bevel.slope a=1) (hw : 13≤Bevel.slope a+Bevel.slope b+Bevel.slope c+Bevel.slope d+Bevel.slope e+Bevel.slope f+Bevel.slope g+Bevel.slope h+Bevel.slope i+Bevel.slope j) : (pd a (pd b (pd c (pd d (pd e (pd f (pd g (pd h (pd i (pd j H))))))))))=0 := by
  apply pderiv_eq_zero_of_notMem_vars
  rw [mem_vars_iff_degreeOf_ne_zero]
  have hz := (degreeOf_le_totalDegree (pd b (pd c (pd d (pd e (pd f (pd g (pd h (pd i (pd j H))))))))) a).trans (slope_range _).1
  have hb := weightedTotalDegree_pderiv_le_sub Bevel.slope b (pd c (pd d (pd e (pd f (pd g (pd h (pd i (pd j H))))))))
  have hc := weightedTotalDegree_pderiv_le_sub Bevel.slope c (pd d (pd e (pd f (pd g (pd h (pd i (pd j H)))))))
  have hd := weightedTotalDegree_pderiv_le_sub Bevel.slope d (pd e (pd f (pd g (pd h (pd i (pd j H))))))
  have he := weightedTotalDegree_pderiv_le_sub Bevel.slope e (pd f (pd g (pd h (pd i (pd j H)))))
  have hf := weightedTotalDegree_pderiv_le_sub Bevel.slope f (pd g (pd h (pd i (pd j H))))
  have hg := weightedTotalDegree_pderiv_le_sub Bevel.slope g (pd h (pd i (pd j H)))
  have hh := weightedTotalDegree_pderiv_le_sub Bevel.slope h (pd i (pd j H))
  have hi := weightedTotalDegree_pderiv_le_sub Bevel.slope i (pd j H)
  have hj := weightedTotalDegree_pderiv_le_sub Bevel.slope j H
  unfold topSlope at hz hs
  omega

theorem weightKill11 (hs : topSlope H≤12) (a b c d e f g h i j k : Coord)
    (ha : Bevel.slope a=1) (hw : 13≤Bevel.slope a+Bevel.slope b+Bevel.slope c+Bevel.slope d+Bevel.slope e+Bevel.slope f+Bevel.slope g+Bevel.slope h+Bevel.slope i+Bevel.slope j+Bevel.slope k) : (pd a (pd b (pd c (pd d (pd e (pd f (pd g (pd h (pd i (pd j (pd k H)))))))))))=0 := by
  apply pderiv_eq_zero_of_notMem_vars
  rw [mem_vars_iff_degreeOf_ne_zero]
  have hz := (degreeOf_le_totalDegree (pd b (pd c (pd d (pd e (pd f (pd g (pd h (pd i (pd j (pd k H)))))))))) a).trans (slope_range _).1
  have hb := weightedTotalDegree_pderiv_le_sub Bevel.slope b (pd c (pd d (pd e (pd f (pd g (pd h (pd i (pd j (pd k H)))))))))
  have hc := weightedTotalDegree_pderiv_le_sub Bevel.slope c (pd d (pd e (pd f (pd g (pd h (pd i (pd j (pd k H))))))))
  have hd := weightedTotalDegree_pderiv_le_sub Bevel.slope d (pd e (pd f (pd g (pd h (pd i (pd j (pd k H)))))))
  have he := weightedTotalDegree_pderiv_le_sub Bevel.slope e (pd f (pd g (pd h (pd i (pd j (pd k H))))))
  have hf := weightedTotalDegree_pderiv_le_sub Bevel.slope f (pd g (pd h (pd i (pd j (pd k H)))))
  have hg := weightedTotalDegree_pderiv_le_sub Bevel.slope g (pd h (pd i (pd j (pd k H))))
  have hh := weightedTotalDegree_pderiv_le_sub Bevel.slope h (pd i (pd j (pd k H)))
  have hi := weightedTotalDegree_pderiv_le_sub Bevel.slope i (pd j (pd k H))
  have hj := weightedTotalDegree_pderiv_le_sub Bevel.slope j (pd k H)
  have hk := weightedTotalDegree_pderiv_le_sub Bevel.slope k H
  unfold topSlope at hz hs
  omega


theorem Trace.middleFourth (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (hb : H.totalDegree=11) (hn : fourth H≠0) (hs : topSlope H≤12)
    (hp : ∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    8*(131071+D.natDegree)+618832 ≤
      (∑ i,(9-μ i)) + altitude (131071+D.natDegree) H := by
  by_cases he : ((10) * (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) + (45) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) + (16) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) + (60) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) + (144) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) + (36) * (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))))=0
  · have hv := congrArg (iter 0 2) he
    simp only [iter_more,iter_zero,map_add,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,
      weightKill10 hs 0 0 0 0 0 1 1 1 1 2 (by decide) (by decide),
      weightKill10 hs 0 0 0 0 0 0 1 1 2 2 (by decide) (by decide),
      weightKill10 hs 0 0 0 0 0 0 0 2 2 2 (by decide) (by decide),
      weightKill10 hs 0 0 0 0 0 0 1 1 1 3 (by decide) (by decide),
      weightKill10 hs 0 0 0 0 0 0 0 1 2 3 (by decide) (by decide)] at hv
    have hzero := qCancel (n:=36) (by decide) (by decide) (by rw [Nat.cast_ofNat];exact hv : ((36:ℕ):Form k) * ((pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))))) = 0)
    have he : iter 0 6 (fourth H)=0 := by
      simp only [Aster71.Contact.Triple.fourth,iter_more,iter_zero,map_add,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,hzero,
        weightKill10 hs 0 0 0 0 0 0 1 1 2 2 (by decide) (by decide),
      weightKill10 hs 0 0 0 0 0 0 0 2 2 2 (by decide) (by decide),
      weightKill10 hs 0 0 0 0 0 0 1 1 1 3 (by decide) (by decide),
      weightKill10 hs 0 0 0 0 0 0 0 1 2 3 (by decide) (by decide)]
    have hw := (flat_fourth hu.le hb.le).2
    have hd : (fourth H).totalDegree≤5 := by
      by_contra! h
      exact quadIter hw rfl hn h (by have := (flat_fourth hu.le hb.le).1;omega) he
    have hbase : QBase H (fourth H) 4 :=
      ⟨full_box.mpr ⟨hd.trans (by decide),hw⟩,fun P d ht he => fourth_height ht he⟩
    have hv' := τ.collectQ g hh hu hbase hn hd (by decide) 9 3 (μ:=μ)
      (fun i => fourth_drop hu.le (hp i).divides)
    have := τ.tight
    omega
  apply τ.midEight g hh hu hb hp _ he
  simp only [iter_more,iter_zero,map_add,map_mul,map_ofNat,pderiv_mul,numeral,zero_mul,mul_zero,add_zero,zero_add,map_zero,
    weightKill11 hs 0 0 0 0 0 0 1 1 1 1 2 (by decide) (by decide),
      weightKill11 hs 0 0 0 0 0 0 0 1 1 2 2 (by decide) (by decide),
      weightKill11 hs 0 0 0 0 0 0 0 0 2 2 2 (by decide) (by decide),
      weightKill11 hs 0 0 0 0 0 0 0 1 1 1 3 (by decide) (by decide),
      weightKill11 hs 0 0 0 0 0 0 0 0 1 2 3 (by decide) (by decide),
      weightKill11 hs 0 0 0 0 0 0 0 0 0 3 3 (by decide) (by decide)]
end Aster71.Swell
end
end SpotBalance
end

section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

namespace Triple
local notation "pd" => MvPolynomial.pderiv

variable [CharP k 2130706433]
open Aster71.Bevel
theorem five_ten (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 10 ≤ m) (hz : iter 0 4 (iter 1 6 H)=0) :
    lineX α^2 ∣ tube α β (iter 0 5 (iter 1 5 H)) := by
  obtain ⟨B,hB⟩ := widebase (n:=10) ho h (by omega)
  obtain ⟨G,hG⟩ := wide3 (n:=9) ho h (by omega)
  simp only [triad,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 10 6=210 by decide,
    show Nat.choose 10 5=252 by decide,
    show Nat.choose 10 4=210 by decide,
    show Nat.choose 9 6=84 by decide,
    show Nat.choose 9 5=126 by decide,
    show Nat.choose 9 4=126 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG
  apply strip_unit (small_unit (n:=126) (by decide) (by decide))
  refine ⟨3*B-5*G,?_⟩
  apply mul_left_cancel₀ (lineX_ne α)
  linear_combination 3*hB-5*hG

theorem mixed_ten (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 10 ≤ m) (hz : iter 0 4 (iter 1 6 H)=0) :
    lineX α^2 ∣ tube α β (iter 0 5 (iter 1 4 (pd 2 H))) := by
  obtain ⟨B,hB⟩ := rowbase (n:=10) ho h (by omega)
  obtain ⟨G,hG⟩ := row1 (n:=9) ho h (by omega)
  obtain ⟨U,hU⟩ := row13 (n:=8) ho h (by omega)
  simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,
    show Nat.choose 10 6=210 by decide,
    show Nat.choose 10 5=252 by decide,
    show Nat.choose 9 6=84 by decide,
    show Nat.choose 9 5=126 by decide,
    show Nat.choose 9 4=126 by decide,
    show Nat.choose 9 3=84 by decide,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 4=70 by decide,
    show Nat.choose 8 3=56 by decide,
    Nat.cast_ofNat,one_mul,hz,map_zero,mul_zero,zero_add] at hB hG hU
  apply strip_unit (small_unit (n:=252) (by decide) (by decide))
  refine ⟨B-6*G+9*U,?_⟩
  linear_combination hB-6*hG+9*hU

theorem five_left_ten (hx : x∈H.support) (h₀ : x 0=5) (h₁ : x 1=5) (h₂ : x 2=0) (h₃ : x 3=0) :
    iter 0 5 (iter 1 5 H) ≠ 0 := by
  have he : x = (0:Shape) + Finsupp.single 0 5 + Finsupp.single 1 5 := by
    ext i;fin_cases i <;> simp [h₀,h₁,h₂,h₃]
  have hn := mem_support_iff.mp hx
  rw [he] at hn
  have hh := nonzero_after 0 (by simp) (nonzero_after 1 (by simp) hn)
  intro hz
  exact hh (by simp [hz])

theorem mixed_left_ten (hx : x∈H.support) (h₀ : x 0=5) (h₁ : x 1=4) (h₂ : x 2=1) (h₃ : x 3=0) :
    iter 0 5 (iter 1 4 (pd 2 H)) ≠ 0 := by
  have he : x = (0:Shape) + Finsupp.single 0 5 +
      Finsupp.single 1 4 + Finsupp.single 2 1 := by
    ext i;fin_cases i <;> simp [h₀,h₁,h₂,h₃]
  have hn := mem_support_iff.mp hx
  rw [he] at hn
  have hh := nonzero_after 0 (by simp) (nonzero_after 1 (by simp) (nonzero_after 2 (by simp) hn))
  rw [iter_one] at hh
  intro hz
  exact hh (by simp [hz])

end Triple
end Aster71.Contact
end
end SlopeRows
section SlopePay
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Aster71.Contact.Triple


local notation "pd" => MvPolynomial.pderiv

open Bevel
variable {x : Shape} {F : Form k}

theorem double_budget (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hn : F≠0) (hcost : altitude d F + n*d ≤ altitude d H)
    (h₁ : ∀ {α β : k} {r : ℕ}, lineX α^r ∣ tube α β H → m-1≤r → lineX α ∣ F)
    (h₂ : ∀ {α β : k} {r : ℕ}, lineX α^r ∣ tube α β H → m≤r → lineX α^2 ∣ F) :
    2*262144+n*d ≤ (∑ i,(m-μ i)) + altitude d H := by
  obtain ⟨x,hx⟩ := support_nonempty.mpr hn
  let v := fun i => if m≤μ i then 2 else if m-1≤μ i then 1 else (0:ℕ)
  have hr := roots_bound (J:=univ) (μ:=v) (grid_inj ρ) (mem_support_iff.mp hx) (fun i _ => by
    apply line_coeff.mp
    unfold v
    split
    · exact h₂ (hp i).divides ‹_›
    split
    · rw [pow_one]
      exact h₁ (hp i).divides ‹_›
    rw [pow_zero];exact one_dvd _)
  have hv : 2*262144 ≤ (∑ i,(m-μ i)) + ∑ i,v i := by
    have he : 2*262144 = ∑ _i : I,(2:ℕ) := by simp [IRSProfile.card_index]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split_ifs <;> omega)
  have ha := Raw.ceiling d F x hx
  omega

theorem to_flat_dvd {α β : k} (hs : topSlope F≤0)
    (h : lineX α^m ∣ tube α β F) : lineX α^m ∣ F := by
  have hi := (linear_shape (show topSlope F≤1 by omega)).1
  have hd := (slope_range F).1.trans hs
  refine lift_dvd (β:=β) hi hd (by decide) ?_
  intro j hj
  rw [show j=0 by omega,iter_zero]
  exact h

def Nine (H : Form k) : Prop := 16≤topSlope H ∨ iter 0 3 (iter 1 6 H) ≠ 0 ∨
  ∃ x∈H.support, Finsupp.weight Bevel.slope x=15 ∧ x.degree=11

theorem nine_budget (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hu : Raw.index H=6) (hb : H.totalDegree=12) (hs : topSlope H=15)
    (hd : 131071≤d) (hn : Nine H) :
    524286+9*d ≤ (∑ i,(9-μ i)) + altitude d H := by
  rcases hn with hh|hn|⟨x,hx,ht,hdeg⟩
  · omega
  · have hcost : altitude d (iter 0 3 (iter 1 6 H))+9*d ≤ altitude d H := by
      have ha := iter_cost 0 hn d
      have hc := iter_cost 1 (iter_source 0 hn) d
      omega
    have he {α β : k} {r : ℕ} (h : lineX α^r ∣ tube α β H) (hr : 8≤r) :
        lineX α^2 ∣ iter 0 3 (iter 1 6 H) :=
      iter_clean 0 3 (six_coord (n:=3) hu.le hs.le (by decide) h hr)
    have hc := double_budget (m:=9) hp hn hcost
      (fun h hr => (dvd_pow_self _ (by decide : 2≠0)).trans (he h hr)) (fun h hr => he h (by omega))
    omega
  have h₁ : x 0<9 := by
    rw [slope_eq,deg_eq] at ht
    rw [deg_eq] at hdeg
    omega
  have hc := crest_bound (grid_inj ρ) IRSProfile.card_index hp hx (ht.trans hs.symm) h₁ d
  rw [hdeg] at hc
  exact le_trans (by omega) hc

theorem ten_budget (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hu : Raw.index H=6) (hb : H.totalDegree=12) (hs : topSlope H=15)
    (hd : 131071≤d) (hn : ¬Nine H) :
    524286+10*d ≤ (∑ i,(10-μ i)) + altitude d H := by
  have hz : iter 0 3 (iter 1 6 H) = 0 := Classical.byContradiction fun h => hn (Or.inr (Or.inl h))
  have hz' : iter 0 4 (iter 1 6 H)=0 := by rw [iter_more,hz,map_zero]
  have hnH : H≠0 := by intro he;rw [he,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,hx'⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hnH)
    (fun y => Finsupp.weight Bevel.slope y)
  have hw : Finsupp.weight Bevel.slope x = 15 := hx'.symm.trans hs
  have hne : x.degree≠11 := fun he => hn (Or.inr (Or.inr ⟨x,hx,hw,he⟩))
  have hdeg : x.degree≤12 := (le_totalDegree hx).trans hb.le
  have hi : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  rw [ord_eq] at hi
  have he := deg_eq x
  rw [slope_eq,deg_eq] at hw
  rw [deg_eq] at hdeg hne
  by_cases ht : x.degree=12
  · have hc := crest_bound (grid_inj ρ) IRSProfile.card_index hp hx hx'.symm
      (by omega : x 0<10) d
    rw [ht] at hc
    exact le_trans (by omega) hc
  rw [deg_eq] at ht
  by_cases hy : x 1=6
  · exact (six_left hx (by omega) hy (by omega) (by omega) hz).elim
  by_cases hy' : x 1=5
  · have hf := five_left_ten hx (by omega) hy' (by omega) (by omega)
    have hc : altitude d (iter 0 5 (iter 1 5 H))+10*d ≤ altitude d H := by
      have h₁ := iter_cost 0 hf d
      have h₂ := iter_cost 1 (iter_source 0 hf) d
      omega
    have hv : topSlope (iter 0 5 (iter 1 5 H))≤0 := by
      have ha := iter_slope 0 5 (iter 1 5 H)
      have hh := iter_slope 1 5 H
      rw [show Bevel.slope 0=1 by decide] at ha
      rw [show Bevel.slope 1=2 by decide] at hh
      omega
    refine le_trans (by omega : 524286+10*d≤2*262144+10*d) (double_budget hp hf hc ?_ ?_)
    · intro α β r h hr
      rw [←pow_one (lineX α)]
      apply to_flat_dvd (β:=β) hv
      rw [pow_one]
      simpa only [iter_one,←iter_more] using five_single hu.le h (by omega) hz (le_refl 1)
    exact fun h hr => to_flat_dvd hv (five_ten hu.le h hr hz')
  have hf := mixed_left_ten hx (by omega) (by omega) (by omega) (by omega)
  have hc : altitude d (iter 0 5 (iter 1 4 (pd 2 H)))+10*d ≤ altitude d H := by
    have h₁ := iter_cost 0 hf d
    have h₂ := iter_cost 1 (iter_source 0 hf) d
    have h₃ := partial_height 2 (iter_source 1 (iter_source 0 hf)) d
    omega
  have hv : topSlope (iter 0 5 (iter 1 4 (pd 2 H)))≤0 := by
    have ha := iter_slope 0 5 (iter 1 4 (pd 2 H))
    have hh := iter_slope 1 4 (pd 2 H)
    have ht : topSlope (pd 2 H) ≤ topSlope H-2 := weightedTotalDegree_pderiv_le_sub Bevel.slope 2 H
    rw [show Bevel.slope 0=1 by decide] at ha
    rw [show Bevel.slope 1=2 by decide] at hh
    omega
  refine le_trans (by omega : 524286+10*d≤2*262144+10*d) (double_budget hp hf hc ?_ ?_)
  · intro α β r h hr
    rw [←pow_one (lineX α)]
    apply to_flat_dvd (β:=β) hv
    rw [pow_one]
    simpa only [iter_one,←iter_more] using mixed_single hu.le h (by omega) hz (le_refl 1)
  exact fun h hr => to_flat_dvd hv (mixed_ten hu.le h hr hz')

end Aster71.Swell
end
end SlopePay
end

section
set_option linter.all false

set_option Elab.async false

set_option maxRecDepth 38000

set_option maxHeartbeats 7000000

namespace Aster71.Bevel.Spot

open Swell

private def ns_small6_2_2 : List Node := [⟨1,4027357⟩, ⟨37,4045116⟩, ⟨74,4077100⟩, ⟨111,4077100⟩, ⟨148,4077285⟩, ⟨185,4077903⟩, ⟨222,4078870⟩, ⟨444,4091978⟩, ⟨666,4117480⟩, ⟨888,4155116⟩, ⟨1110,4204540⟩, ⟨1332,4265328⟩, ⟨1554,4336993⟩, ⟨1777,4419395⟩, ⟨1999,4511225⟩, ⟨2221,4612245⟩, ⟨2443,4721863⟩, ⟨2665,4839494⟩, ⟨2887,4964563⟩, ⟨3109,5096520⟩, ⟨3332,5235475⟩, ⟨3554,5379683⟩, ⟨3776,5529290⟩, ⟨3998,5683862⟩, ⟨4220,5843001⟩, ⟨4442,6006335⟩, ⟨4664,6173527⟩, ⟨4886,6344266⟩, ⟨5109,6519060⟩, ⟨5331,6696079⟩, ⟨5553,6875864⟩, ⟨5775,7058201⟩, ⟨5997,7242892⟩, ⟨6219,7429758⟩, ⟨6441,7618638⟩, ⟨6664,7810244⟩, ⟨6886,8002722⟩, ⟨7108,8196805⟩, ⟨7330,8392377⟩, ⟨7552,8589337⟩, ⟨7774,8787588⟩, ⟨7996,8987044⟩, ⟨8218,9187626⟩, ⟨8441,9390171⟩, ⟨8663,9592793⟩, ⟨8885,9796339⟩, ⟨9107,10000749⟩, ⟨9329,10205972⟩, ⟨9551,10411959⟩, ⟨9773,10618664⟩, ⟨9996,10826982⟩, ⟨10218,11035006⟩, ⟨10440,11243632⟩, ⟨10662,11452827⟩, ⟨10884,11662561⟩, ⟨11106,11872803⟩, ⟨11328,12083528⟩, ⟨11550,12294710⟩, ⟨11773,12507280⟩, ⟨11995,12719309⟩, ⟨12217,12931730⟩, ⟨12439,13144523⟩, ⟨12661,13357671⟩, ⟨12883,13571156⟩, ⟨13105,13784962⟩, ⟨13328,14000041⟩, ⟨13550,14214448⟩, ⟨13772,14429135⟩, ⟨13994,14644089⟩, ⟨14216,14859298⟩, ⟨14438,15074752⟩, ⟨14660,15290440⟩, ⟨14882,15506352⟩, ⟨15105,15723453⟩, ⟨15327,15939787⟩, ⟨15549,16160451⟩, ⟨15771,16383868⟩, ⟨15993,16607288⟩, ⟨16215,16830713⟩, ⟨16437,17054141⟩, ⟨16660,17278579⟩, ⟨16882,17502015⟩, ⟨17104,17725453⟩, ⟨17326,17948895⟩, ⟨17548,18172339⟩, ⟨17770,18395787⟩, ⟨17992,18619237⟩, ⟨18214,18842690⟩, ⟨18437,19067152⟩, ⟨18659,19290610⟩, ⟨18881,19514070⟩, ⟨19103,19737533⟩, ⟨19325,19960998⟩, ⟨19547,20184465⟩, ⟨19769,20407934⟩, ⟨19992,20632412⟩]

theorem card_small6_2_2 : Swell.CardD 2 6 56000 19992 3199 9096 2 297360 678 74538869912203508580 := by
  have hp : Swell.pageMix 2 6 56000 19992 297360 678 0 4026865 ns_small6_2_2=true := by decide +kernel
  exact Swell.cardD (cuts:=[4, 6398, 16793, 18193]) hp (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private theorem pass_small6_2_2_0_p0_0 : Coverage 2 6 56000 19992 3199 9096 2 2 297360 678 74538869912203508580 262142 767472 0 6 :=
  agree (xs:=[⟨43997, 972, 461659, 112180797568749096, 0, 7, 154004552107813, 806814917082247⟩, ⟨44154, 968, 475334, 113230402667587878, 0, 7, 180401942329961, 935697440077448⟩, ⟨44299, 938, 549951, 114589636951256794, 0, 7, 187752273894100, 920379632297449⟩, ⟨44301, 938, 550331, 114602702488508700, 0, 7, 187778852366518, 920237721114946⟩, ⟨44473, 910, 602371, 116157651719160039, 0, 7, 371567164009884, 1747156872594159⟩, ⟨44475, 910, 602763, 116171093266756180, 0, 7, 371605103495827, 1746779585063966⟩, ⟨44740, 910, 654641, 117959462329266312, 0, 7, 376708256461297, 1696217503120189⟩, ⟨44742, 910, 655032, 117973014924519575, 0, 7, 376747342200985, 1695831559624729⟩, ⟨44978, 911, 700413, 119559549499615530, 0, 7, 374830775116573, 1622315878417350⟩, ⟨44980, 911, 700804, 119573191380059985, 0, 7, 374870488782041, 1621928627462648⟩, ⟨45154, 911, 734830, 120763265041064918, 0, 7, 378357059294281, 1587903427376346⟩, ⟨45156, 911, 735221, 120776980869471033, 0, 7, 378397493367149, 1587508725138816⟩, ⟨45191, 883, 767067, 121593445323059133, 0, 7, 565011244251993, 2301778958035389⟩, ⟨45193, 883, 767471, 121607515328869409, 0, 7, 565062110085954, 2301115340006290⟩]) (by decide +kernel)

private theorem pass_small6_2_2_0_p0_1 : Coverage 2 6 56000 19992 3199 9096 2 2 297360 678 74538869912203508580 767472 965857 0 6 :=
  agree (xs:=[⟨45365, 884, 801211, 122787884635912380, 0, 7, 377147791210166, 1487325671440557⟩, ⟨45368, 884, 801816, 122808656153170523, 0, 7, 377225915837268, 1486763168273570⟩, ⟨45540, 885, 835480, 123980105675989554, 0, 7, 374977328579233, 1429746968557306⟩, ⟨45542, 885, 835882, 123994016063559669, 0, 7, 375029978398095, 1429372604892800⟩, ⟨45689, 885, 865472, 125018884297243552, 0, 7, 378929200716170, 1401461577175717⟩, ⟨45691, 885, 865874, 125032859800002604, 0, 7, 378982650750559, 1401078087948573⟩, ⟨45824, 886, 891587, 125939830416324072, 0, 7, 375740533328834, 1352236779070111⟩, ⟨45827, 886, 892190, 125960864677598048, 0, 7, 375821227484338, 1351662698409552⟩, ⟨45655, 832, 916266, 126108464682791528, 0, 7, 739656387171478, 2592284809684462⟩, ⟨45657, 832, 916695, 126123133720137249, 0, 7, 739729414739884, 2591330179516592⟩, ⟨45775, 833, 940772, 126962536003821735, 0, 7, 737175698260969, 2514677327570722⟩, ⟨45777, 833, 941200, 126977246194761180, 0, 7, 737248904985028, 2513723353458587⟩, ⟨46038, 859, 965441, 128164175471231559, 0, 7, 567222716130065, 1881549915892181⟩, ⟨46040, 859, 965856, 128178645862559051, 0, 7, 567287575016794, 1880866988471399⟩]) (by decide +kernel)

private theorem pass_small6_2_2_0_p0_2 : Coverage 2 6 56000 19992 3199 9096 2 2 297360 678 74538869912203508580 965857 1055262 0 6 :=
  agree (xs:=[⟨46162, 860, 989950, 129034671957228287, 0, 7, 564346113490964, 1819244649056320⟩, ⟨46164, 860, 990364, 129049183923817392, 0, 7, 564411187974414, 1818563059360828⟩, ⟨46273, 860, 1012942, 129841489098887317, 0, 7, 567971744037787, 1781116957819669⟩, ⟨46276, 860, 1013563, 129863332827661956, 0, 7, 568070127336227, 1780079763830003⟩, ⟨46384, 861, 1034677, 130621301054086852, 0, 7, 564670791044966, 1723947179894358⟩, ⟨46386, 861, 1035091, 130635900902165669, 0, 7, 564736518595541, 1723255967225464⟩, ⟨46482, 861, 1054953, 131333199593387451, 0, 7, 381515028541276, 1135261316523391⟩, ⟨46484, 861, 1055261, 131347395095245971, 0, 7, 381581788628935, 1135011641595721⟩]) (by decide +kernel)

private theorem pass_small6_2_2_0_p0 : Coverage 2 6 56000 19992 3199 9096 2 2 297360 678 74538869912203508580 262142 1055262 0 6 :=
  (Coverage.join pass_small6_2_2_0_p0_0 (Coverage.join pass_small6_2_2_0_p0_1 pass_small6_2_2_0_p0_2))

private theorem pass_small6_2_2_0_p1_0 : Coverage 2 6 56000 19992 3199 9096 2 2 297360 678 74538869912203508580 1055262 1279482 0 6 :=
  agree (xs:=[⟨46255, 810, 1074348, 131237958127480608, 0, 7, 732975520998644, 2126860404402872⟩, ⟨46341, 810, 1093260, 131882801719321584, 0, 7, 736625639943229, 2084309089375802⟩, ⟨46428, 810, 1112392, 132536988252127550, 0, 7, 740339519061334, 2040785603435466⟩, ⟨46521, 811, 1131390, 133204306628939125, 0, 7, 737203846361442, 1978715597387132⟩, ⟨46615, 813, 1149089, 133845382715222700, 0, 7, 726958835521489, 1902135557496617⟩, ⟨46860, 837, 1166967, 134856300960164453, 0, 7, 565476644532148, 1441041763826796⟩, ⟨46944, 837, 1184844, 135481320892330645, 0, 7, 568764652526146, 1410633712828461⟩, ⟨47029, 838, 1201443, 136080099298186622, 0, 7, 564932660924582, 1365358091176456⟩, ⟨47108, 838, 1218236, 136670422832186243, 0, 7, 568047670371462, 1336497351284052⟩, ⟨47184, 839, 1232865, 137203287979534964, 0, 7, 563854541554499, 1295165777229948⟩, ⟨47248, 839, 1246454, 137683265287728862, 0, 7, 566392662318659, 1271635185977826⟩, ⟨47305, 839, 1258555, 138111548918216917, 0, 7, 568662640555279, 1250481215708660⟩, ⟨47365, 840, 1269726, 138525525945288458, 0, 7, 563824155448894, 1215814661377528⟩, ⟨47411, 840, 1279481, 138872017227542722, 0, 7, 565661687338352, 1198727450785209⟩]) (by decide +kernel)

private theorem pass_small6_2_2_0_p1_1 : Coverage 2 6 56000 19992 3199 9096 2 2 297360 678 74538869912203508580 1279482 1325577 0 6 :=
  agree (xs:=[⟨46252, 680, 1287675, 136479231095242158, 0, 7, 1869195038095838, 3902696187576420⟩, ⟨46275, 678, 1297648, 136790207444718064, 0, 7, 1889655434947579, 3873525486803288⟩, ⟨46322, 678, 1309993, 137211364562627649, 0, 7, 1893554231767154, 3792345382243228⟩, ⟨46390, 679, 1325576, 137765628303535891, 0, 7, 1889895256235875, 3672673570191352⟩]) (by decide +kernel)

private theorem pass_small6_2_2_0_p1 : Coverage 2 6 56000 19992 3199 9096 2 2 297360 678 74538869912203508580 1055262 1325577 0 6 :=
  (Coverage.join pass_small6_2_2_0_p1_0 pass_small6_2_2_0_p1_1)

private theorem pass_small6_2_2_0_p2 : Coverage 2 6 56000 19992 3199 9096 2 2 297360 678 74538869912203508580 1325577 1426753 0 6 :=
  agree (xs:=[⟨46460, 679, 1344191, 138396784502080482, 0, 7, 1895710860174705, 3549359610888091⟩, ⟨46536, 678, 1366202, 139138497160336033, 0, 7, 1911385566104776, 3418217464188321⟩, ⟨46636, 678, 1392468, 140044384485407854, 0, 7, 1919762152586444, 3240843595433424⟩, ⟨46751, 678, 1422673, 141090368782673196, 0, 7, 1929429565438648, 3034849094413810⟩, ⟨46767, 678, 1426824, 141235876051003353, 0, 7, 1930777484705083, 3006395779655037⟩]) (by decide +kernel)

theorem plan_small6_2_2 : PlanD 2 6 2 :=
  ⟨56000,19992,3199,9096,297360,678,74538869912203508580,card_small6_2_2,(Coverage.join pass_small6_2_2_0_p0 (Coverage.join pass_small6_2_2_0_p1 pass_small6_2_2_0_p2))⟩

private def ns_small6_2_3 : List Node := [⟨1,4027357⟩, ⟨37,4045116⟩, ⟨74,4077100⟩, ⟨111,4077100⟩, ⟨148,4077285⟩, ⟨185,4077903⟩, ⟨222,4078870⟩, ⟨444,4091978⟩, ⟨666,4117480⟩, ⟨888,4155116⟩, ⟨1110,4204540⟩, ⟨1332,4265328⟩, ⟨1554,4336993⟩, ⟨1777,4419395⟩, ⟨1999,4511225⟩, ⟨2221,4612245⟩, ⟨2443,4721863⟩, ⟨2665,4839494⟩, ⟨2887,4964563⟩, ⟨3109,5096520⟩, ⟨3332,5235475⟩, ⟨3554,5379683⟩, ⟨3776,5529290⟩, ⟨3998,5683862⟩, ⟨4220,5843001⟩, ⟨4442,6006335⟩, ⟨4664,6173527⟩, ⟨4886,6344266⟩, ⟨5109,6519060⟩, ⟨5331,6696079⟩, ⟨5553,6875864⟩, ⟨5775,7058201⟩, ⟨5997,7242892⟩, ⟨6219,7429758⟩, ⟨6441,7618638⟩, ⟨6664,7810244⟩, ⟨6886,8002722⟩, ⟨7108,8196805⟩, ⟨7330,8392377⟩, ⟨7552,8589337⟩, ⟨7774,8787588⟩, ⟨7996,8987044⟩, ⟨8218,9187626⟩, ⟨8441,9390171⟩, ⟨8663,9592793⟩, ⟨8885,9796339⟩, ⟨9107,10000749⟩, ⟨9329,10205972⟩, ⟨9551,10411959⟩, ⟨9773,10618664⟩, ⟨9996,10826982⟩, ⟨10218,11035006⟩, ⟨10440,11243632⟩, ⟨10662,11452827⟩, ⟨10884,11662561⟩, ⟨11106,11872803⟩, ⟨11328,12083528⟩, ⟨11550,12294710⟩, ⟨11773,12507280⟩, ⟨11995,12719309⟩, ⟨12217,12931730⟩, ⟨12439,13144523⟩, ⟨12661,13357671⟩, ⟨12883,13571156⟩, ⟨13105,13784962⟩, ⟨13328,14000041⟩, ⟨13550,14214448⟩, ⟨13772,14429135⟩, ⟨13994,14644089⟩, ⟨14216,14859298⟩, ⟨14438,15074752⟩, ⟨14660,15290440⟩, ⟨14882,15506352⟩, ⟨15105,15723453⟩, ⟨15327,15939787⟩, ⟨15549,16160451⟩, ⟨15771,16383868⟩, ⟨15993,16607288⟩, ⟨16215,16830713⟩, ⟨16437,17054141⟩, ⟨16660,17278579⟩, ⟨16882,17502015⟩, ⟨17104,17725453⟩, ⟨17326,17948895⟩, ⟨17548,18172339⟩, ⟨17770,18395787⟩, ⟨17992,18619237⟩, ⟨18214,18842690⟩, ⟨18437,19067152⟩, ⟨18659,19290610⟩, ⟨18881,19514070⟩, ⟨19103,19737533⟩, ⟨19325,19960998⟩, ⟨19547,20184465⟩, ⟨19769,20407934⟩, ⟨19992,20632412⟩]

theorem card_small6_2_3 : Swell.CardD 2 6 56000 19992 3199 8517 3 297360 678 76030417841965075284 := by
  have hp : Swell.pageMix 2 6 56000 19992 297360 678 0 4026865 ns_small6_2_3=true := by decide +kernel
  exact Swell.cardD (cuts:=[6, 9597, 17035]) hp (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private theorem pass_small6_2_3_0_p0_0 : Coverage 2 6 56000 19992 3199 8517 2 3 297360 678 76030417841965075284 262142 797241 0 6 :=
  agree (xs:=[⟨44058, 956, 455205, 113694741163808517, 0, 7, 147298585143946, 775309505768592⟩, ⟨44048, 952, 494206, 113700926455715217, 0, 7, 172855553144668, 884112265229686⟩, ⟨44352, 923, 569876, 116080664790183474, 0, 7, 181814736624977, 877453909860066⟩, ⟨44354, 923, 570262, 116093867736458816, 0, 7, 181840903587176, 877312438073956⟩, ⟨44546, 896, 627024, 117799663410551127, 0, 7, 361349891431217, 1665131242946107⟩, ⟨44548, 896, 627422, 117813248298200136, 0, 7, 361387151395537, 1664754264186203⟩, ⟨44815, 896, 680508, 119634373432996981, 0, 7, 366435525398070, 1613804173282703⟩, ⟨44817, 896, 680905, 119648070887246434, 0, 7, 366473891727026, 1613418140091142⟩, ⟨45038, 897, 723985, 121147467822491351, 0, 7, 364104481601385, 1543150807393083⟩, ⟨45040, 897, 724383, 121161249839010544, 0, 7, 364143366243187, 1542762748135021⟩, ⟨45093, 870, 759155, 122079309424782140, 0, 7, 545550572027089, 2238964570869124⟩, ⟨45096, 870, 759769, 122100511843813727, 0, 7, 545624247743311, 2237988965113733⟩, ⟨45277, 870, 796831, 123376245251680401, 0, 7, 369338419537197, 1462699560939901⟩, ⟨45279, 870, 797240, 123390178084748726, 0, 7, 369389169228372, 1462324221013834⟩]) (by decide +kernel)

private theorem pass_small6_2_3_0_p0_1 : Coverage 2 6 56000 19992 3199 8517 2 3 297360 678 76030417841965075284 797241 1004169 0 6 :=
  agree (xs:=[⟨45465, 871, 834313, 124667028852193564, 0, 7, 367341138453840, 1402266334010271⟩, ⟨45467, 871, 834722, 124681032510413796, 0, 7, 367392495442968, 1401889171263404⟩, ⟨45631, 872, 867215, 125808516517915273, 0, 7, 364795459795353, 1346762706111162⟩, ⟨45633, 872, 867624, 125822581127464256, 0, 7, 364847304067833, 1346384867491716⟩, ⟨45771, 872, 895815, 126795119168861152, 0, 7, 368449512003837, 1320054876817305⟩, ⟨45774, 872, 896428, 126816307968039234, 0, 7, 368528364513353, 1319475613816123⟩, ⟨45626, 821, 922869, 127067788929855244, 0, 7, 715294294241436, 2488885466257098⟩, ⟨45628, 821, 923302, 127082539559184237, 0, 7, 715365255957418, 2487950764913184⟩, ⟨45750, 821, 949772, 127984279369515771, 0, 7, 719710696942093, 2430390850436541⟩, ⟨45752, 821, 950206, 127999091606360501, 0, 7, 719782206708036, 2429440675717431⟩, ⟨46024, 847, 976828, 129268011423388519, 0, 7, 548497572591379, 1795610618024156⟩, ⟨46026, 847, 977248, 129282581246714099, 0, 7, 548560678007396, 1794938316521713⟩, ⟨46152, 847, 1003747, 130202399197530118, 0, 7, 552554570327827, 1752151335053021⟩, ⟨46154, 847, 1004168, 130217029446145422, 0, 7, 552618253058659, 1751465775050163⟩]) (by decide +kernel)

private theorem pass_small6_2_3_0_p0_2 : Coverage 2 6 56000 19992 3199 8517 2 3 297360 678 76030417841965075284 1004169 1094492 0 6 :=
  agree (xs:=[⟨46278, 848, 1028977, 131096067585417125, 0, 7, 549589262668849, 1689853224943960⟩, ⟨46280, 848, 1029398, 131110742291489795, 0, 7, 549653136053157, 1689166883962675⟩, ⟨46391, 848, 1052715, 131923644681572006, 0, 7, 371708261952634, 1109253036312820⟩, ⟨46393, 848, 1053135, 131938077847125823, 0, 7, 371773282666942, 1108851426285112⟩, ⟨46496, 849, 1073451, 132652318384925149, 0, 7, 368038901026141, 1069190465053416⟩, ⟨46498, 849, 1073871, 132666786223846785, 0, 7, 368104194888846, 1068790383822333⟩, ⟨46268, 798, 1094095, 132576473032631644, 0, 7, 722658677564495, 2042487195789289⟩, ⟨46270, 798, 1094491, 132591442765556919, 0, 7, 722741969872722, 2041630820542521⟩]) (by decide +kernel)

private theorem pass_small6_2_3_0_p0 : Coverage 2 6 56000 19992 3199 8517 2 3 297360 678 76030417841965075284 262142 1094492 0 6 :=
  (Coverage.join pass_small6_2_3_0_p0_0 (Coverage.join pass_small6_2_3_0_p0_1 pass_small6_2_3_0_p0_2))

private theorem pass_small6_2_3_0_p1_0 : Coverage 2 6 56000 19992 3199 8517 2 3 297360 678 76030417841965075284 1094492 1320238 0 6 :=
  agree (xs:=[⟨46370, 799, 1115407, 133314618594824831, 0, 7, 719762408951392, 1975785483242083⟩, ⟨46463, 799, 1136140, 134019825533518873, 0, 7, 723655499386760, 1929238221109113⟩, ⟨46731, 825, 1156754, 135148691120591671, 0, 7, 547708773230519, 1417101176685890⟩, ⟨46827, 825, 1177482, 135865939973100094, 0, 7, 551356790321302, 1382943428799529⟩, ⟨46917, 825, 1196914, 136540335775130820, 0, 7, 554800077563722, 1350454296466028⟩, ⟨47009, 826, 1215249, 137195676588963097, 0, 7, 551109527801971, 1302925062644829⟩, ⟨47088, 826, 1232286, 137790342600338086, 0, 7, 554155484067987, 1274111150197819⟩, ⟨47170, 827, 1248403, 138372010046791204, 0, 7, 550073567345112, 1230906695653323⟩, ⟨47235, 827, 1262403, 138863155608443482, 0, 7, 552594628395018, 1207036369334688⟩, ⟨47292, 827, 1274680, 139294670131175480, 0, 7, 554814587269334, 1185901788430316⟩, ⟨46225, 679, 1282557, 137064803148247499, 0, 7, 1765910009160664, 3721524118998716⟩, ⟨46256, 678, 1292658, 137391799904347658, 0, 7, 1777683435668953, 3677837585327855⟩, ⟨46304, 678, 1305266, 137818663971303212, 0, 7, 1781496393410028, 3600043866901505⟩, ⟨46361, 678, 1320237, 138326562604272211, 0, 7, 1786032829077818, 3507211049619900⟩]) (by decide +kernel)

private theorem pass_small6_2_3_0_p1_1 : Coverage 2 6 56000 19992 3199 8517 2 3 297360 678 76030417841965075284 1320238 1416987 0 6 :=
  agree (xs:=[⟨46432, 678, 1338886, 138960739980321333, 0, 7, 1791696403534388, 3390870741735384⟩, ⟨46517, 678, 1361211, 139722184244605804, 0, 7, 1798495497071064, 3250572868479861⟩, ⟨46617, 678, 1387477, 140621327291819990, 0, 7, 1806397412594958, 3083859358448825⟩, ⟨46730, 678, 1416986, 141640352505055789, 0, 7, 1815255216793477, 2894641821762120⟩]) (by decide +kernel)

private theorem pass_small6_2_3_0_p1 : Coverage 2 6 56000 19992 3199 8517 2 3 297360 678 76030417841965075284 1094492 1416987 0 6 :=
  (Coverage.join pass_small6_2_3_0_p1_0 pass_small6_2_3_0_p1_1)

private theorem pass_small6_2_3_0_p2 : Coverage 2 6 56000 19992 3199 8517 2 3 297360 678 76030417841965075284 1416987 1426753 0 6 :=
  agree (xs:=[⟨46767, 678, 1426824, 141976152906933312, 0, 7, 1818163217533245, 2831045144878978⟩]) (by decide +kernel)

theorem plan_small6_2_3 : PlanD 2 6 3 :=
  ⟨56000,19992,3199,8517,297360,678,76030417841965075284,card_small6_2_3,(Coverage.join pass_small6_2_3_0_p0 (Coverage.join pass_small6_2_3_0_p1 pass_small6_2_3_0_p2))⟩

end Aster71.Bevel.Spot
end

section
set_option linter.all false

set_option Elab.async false

set_option maxRecDepth 38000

set_option maxHeartbeats 7000000

namespace Aster71.Bevel.Spot

open Swell

private def ns_small6_3_2 : List Node := [⟨1,2781086⟩, ⟨37,2798872⟩, ⟨75,2817780⟩, ⟨113,2817780⟩, ⟨150,2817780⟩, ⟨188,2817811⟩, ⟨226,2819736⟩, ⟨452,2842077⟩, ⟨679,2882865⟩, ⟨905,2940940⟩, ⟨1132,3015774⟩, ⟨1358,3105515⟩, ⟨1585,3209664⟩, ⟨1811,3325993⟩, ⟨2038,3454237⟩, ⟨2264,3592047⟩, ⟨2491,3739500⟩, ⟨2717,3894266⟩, ⟨2944,4056783⟩, ⟨3170,4224796⟩, ⟨3397,4399062⟩, ⟨3623,4577411⟩, ⟨3850,4760861⟩, ⟨4076,4947310⟩, ⟨4303,5137984⟩, ⟨4529,5330833⟩, ⟨4756,5527241⟩, ⟨4982,5725195⟩, ⟨5209,5926201⟩, ⟨5435,6128270⟩, ⟨5662,6333001⟩, ⟨5888,6538422⟩, ⟨6115,6746202⟩, ⟨6341,6954380⟩, ⟨6568,7164681⟩, ⟨6794,7375149⟩, ⟨7021,7587553⟩, ⟨7247,7799940⟩, ⟨7474,8014115⟩, ⟨7700,8228124⟩, ⟨7927,8443801⟩, ⟨8153,8659191⟩, ⟨8380,8876152⟩, ⟨8606,9092728⟩, ⟨8833,9310794⟩, ⟨9059,9528394⟩, ⟨9286,9747419⟩, ⟨9512,9965908⟩, ⟨9739,10185767⟩, ⟨9965,10405034⟩, ⟨10192,10625626⟩, ⟨10418,10845576⟩, ⟨10644,11065837⟩, ⟨10871,11287367⟩, ⟨11097,11508196⟩, ⟨11324,11730264⟩, ⟨11550,11951599⟩, ⟨11777,12174146⟩, ⟨12003,12395932⟩, ⟨12230,12618909⟩, ⟨12456,12841099⟩, ⟨12683,13064461⟩, ⟨12909,13287016⟩, ⟨13136,13510725⟩, ⟨13362,13733609⟩, ⟨13589,13957633⟩, ⟨13815,14180814⟩, ⟨14042,14405123⟩, ⟨14268,14628575⟩, ⟨14495,14853142⟩, ⟨14721,15076841⟩, ⟨14948,15301646⟩, ⟨15174,15525570⟩, ⟨15401,15750591⟩, ⟨15627,15974721⟩, ⟨15854,16202516⟩, ⟨16080,16430068⟩, ⟨16307,16658626⟩, ⟨16533,16886179⟩, ⟨16760,17114740⟩, ⟨16986,17342295⟩, ⟨17213,17570857⟩, ⟨17439,17798413⟩, ⟨17666,18026976⟩, ⟨17892,18254534⟩, ⟨18119,18483099⟩, ⟨18345,18710658⟩, ⟨18572,18939224⟩, ⟨18798,19166784⟩, ⟨19025,19395351⟩, ⟨19251,19622912⟩, ⟨19478,19851480⟩, ⟨19704,20079042⟩, ⟨19931,20307612⟩, ⟨20157,20535175⟩, ⟨20384,20763745⟩]

theorem card_small6_3_2 : Swell.CardD 3 6 56000 20384 3261 9275 2 297360 678 73525738150067641399 := by
  have hp : Swell.pageMix 3 6 56000 20384 297360 678 0 2780593 ns_small6_3_2=true := by decide +kernel
  exact Swell.cardD (cuts:=[4, 6522, 17123, 18551]) hp (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private theorem pass_small6_3_2_0_p0_0 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 393213 799750 0 6 :=
  agree (xs:=[⟨44386, 971, 545773, 118409520675744270, 0, 7, 99580760934114, 457908383922927⟩, ⟨44388, 971, 546140, 118422895302154765, 0, 7, 99599798060390, 457856484411018⟩, ⟨44497, 926, 595917, 119940779107973201, 0, 7, 401505381017082, 1769465446967482⟩, ⟨44499, 926, 596302, 119954695139778068, 0, 7, 401542393971580, 1769038837308325⟩, ⟨44778, 927, 649227, 121884540687759493, 0, 7, 400000262420754, 1681487614372864⟩, ⟨44780, 927, 649611, 121898566881487787, 0, 7, 400037686256143, 1681058940854400⟩, ⟨45021, 927, 695927, 123595168490046090, 0, 7, 404587002282949, 1628693264702408⟩, ⟨45023, 927, 696311, 123609300501019070, 0, 7, 404625078956106, 1628253832494359⟩, ⟨45223, 928, 733905, 124980604589803797, 0, 7, 202198791532130, 784671908662519⟩, ⟨45225, 928, 734289, 124994521196030578, 0, 7, 202239121830430, 784532169549695⟩, ⟨45251, 899, 764625, 125835965686417548, 0, 7, 403252598243824, 1517644316207848⟩, ⟨45253, 899, 765022, 125850247597474336, 0, 7, 403304474868743, 1517228775955034⟩, ⟨45430, 900, 799155, 127093093768293333, 0, 7, 400960888777044, 1456204281315130⟩, ⟨45433, 900, 799749, 127114618968515310, 0, 7, 401039225943098, 1455580058281487⟩]) (by decide +kernel)

private theorem pass_small6_3_2_0_p0_1 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 799750 997788 0 6 :=
  agree (xs:=[⟨45606, 900, 833993, 128359350455347906, 0, 7, 405587541733617, 1419106162704910⟩, ⟨45608, 900, 834389, 128373780360960028, 0, 7, 405640475363162, 1418678602985489⟩, ⟨45775, 901, 866431, 129555107667691684, 0, 7, 403055266176869, 1360371487165982⟩, ⟨45777, 901, 866826, 129569600614233360, 0, 7, 403108477906070, 1359943678629189⟩, ⟨45918, 901, 894705, 130593686556600702, 0, 7, 406879310373799, 1329393524988057⟩, ⟨45921, 901, 895298, 130615524293481912, 0, 7, 406959952791961, 1328736416909262⟩, ⟨45746, 846, 919656, 130901563380594537, 0, 7, 790762154182745, 2508385731928488⟩, ⟨45748, 846, 920077, 130916797512584570, 0, 7, 790836384755854, 2507351126196854⟩, ⟨45875, 848, 944476, 131824101908378268, 0, 7, 781317118713155, 2404449307172636⟩, ⟨45878, 848, 945106, 131847004287385030, 0, 7, 781427925719048, 2402912334145067⟩, ⟨46150, 874, 971058, 133095887333497552, 0, 7, 406650472861834, 1210203373345238⟩, ⟨46152, 874, 971466, 133110607004325323, 0, 7, 406717001791126, 1209768352419329⟩, ⟨46285, 875, 997380, 134060508980812813, 0, 7, 403930259905907, 1161549118438073⟩, ⟨46287, 875, 997787, 134075277821801663, 0, 7, 403997100641149, 1161114088317695⟩]) (by decide +kernel)

private theorem pass_small6_3_2_0_p0_2 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 997788 1090502 0 6 :=
  agree (xs:=[⟨46415, 875, 1023847, 135022464897611529, 0, 7, 408296459857917, 1132881564124277⟩, ⟨46417, 875, 1024254, 135037295071202162, 0, 7, 408363972405078, 1132434869643464⟩, ⟨46543, 876, 1048655, 135940762527884331, 0, 7, 405354628821201, 1086358260471205⟩, ⟨46545, 876, 1049062, 135955639868568548, 0, 7, 405422402564879, 1085910443979318⟩, ⟨46266, 822, 1060537, 135665691370892394, 0, 7, 788880519317181, 2078458097062218⟩, ⟨46306, 822, 1069205, 135976691450088617, 0, 7, 790630794954382, 2056926699789747⟩, ⟨46402, 822, 1090008, 136724759115174516, 0, 7, 794845647233933, 2004815491713646⟩, ⟨46405, 822, 1090501, 136747697766345656, 0, 7, 794977681401226, 2003653446160114⟩]) (by decide +kernel)

private theorem pass_small6_3_2_0_p0 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 393213 1090502 0 6 :=
  (Coverage.join pass_small6_3_2_0_p0_0 (Coverage.join pass_small6_3_2_0_p0_1 pass_small6_3_2_0_p0_2))

private theorem pass_small6_3_2_0_p1_0 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 1090502 1319713 0 6 :=
  agree (xs:=[⟨46510, 823, 1112003, 137532132869898857, 0, 7, 792244449820549, 1931781879648759⟩, ⟨46622, 825, 1133378, 138334514605762986, 0, 7, 782419933435881, 1844028254069608⟩, ⟨46896, 851, 1154704, 139487790168513684, 0, 7, 601758760514415, 1369286743791082⟩, ⟨46999, 851, 1176264, 140282588608246777, 0, 7, 605841796023265, 1328750205571014⟩, ⟨47101, 851, 1197615, 141072220711335058, 0, 7, 609907632194703, 1287992004449073⟩, ⟨47204, 852, 1217691, 141832505089793290, 0, 7, 606585770002822, 1234522274334165⟩, ⟨47294, 852, 1236508, 142525621763365189, 0, 7, 410879072750142, 806726978249941⟩, ⟨47385, 853, 1254009, 143181555925251330, 0, 7, 407045682597967, 772025650980611⟩, ⟨47467, 854, 1269591, 143769268256562298, 0, 7, 402834429217548, 740093626509130⟩, ⟨47532, 854, 1283149, 144267771125487299, 0, 7, 405507529198633, 724031973244188⟩, ⟨47584, 854, 1293996, 144667314827522648, 0, 7, 407655118646844, 710998522935957⟩, ⟨47630, 854, 1303591, 145021305334546394, 0, 7, 409561611542125, 699332888604844⟩, ⟨47668, 854, 1311517, 145314120276419931, 0, 7, 411141258061112, 689599184477357⟩, ⟨47508, 828, 1319712, 145174415826756693, 0, 7, 604526921943466, 995062788608833⟩]) (by decide +kernel)

private theorem pass_small6_3_2_0_p1_1 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 1319713 1354876 0 6 :=
  agree (xs:=[⟨47557, 829, 1328594, 145516233603272293, 0, 7, 597126474141104, 962649587592011⟩, ⟨47598, 829, 1337404, 145839507243518140, 0, 7, 599020534302072, 945571499386848⟩, ⟨47639, 829, 1346214, 146163317489771886, 0, 7, 601164562197698, 928752282614021⟩, ⟨47680, 829, 1354875, 146487784557665118, 0, 7, 604457041492223, 913868193480126⟩]) (by decide +kernel)

private theorem pass_small6_3_2_0_p1 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 1090502 1354876 0 6 :=
  (Coverage.join pass_small6_3_2_0_p1_0 pass_small6_3_2_0_p1_1)

private theorem pass_small6_3_2_0_p2_0 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 1354876 1445676 0 6 :=
  agree (xs:=[⟨47721, 829, 1363833, 146813674914830606, 0, 7, 608175758996909, 898707841071737⟩, ⟨47770, 830, 1372651, 147155025387007361, 0, 7, 599327205768983, 865472070235738⟩, ⟨47808, 830, 1380806, 147456415995012230, 0, 7, 601186100525390, 849454237497728⟩, ⟨47847, 830, 1389176, 147766690116501752, 0, 7, 604013606067745, 834163840502570⟩, ⟨47883, 830, 1396902, 148053935869745707, 0, 7, 607308327362533, 820815161200923⟩, ⟨47925, 831, 1404170, 148340024837761309, 0, 7, 598854262578799, 792785598252472⟩, ⟨47957, 831, 1411029, 148594746716941426, 0, 7, 600351457446647, 779059439620315⟩, ⟨47987, 831, 1417460, 148833931108658680, 0, 7, 601959715742676, 766378964577694⟩, ⟨48015, 831, 1423462, 149057727136051553, 0, 7, 603922449399585, 755050503753729⟩, ⟨48039, 831, 1428606, 149249999659779883, 0, 7, 605954787184961, 745700890906785⟩, ⟨48060, 831, 1433108, 149418516562254758, 0, 7, 607897224610523, 737651410500176⟩, ⟨48081, 831, 1437609, 149587176612395226, 0, 7, 609842991510582, 729541521487213⟩, ⟨48108, 832, 1441607, 149752373464488571, 0, 7, 599703410470314, 708265595162196⟩, ⟨48127, 832, 1445675, 149904302084141132, 0, 7, 600597449478749, 700001294466749⟩]) (by decide +kernel)

private theorem pass_small6_3_2_0_p2_1 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 1445676 1463201 0 6 :=
  agree (xs:=[⟨48147, 832, 1449957, 150064324628635804, 0, 7, 601539536486220, 691273436839818⟩, ⟨48167, 832, 1454239, 150224782062879840, 0, 7, 602868344502699, 682952894828540⟩, ⟨48188, 832, 1458735, 150393462323062765, 0, 7, 604353518686167, 674270164351127⟩, ⟨48209, 832, 1463200, 150562313015478906, 0, 7, 605966785101041, 665748862876168⟩]) (by decide +kernel)

private theorem pass_small6_3_2_0_p2 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 1354876 1463201 0 6 :=
  (Coverage.join pass_small6_3_2_0_p2_0 pass_small6_3_2_0_p2_1)

private theorem pass_small6_3_2_0_p3_0 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 1463201 1519372 0 6 :=
  agree (xs:=[⟨48231, 832, 1467941, 150739825954117926, 0, 7, 608020992409227, 657009378108214⟩, ⟨48251, 832, 1472223, 150901275596809866, 0, 7, 609891626794947, 649068434593714⟩, ⟨48271, 832, 1476505, 151062857680407998, 0, 7, 611765282414867, 641069545153222⟩, ⟨48299, 833, 1480666, 151234495115149443, 0, 7, 600949987909992, 620197333256413⟩, ⟨48319, 833, 1484943, 151395214868595920, 0, 7, 601896993333567, 611354443115141⟩, ⟨48339, 833, 1489219, 151556459620899280, 0, 7, 603271876198477, 602910572164956⟩, ⟨48359, 833, 1493496, 151717872046242393, 0, 7, 604698199385172, 594470111707888⟩, ⟨48379, 833, 1497773, 151879401293392010, 0, 7, 606126590877255, 585985108588391⟩, ⟨48398, 833, 1501836, 152033347779391700, 0, 7, 607853357656395, 578233306117154⟩, ⟨48416, 833, 1505685, 152179364331224682, 0, 7, 609552127483179, 570899383132162⟩, ⟨48433, 833, 1509321, 152317369572059458, 0, 7, 611158765910644, 563927223557648⟩, ⟨48450, 833, 1512956, 152455468493714729, 0, 7, 612767583953531, 556914813525881⟩, ⟨48465, 833, 1516163, 152577399426450221, 0, 7, 614188938568620, 550692789794861⟩, ⟨48480, 833, 1519371, 152699407525495838, 0, 7, 615611988658730, 544435140192782⟩]) (by decide +kernel)

private theorem pass_small6_3_2_0_p3_1 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 1519372 1529902 0 6 :=
  agree (xs:=[⟨48494, 833, 1522365, 152813348981220430, 0, 7, 616941697800554, 538564892068392⟩, ⟨48506, 833, 1524931, 152911064339465342, 0, 7, 618082623061539, 533510763295172⟩, ⟨48518, 833, 1527497, 153008827647067791, 0, 7, 619224632123715, 528435223494583⟩, ⟨48539, 834, 1529901, 153119501654796206, 0, 7, 605743936547529, 511376044760326⟩]) (by decide +kernel)

private theorem pass_small6_3_2_0_p3 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 1463201 1529902 0 6 :=
  (Coverage.join pass_small6_3_2_0_p3_0 pass_small6_3_2_0_p3_1)

private theorem pass_small6_3_2_0_p4_0 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 1529902 1551670 0 6 :=
  agree (xs:=[⟨48550, 834, 1532446, 153209227115642462, 0, 7, 606536216554836, 506156397756713⟩, ⟨48560, 834, 1534582, 153290454179389267, 0, 7, 607289589168184, 501836776595949⟩, ⟨48570, 834, 1536718, 153371944677971162, 0, 7, 608241195175589, 497667074092184⟩, ⟨48580, 834, 1538853, 153453466135274086, 0, 7, 609193554007069, 493484797569515⟩, ⟨48588, 834, 1540562, 153518709593171494, 0, 7, 609955982931035, 490125915788745⟩, ⟨48597, 834, 1542484, 153592132504222714, 0, 7, 610814291013431, 486337205691930⟩, ⟨48604, 834, 1543980, 153649260456432518, 0, 7, 611482285158535, 483379470917749⟩, ⟨48611, 834, 1545475, 153706402403377050, 0, 7, 612150647744384, 480416736263656⟩, ⟨48617, 834, 1546756, 153755393209229213, 0, 7, 612723823137791, 477872412263951⟩, ⟨48623, 834, 1548038, 153804398351335162, 0, 7, 613297269092389, 475320356624460⟩, ⟨48628, 834, 1549106, 153845244358409409, 0, 7, 613775347355905, 473190298845780⟩, ⟨48632, 834, 1549960, 153877926228591431, 0, 7, 614157945192862, 471484488824015⟩, ⟨48636, 834, 1550814, 153910613433124390, 0, 7, 614540663210911, 469776277855533⟩, ⟨48640, 834, 1551669, 153943308318415085, 0, 7, 614923501391524, 468063319004671⟩]) (by decide +kernel)

private theorem pass_small6_3_2_0_p4_1 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 1551670 1554098 0 6 :=
  agree (xs:=[⟨48643, 834, 1552309, 153967830052244570, 0, 7, 615210708872449, 466779954386152⟩, ⟨48646, 834, 1552950, 153992357134509247, 0, 7, 615497983926406, 465492890553716⟩, ⟨48649, 834, 1553591, 154016887219740267, 0, 7, 615785326545438, 464204472752673⟩, ⟨48652, 834, 1554097, 154041103040532748, 0, 7, 616072736721547, 463231968164243⟩]) (by decide +kernel)

private theorem pass_small6_3_2_0_p4 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 1529902 1554098 0 6 :=
  (Coverage.join pass_small6_3_2_0_p4_0 pass_small6_3_2_0_p4_1)

private theorem pass_small6_3_2_0_p5_0 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 1554098 1558291 0 6 :=
  agree (xs:=[⟨48654, 834, 1554659, 154057776585518101, 0, 7, 616264381033360, 462054883190016⟩, ⟨48656, 834, 1555086, 154074134197314140, 0, 7, 616456055364576, 461194464027788⟩, ⟨48658, 834, 1555513, 154090493143685858, 0, 7, 616647759712795, 460333442846206⟩, ⟨48660, 834, 1555940, 154106853424715346, 0, 7, 616839494075609, 459471819496795⟩, ⟨48662, 834, 1556367, 154123215040484663, 0, 7, 617031258450602, 458609593831088⟩, ⟨48663, 834, 1556581, 154131397525999020, 0, 7, 617127151891909, 458177078006602⟩, ⟨48664, 834, 1556795, 154139580345594924, 0, 7, 617223052835350, 457744411181538⟩, ⟨48665, 834, 1557008, 154147761144397711, 0, 7, 617318961280623, 457313948222253⟩, ⟨48666, 834, 1557222, 154155944631821687, 0, 7, 617414877227421, 456880979706131⟩, ⟨48667, 834, 1557435, 154164126097741284, 0, 7, 617510800675441, 456450215750430⟩, ⟨48668, 834, 1557649, 154172310253034364, 0, 7, 617606731624375, 456016945468975⟩, ⟨48669, 834, 1557863, 154180494742460365, 0, 7, 617702670073918, 455583524094015⟩, ⟨48670, 834, 1558076, 154188677209314876, 0, 7, 617798616023764, 455152308321645⟩, ⟨48671, 834, 1558290, 154196862366671523, 0, 7, 617894569473605, 454718585069923⟩]) (by decide +kernel)

private theorem pass_small6_3_2_0_p5_1 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 1558291 1558869 0 6 :=
  agree (xs:=[⟨48672, 834, 1558503, 154205045500745111, 0, 7, 617990530423132, 454287068115725⟩, ⟨48673, 834, 1558717, 154213231326073394, 0, 7, 618086498872038, 453853042912978⟩, ⟨48116, 772, 1558868, 153610022787566856, 0, 7, 1451270612481818, 1064813564542876⟩]) (by decide +kernel)

private theorem pass_small6_3_2_0_p5 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 1554098 1558869 0 6 :=
  (Coverage.join pass_small6_3_2_0_p5_0 pass_small6_3_2_0_p5_1)

private theorem pass_small6_3_2_0_p6 : Coverage 3 6 56000 20384 3261 9275 2 2 297360 678 73525738150067641399 1558869 1605097 0 6 :=
  agree (xs:=[⟨47271, 678, 1559448, 152460874288573162, 0, 9, 1389492590862974, 2405904640113394⟩, ⟨47274, 678, 1560236, 152487921035439299, 0, 9, 1389717950706197, 2402117384019042⟩, ⟨47279, 678, 1561549, 152533003732988696, 0, 9, 1390093612230174, 2395804153820819⟩, ⟨47281, 678, 1562074, 152551038044884816, 0, 9, 1390243898459128, 2393278905948797⟩, ⟨47295, 678, 1565751, 152677325533932794, 0, 9, 1391296247793311, 2375575291504052⟩, ⟨47297, 678, 1566277, 152695375638156217, 0, 9, 1391446632780226, 2373040086582008⟩, ⟨47333, 678, 1575732, 153020432663525998, 0, 9, 1394155670100684, 2327375854637608⟩, ⟨47335, 678, 1576258, 153038507681475194, 0, 9, 1394306289129927, 2324829576600563⟩, ⟨47422, 678, 1599109, 153825880294084043, 0, 9, 1400870086502103, 2213660528193350⟩, ⟨47425, 678, 1599897, 153853075507079631, 0, 9, 1401096836940369, 2209807169050241⟩, ⟨47443, 678, 1604625, 154016308739088029, 0, 9, 1402457914908912, 2186659283718662⟩, ⟨47446, 678, 1605177, 154042261810501646, 0, 9, 1402684857035648, 2184059471705671⟩]) (by decide +kernel)

theorem plan_small6_3_2 : PlanD 3 6 2 :=
  ⟨56000,20384,3261,9275,297360,678,73525738150067641399,card_small6_3_2,(Coverage.join (Coverage.join pass_small6_3_2_0_p0 (Coverage.join pass_small6_3_2_0_p1 pass_small6_3_2_0_p2)) (Coverage.join (Coverage.join pass_small6_3_2_0_p3 pass_small6_3_2_0_p4) (Coverage.join pass_small6_3_2_0_p5 pass_small6_3_2_0_p6)))⟩

private def ns_small6_3_3 : List Node := [⟨1,10060815⟩, ⟨119,10119075⟩, ⟨239,10185622⟩, ⟨359,10186189⟩, ⟨479,10188229⟩, ⟨598,10191705⟩, ⟨718,10196673⟩, ⟨1437,10256976⟩, ⟨2155,10368516⟩, ⟨2874,10529840⟩, ⟨3592,10738191⟩, ⟨4311,10991420⟩, ⟨5029,11285811⟩, ⟨5748,11619011⟩, ⟨6466,11986888⟩, ⟨7185,12387314⟩, ⟨7903,12816157⟩, ⟨8622,13271769⟩, ⟨9340,13750256⟩, ⟨10059,14250544⟩, ⟨10777,14769065⟩, ⟨11496,15305304⟩, ⟨12214,15856017⟩, ⟨12933,16421176⟩, ⟨13651,16997822⟩, ⟨14370,17586328⟩, ⟨15088,18183966⟩, ⟨15807,18791431⟩, ⟨16526,19407037⟩, ⟨17244,20029148⟩, ⟨17963,20658819⟩, ⟨18681,21293695⟩, ⟨19400,21935006⟩, ⟨20118,22580490⟩, ⟨20837,23231515⟩, ⟨21555,23885884⟩, ⟨22274,24545075⟩, ⟨22992,25206944⟩, ⟨23711,25873055⟩, ⟨24429,26541300⟩, ⟨25148,27213314⟩, ⟨25866,27887019⟩, ⟨26585,28564103⟩, ⟨27303,29242513⟩, ⟨28022,29923980⟩, ⟨28740,30606469⟩, ⟨29459,31291748⟩, ⟨30177,31977792⟩, ⟨30896,32666404⟩, ⟨31614,33355567⟩, ⟨32333,34047107⟩, ⟨33052,34739982⟩, ⟨33770,35433144⟩, ⟨34489,36128454⟩, ⟨35207,36823908⟩, ⟨35926,37521382⟩, ⟨36644,38218878⟩, ⟨37363,38918284⟩, ⟨38081,39617606⟩, ⟨38800,40318745⟩, ⟨39518,41019706⟩, ⟨40237,41722403⟩, ⟨40955,42424842⟩, ⟨41674,43128944⟩, ⟨42392,43832719⟩, ⟨43111,44538094⟩, ⟨43829,45243080⟩, ⟨44548,45949611⟩, ⟨45266,46655698⟩, ⟨45985,47363283⟩, ⟨46703,48070374⟩, ⟨47422,48778920⟩, ⟨48140,49486930⟩, ⟨48859,50196357⟩, ⟨49578,50906196⟩, ⟨50296,51628459⟩, ⟨51015,52352327⟩, ⟨51733,53075193⟩, ⟨52452,53799070⟩, ⟨53170,54521945⟩, ⟨53889,55245831⟩, ⟨54607,55968715⟩, ⟨55326,56692609⟩, ⟨56044,57415500⟩, ⟨56763,58139401⟩, ⟨57481,58862299⟩, ⟨58200,59586208⟩, ⟨58918,60309112⟩, ⟨59637,61033027⟩, ⟨60355,61755938⟩, ⟨61074,62479858⟩, ⟨61792,63202774⟩, ⟨62511,63926700⟩, ⟨63229,64649622⟩, ⟨63948,65373553⟩, ⟨64667,66097486⟩]

theorem card_small6_3_3 : Swell.CardD 3 6 178000 64667 10232 27548 3 1225124 2155 7837709598559808782078 := by
  have hp : Swell.pageMix 3 6 178000 64667 1225124 2155 0 10060323 ns_small6_3_3=true := by decide +kernel
  exact Swell.cardD (cuts:=[6, 30696, 55097]) hp (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private theorem pass_small6_3_3_0_p0_0 : Coverage 3 6 178000 64667 10232 27548 2 3 1225124 2155 7837709598559808782078 393213 846758 0 6 :=
  agree (xs:=[⟨141182, 3015, 565712, 12198621154135650153, 0, 7, 9765892327187976, 44164301904782800⟩, ⟨141189, 3015, 566126, 12200135478117389529, 0, 7, 9767961779410070, 44158234197781699⟩, ⟨141722, 2880, 627864, 12395913543805304720, 0, 7, 39168997523266018, 167847366393206387⟩, ⟨141729, 2880, 628297, 12397489995980526989, 0, 7, 39172995067700952, 167799792169483216⟩, ⟨142663, 2880, 686115, 12608810911021740294, 0, 7, 39712165931495075, 161350519272392352⟩, ⟨142670, 2880, 686548, 12610401906080361224, 0, 7, 39716249079839689, 161301507235885481⟩, ⟨143449, 2885, 733416, 12782221921538356036, 0, 7, 19604129584178437, 76114223668979535⟩, ⟨143457, 2885, 733911, 12784015006464762474, 0, 7, 19609068463655752, 76096371851862633⟩, ⟨143621, 2797, 768933, 12885717220924030975, 0, 7, 39320987267136186, 147338654044539119⟩, ⟨143628, 2797, 769379, 12887327420234092755, 0, 7, 39326564545947368, 147292644075217691⟩, ⟨144248, 2797, 808898, 13030395220767006093, 0, 7, 39824401109191122, 143153578797911330⟩, ⟨144255, 2797, 809344, 13032015528694962328, 0, 7, 39830064945711360, 143106173057165500⟩, ⟨144850, 2800, 846311, 13167634231948862298, 0, 7, 39637361795093351, 136824228292736045⟩, ⟨144857, 2800, 846757, 13169262923186233162, 0, 7, 39643065152283126, 136776468787831577⟩]) (by decide +kernel)

private theorem pass_small6_3_3_0_p0_1 : Coverage 3 6 178000 64667 10232 27548 2 3 1225124 2155 7837709598559808782078 846758 1053744 0 6 :=
  agree (xs:=[⟨145412, 2802, 881432, 13296996737439733638, 0, 7, 39644320926791895, 131536863669507956⟩, ⟨145419, 2802, 881877, 13298633427773850845, 0, 7, 39650070124481593, 131488631482107005⟩, ⟨145871, 2804, 909953, 13402746891557553593, 0, 7, 39567591919146863, 126977368945152496⟩, ⟨145878, 2804, 910398, 13404390057201945469, 0, 7, 39573371916337749, 126928740288666191⟩, ⟨145353, 2634, 936650, 13439189897188545250, 0, 7, 77887972840383869, 242020094318282023⟩, ⟨145360, 2634, 937124, 13440909225728677980, 0, 7, 77896001785718460, 241904193594822904⟩, ⟨146298, 2722, 966745, 13581961863930824468, 0, 7, 39293858626201701, 117586134459567308⟩, ⟨146306, 2722, 967269, 13583854390699748276, 0, 7, 39302002382630679, 117531943671540628⟩, ⟨146758, 2722, 996873, 13691030011143968840, 0, 7, 39764758958106461, 114425162960606846⟩, ⟨146765, 2722, 997332, 13692693725948246852, 0, 7, 39771966061093200, 114376263207781124⟩, ⟨147241, 2726, 1026929, 13801975466584639131, 0, 7, 39330252338196818, 108665455523499209⟩, ⟨147249, 2726, 1027453, 13803883829171753566, 0, 7, 39338521733710300, 108609669190742610⟩, ⟨147644, 2726, 1053285, 13898292748756567593, 0, 7, 39748778181572550, 105825450963063414⟩, ⟨147651, 2726, 1053743, 13899969202529563031, 0, 7, 39756082882460820, 105775439588355144⟩]) (by decide +kernel)

private theorem pass_small6_3_3_0_p0_2 : Coverage 3 6 178000 64667 10232 27548 2 3 1225124 2155 7837709598559808782078 1053744 1149298 0 6 :=
  agree (xs:=[⟨148034, 2728, 1077966, 13989702459196447396, 0, 7, 39687193839002304, 101924920578651089⟩, ⟨148041, 2728, 1078423, 13991384302665882757, 0, 7, 39694536588221622, 101874578130468397⟩, ⟨147332, 2564, 1101101, 14002309972234125536, 0, 7, 77528605730669048, 192267357744356542⟩, ⟨147339, 2564, 1101588, 14004067827682460752, 0, 7, 77538085777384617, 192146820856220398⟩, ⟨147678, 2566, 1124245, 14086940882446519427, 0, 7, 77523863038943688, 185411219386135763⟩, ⟨147685, 2566, 1124731, 14088703644080496575, 0, 7, 77533364984323029, 185290202440466955⟩, ⟨148589, 2649, 1148862, 14214947446845309726, 0, 7, 58989849347897061, 135544516813696698⟩, ⟨148596, 2649, 1149297, 14216671994590748939, 0, 7, 58998357306963047, 135466164582354815⟩]) (by decide +kernel)

private theorem pass_small6_3_3_0_p0 : Coverage 3 6 178000 64667 10232 27548 2 3 1225124 2155 7837709598559808782078 393213 1149298 0 6 :=
  (Coverage.join pass_small6_3_3_0_p0_0 (Coverage.join pass_small6_3_3_0_p0_1 pass_small6_3_3_0_p0_2))

private theorem pass_small6_3_3_0_p1_0 : Coverage 3 6 178000 64667 10232 27548 2 3 1225124 2155 7837709598559808782078 1149298 1370879 0 6 :=
  agree (xs:=[⟨148975, 2651, 1173918, 14308225284469798622, 0, 7, 58983890432447827, 129893082198970570⟩, ⟨149355, 2653, 1198533, 14400259179974355342, 0, 7, 58970770225685168, 124326906177292247⟩, ⟨149705, 2654, 1221574, 14486314427916627272, 0, 7, 59160569527931758, 119527171173925601⟩, ⟨150041, 2656, 1243172, 14566599017947312017, 0, 7, 39625867551988370, 76794769271495283⟩, ⟨150338, 2658, 1262122, 14637063610008517330, 0, 7, 39513291532813412, 73720240310800608⟩, ⟨150592, 2659, 1278660, 14698355290028011041, 0, 7, 39590527117676388, 71366673383138681⟩, ⟨150816, 2660, 1293174, 14752351269755462690, 0, 7, 39630517969392121, 69244557977892349⟩, ⟨151013, 2661, 1305869, 14799751777164219216, 0, 7, 39636672836957694, 67335803875702776⟩, ⟨151166, 2661, 1316119, 14837656934369127868, 0, 7, 39831962355559697, 66110111257146461⟩, ⟨150713, 2581, 1327073, 14834076086831964205, 0, 7, 59017759683443033, 95487134810706115⟩, ⟨150880, 2582, 1338071, 14874990518082336997, 0, 7, 58981175340606810, 92953444955221536⟩, ⟨151046, 2583, 1348992, 14915692801765024211, 0, 7, 58942476827360466, 90436894892272806⟩, ⟨151212, 2584, 1359905, 14956436750174820928, 0, 7, 58904438752125906, 87926352646429516⟩, ⟨151379, 2585, 1370878, 14997484396948581259, 0, 7, 58882345165171184, 85428636825482277⟩]) (by decide +kernel)

private theorem pass_small6_3_3_0_p1_1 : Coverage 3 6 178000 64667 10232 27548 2 3 1225124 2155 7837709598559808782078 1370879 1410727 0 6 :=
  agree (xs:=[⟨151546, 2586, 1381842, 15038577165551928980, 0, 7, 58864068098454569, 82940168949575704⟩, ⟨151695, 2586, 1392114, 15076711502418219702, 0, 7, 59255310092065982, 81169539686508779⟩, ⟨151843, 2587, 1401757, 15113019505729045501, 0, 7, 59169597741774929, 78875567479192761⟩, ⟨151982, 2588, 1410726, 15147033036482699699, 0, 7, 59058809192183360, 76707242407816278⟩]) (by decide +kernel)

private theorem pass_small6_3_3_0_p1 : Coverage 3 6 178000 64667 10232 27548 2 3 1225124 2155 7837709598559808782078 1149298 1410727 0 6 :=
  (Coverage.join pass_small6_3_3_0_p1_0 pass_small6_3_3_0_p1_1)

private theorem pass_small6_3_3_0_p2_0 : Coverage 3 6 178000 64667 10232 27548 2 3 1225124 2155 7837709598559808782078 1410727 1507349 0 6 :=
  agree (xs:=[⟨152113, 2589, 1419230, 15179053470586654794, 0, 7, 58954199295687588, 74658886968174677⟩, ⟨152236, 2590, 1427130, 15209035555076101539, 0, 7, 58842915031270260, 72744661452003253⟩, ⟨152337, 2590, 1434082, 15235002926202411829, 0, 7, 59061444846345181, 71448523084458805⟩, ⟨152432, 2590, 1440621, 15259504764670725654, 0, 7, 59328482396293958, 70291659183704219⟩, ⟨152535, 2591, 1447134, 15284348686200368258, 0, 7, 59116636345350733, 68571906459058716⟩, ⟨152630, 2591, 1453671, 15308901297040038929, 0, 7, 59388710341788582, 67406539655853522⟩, ⟨152739, 2592, 1460589, 15335320669143245035, 0, 7, 59194388941959122, 65623839306432091⟩, ⟨152839, 2592, 1467467, 15361218246956683828, 0, 7, 59481883014510822, 64381904619805473⟩, ⟨152949, 2593, 1474445, 15387924709870892693, 0, 7, 59290849550999853, 62596873522126275⟩, ⟨153058, 2594, 1481350, 15414400678036200180, 0, 7, 59118516026104633, 60857720416032760⟩, ⟨153159, 2594, 1488292, 15440611803947442808, 0, 7, 59388859546891314, 59563303447385341⟩, ⟨153262, 2595, 1494776, 15465542873491332168, 0, 7, 59186433770429525, 57896336409573528⟩, ⟨153356, 2595, 1501234, 15489996006473742257, 0, 7, 59450661142429255, 56690218609219839⟩, ⟨153445, 2595, 1507348, 15513183648247603570, 0, 7, 59709418041231007, 55544354494852107⟩]) (by decide +kernel)

private theorem pass_small6_3_3_0_p2_1 : Coverage 3 6 178000 64667 10232 27548 2 3 1225124 2155 7837709598559808782078 1507349 1529137 0 6 :=
  agree (xs:=[⟨153537, 2596, 1513067, 15535275638396105829, 0, 7, 59467113336357459, 54021602259852710⟩, ⟨153629, 2597, 1518782, 15557379814035227742, 0, 7, 59234287418570162, 52518730235953336⟩, ⟨153707, 2597, 1524137, 15577735860783480502, 0, 7, 59452385476049619, 51497626181263393⟩, ⟨153780, 2597, 1529136, 15596812514142127052, 0, 7, 59665856183968659, 50544726115317993⟩]) (by decide +kernel)

private theorem pass_small6_3_3_0_p2 : Coverage 3 6 178000 64667 10232 27548 2 3 1225124 2155 7837709598559808782078 1410727 1529137 0 6 :=
  (Coverage.join pass_small6_3_3_0_p2_0 pass_small6_3_3_0_p2_1)

private theorem pass_small6_3_3_0_p3_0 : Coverage 3 6 178000 64667 10232 27548 2 3 1225124 2155 7837709598559808782078 1529137 1588205 0 6 :=
  agree (xs:=[⟨153858, 2598, 1533894, 15615269983193711115, 0, 7, 59382772908803780, 49227100930625789⟩, ⟨153918, 2598, 1538011, 15630977873531281540, 0, 7, 59550212303268725, 48430662200910094⟩, ⟨153974, 2598, 1541854, 15645651210181321572, 0, 7, 59704339320786373, 47680751211110186⟩, ⟨154036, 2599, 1545495, 15659930553090999056, 0, 7, 59363878565961937, 46584330839853653⟩, ⟨154086, 2599, 1548925, 15673042465603035633, 0, 7, 59501706850546574, 45913943341962476⟩, ⟨154129, 2599, 1551875, 15684325258706659965, 0, 7, 59620385070517685, 45334590822186892⟩, ⟨154170, 2599, 1554687, 15695088693548202125, 0, 7, 59733668945596882, 44779971647337927⟩, ⟨154208, 2599, 1557293, 15705069389548759239, 0, 7, 59838773152375731, 44263900826632061⟩, ⟨154215, 2596, 1559628, 15712935995474058033, 0, 7, 61394610527673156, 44867922575647613⟩, ⟨150798, 2212, 1563084, 15589120350582743929, 0, 9, 114612634751793186, 196861925503352778⟩, ⟨150369, 2155, 1570172, 15589209896360406832, 0, 9, 128632177305850289, 217464260383804776⟩, ⟨150377, 2155, 1570833, 15591499001949503982, 0, 9, 128650324450419298, 217170546054177080⟩, ⟨150580, 2155, 1587625, 15649663657288175942, 0, 9, 129111469006995827, 209678574153912729⟩, ⟨150587, 2155, 1588204, 15651671693668699057, 0, 9, 129127393167548309, 209419230253641103⟩]) (by decide +kernel)

private theorem pass_small6_3_3_0_p3_1 : Coverage 3 6 178000 64667 10232 27548 2 3 1225124 2155 7837709598559808782078 1588205 1605097 0 6 :=
  agree (xs:=[⟨150785, 2155, 1604583, 15708536813725556941, 0, 9, 129578441144559517, 202054560284950867⟩, ⟨150793, 2155, 1605177, 15710803550552272421, 0, 9, 129596690479321566, 201789359829010473⟩]) (by decide +kernel)

private theorem pass_small6_3_3_0_p3 : Coverage 3 6 178000 64667 10232 27548 2 3 1225124 2155 7837709598559808782078 1529137 1605097 0 6 :=
  (Coverage.join pass_small6_3_3_0_p3_0 pass_small6_3_3_0_p3_1)

theorem plan_small6_3_3 : PlanD 3 6 3 :=
  ⟨178000,64667,10232,27548,1225124,2155,7837709598559808782078,card_small6_3_3,(Coverage.join (Coverage.join pass_small6_3_3_0_p0 pass_small6_3_3_0_p1) (Coverage.join pass_small6_3_3_0_p2 pass_small6_3_3_0_p3))⟩

end Aster71.Bevel.Spot
end

section
set_option linter.all false

set_option Elab.async false

set_option maxRecDepth 38000

set_option maxHeartbeats 7000000

namespace Aster71.Bevel.Spot

open Swell

private def ns_small6_4_2 : List Node := [⟨1,12132639⟩, ⟨168,12215138⟩, ⟨337,12299244⟩, ⟨506,12299244⟩, ⟨675,12299244⟩, ⟨844,12299244⟩, ⟨1013,12304486⟩, ⟨2026,12408003⟩, ⟨3040,12595497⟩, ⟨4053,12862734⟩, ⟨5066,13204909⟩, ⟨6080,13616771⟩, ⟨7093,14091417⟩, ⟨8106,14623049⟩, ⟨9120,15206257⟩, ⟨10133,15834210⟩, ⟨11146,16502233⟩, ⟨12160,17206307⟩, ⟨13173,17940819⟩, ⟨14186,18702720⟩, ⟨15200,19489527⟩, ⟨16213,20296832⟩, ⟨17226,21122918⟩, ⟨18240,21966464⟩, ⟨19253,22823930⟩, ⟨20266,23694511⟩, ⟨21280,24577664⟩, ⟨22293,25470409⟩, ⟨23306,26372533⟩, ⟨24320,27283992⟩, ⟨25333,28202158⟩, ⟨26346,29127196⟩, ⟨27360,30059385⟩, ⟨28373,30996317⟩, ⟨29386,31938402⟩, ⟨30400,32886130⟩, ⟨31413,33837230⟩, ⟨32427,34793223⟩, ⟨33440,35751902⟩, ⟨34453,36713921⟩, ⟨35467,37679976⟩, ⟨36480,38647927⟩, ⟨37493,39618517⟩, ⟨38507,40592514⟩, ⟨39520,41567824⟩, ⟨40533,42545250⟩, ⟨41547,43525615⟩, ⟨42560,44506854⟩, ⟨43573,45489813⟩, ⟨44587,46475355⟩, ⟨45600,47461435⟩, ⟨46613,48448931⟩, ⟨47627,49438735⟩, ⟨48640,50428816⟩, ⟨49653,51420075⟩, ⟨50667,52413427⟩, ⟨51680,53406849⟩, ⟨52693,54401262⟩, ⟨53707,55397597⟩, ⟨54720,56393837⟩, ⟨55733,57390919⟩, ⟨56747,58389785⟩, ⟨57760,59388423⟩, ⟨58773,60387782⟩, ⟨59787,61388812⟩, ⟨60800,62389507⟩, ⟨61814,63391812⟩, ⟨62827,64393719⟩, ⟨63840,65396191⟩, ⟨64854,66400191⟩, ⟨65867,67403716⟩, ⟨66880,68407733⟩, ⟨67894,69413211⟩, ⟨68907,70418148⟩, ⟨69920,71423516⟩, ⟨70934,72430290⟩, ⟨71947,73436467⟩, ⟨72960,74450065⟩, ⟨73974,75471051⟩, ⟨74987,76491033⟩, ⟨76000,77511018⟩, ⟨77014,78532012⟩, ⟨78027,79552003⟩, ⟨79040,80571996⟩, ⟨80054,81592999⟩, ⟨81067,82612998⟩, ⟨82080,83632999⟩, ⟨83094,84654009⟩, ⟨84107,85674015⟩, ⟨85120,86694022⟩, ⟨86134,87715039⟩, ⟨87147,88735051⟩, ⟨88160,89755065⟩, ⟨89174,90776087⟩, ⟨90187,91796104⟩, ⟨91201,92817130⟩]

theorem card_small6_4_2 : Swell.CardD 4 6 242675 91201 14390 41498 2 1288604 3127 28919956932654854450281 := by
  have hp : Swell.pageMix 4 6 242675 91201 1288604 3127 0 12132147 ns_small6_4_2=true := by decide +kernel
  exact Swell.cardD (cuts:=[4, 28780, 76811, 82997]) hp (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private theorem pass_small6_4_2_0_p0_0 : Coverage 4 6 242675 91201 14390 41498 2 2 1288604 3127 28919956932654854450281 524284 783235 0 6 :=
  agree (xs:=[⟨194260, 4161, 583473, 45205138900643832392, 0, 7, 129760734989527005, 536544581449138546⟩, ⟨193710, 3981, 640806, 45229940291757469417, 0, 7, 155878967881778395, 610448259076819230⟩, ⟨194476, 4114, 651765, 45438794913222368154, 0, 7, 79517627397701353, 308080149108233642⟩, ⟨195110, 4116, 678890, 45810841599429008717, 0, 7, 79387933676978274, 299363108240630552⟩, ⟨195119, 4116, 679280, 45816188478732239354, 0, 7, 79402776566949401, 299300949089025283⟩, ⟨195634, 4118, 701225, 46118758938799926543, 0, 7, 79077550358085254, 291455179910755801⟩, ⟨195644, 4118, 701658, 46124720510760546004, 0, 7, 79094112723642811, 291385578821688070⟩, ⟨194923, 3855, 719393, 46228762490847648557, 0, 7, 233065144313278602, 842852732299286603⟩, ⟨194932, 3855, 719809, 46234387395606437032, 0, 7, 233089143300338683, 842569629379161968⟩, ⟨195364, 3855, 739789, 46504846564468412012, 0, 7, 234243214701292723, 828887894026066024⟩, ⟨195374, 3855, 740252, 46511118148909003502, 0, 7, 234269977991835924, 828568829250498368⟩, ⟨195848, 3858, 761545, 46802097300457675005, 0, 7, 233749817616531872, 807742475646702492⟩, ⟨195857, 3858, 761961, 46807758511431838739, 0, 7, 233773893111998782, 807454691500830601⟩, ⟨196932, 3990, 783234, 47177929271583421661, 0, 7, 157534068503824177, 531338548344281121⟩]) (by decide +kernel)

private theorem pass_small6_4_2_0_p0_1 : Coverage 4 6 242675 91201 14390 41498 2 2 1288604 3127 28919956932654854450281 783235 949256 0 6 :=
  agree (xs:=[⟨196942, 3990, 783681, 47184101170664390512, 0, 7, 157555947668053670, 531143683826258581⟩, ⟨197509, 3990, 809019, 47534785440835751222, 0, 7, 158800181430486884, 519989056921277408⟩, ⟨197519, 3990, 809465, 47540982892562421440, 0, 7, 158822189677925178, 519790909707904072⟩, ⟨198096, 3992, 834808, 47894551555107164970, 0, 7, 158891441179736778, 504656586240259101⟩, ⟨198106, 3992, 835254, 47900773202778977896, 0, 7, 158913498552721709, 504456274595811750⟩, ⟨198689, 3995, 860611, 48256850469195782330, 0, 7, 158389988802760649, 487473491730206595⟩, ⟨198699, 3995, 861058, 48263095922409809076, 0, 7, 158412053423068868, 487271280111636106⟩, ⟨199205, 3997, 883175, 48573935799465496801, 0, 7, 80115051197795593, 239672495711892836⟩, ⟨199215, 3997, 883621, 48580068458743250298, 0, 7, 80138448334949896, 239606146729311768⟩, ⟨198313, 3741, 904317, 48673347606725925144, 0, 7, 234770904331213787, 683407190762335195⟩, ⟨198323, 3741, 904793, 48679777977839847048, 0, 7, 234804035875656460, 683077278943031310⟩, ⟨198801, 3744, 926794, 48979502167683734332, 0, 7, 234536084000484515, 662613823866908407⟩, ⟨198811, 3744, 927270, 48985952762334593670, 0, 7, 234569260350467053, 662281624140751963⟩, ⟨199295, 3748, 949255, 49287498335864549526, 0, 7, 233697654793338394, 640221422147715610⟩]) (by decide +kernel)

private theorem pass_small6_4_2_0_p0_2 : Coverage 4 6 242675 91201 14390 41498 2 2 1288604 3127 28919956932654854450281 949256 949724 0 6 :=
  agree (xs:=[⟨199305, 3748, 949723, 49293960941804182825, 0, 7, 233730836004601473, 639895048432504268⟩]) (by decide +kernel)

private theorem pass_small6_4_2_0_p0 : Coverage 4 6 242675 91201 14390 41498 2 2 1288604 3127 28919956932654854450281 524284 949724 0 6 :=
  (Coverage.join pass_small6_4_2_0_p0_0 (Coverage.join pass_small6_4_2_0_p0_1 pass_small6_4_2_0_p0_2))

private theorem pass_small6_4_2_0_p1_0 : Coverage 4 6 242675 91201 14390 41498 2 2 1288604 3127 28919956932654854450281 949724 1289374 0 6 :=
  agree (xs:=[⟨200534, 3875, 973612, 49724980904251651759, 0, 7, 158728977988355661, 420094347207844648⟩, ⟨201104, 3878, 999029, 50079195867221444327, 0, 7, 158499679766785093, 404119645933092194⟩, ⟨201708, 3881, 1025969, 50456247204774848023, 0, 7, 158366281394197887, 387504548792458000⟩, ⟨202277, 3884, 1051261, 50812053251344094097, 0, 7, 158129959741512602, 371669708423363808⟩, ⟨202759, 3884, 1073387, 51122149993660810660, 0, 7, 159526012343761105, 361486367517199050⟩, ⟨201652, 3636, 1095520, 51190016537756850211, 0, 7, 312296531688906358, 681297356878059011⟩, ⟨202177, 3643, 1119019, 51521404740744684691, 0, 7, 309857467414922072, 648200252469127160⟩, ⟨203523, 3768, 1144030, 51998129669967288402, 0, 7, 157575503270137356, 314602800748868594⟩, ⟨204084, 3768, 1170576, 52363946236605704933, 0, 7, 159537535788116192, 302364478704871245⟩, ⟨204666, 3771, 1197125, 52734680712141106549, 0, 7, 159645191503736770, 286400223943972900⟩, ⟨205249, 3774, 1223679, 53107232257604382150, 0, 7, 159758022076830160, 270419875572531190⟩, ⟨205804, 3778, 1248526, 53458823099165706486, 0, 7, 159121274462781365, 254259946620826180⟩, ⟨206288, 3781, 1270321, 53767947645299169790, 0, 7, 158882192638939226, 240668241363651972⟩, ⟨206707, 3783, 1289373, 54038380028220267639, 0, 7, 159065380578059353, 229385234894048734⟩]) (by decide +kernel)

private theorem pass_small6_4_2_0_p1_1 : Coverage 4 6 242675 91201 14390 41498 2 2 1288604 3127 28919956932654854450281 1289374 1350074 0 6 :=
  agree (xs:=[⟨207076, 3785, 1306049, 54276139820628940027, 0, 7, 159070881528312227, 219274049897866521⟩, ⟨206444, 3665, 1319602, 54315909178755026631, 0, 7, 236094288078455654, 313242102702481042⟩, ⟨206781, 3668, 1334865, 54533481185395681954, 0, 7, 235132921259239730, 298276278566241604⟩, ⟨207094, 3668, 1350073, 54747937475439536667, 0, 7, 237224503851319076, 287167219088175340⟩]) (by decide +kernel)

private theorem pass_small6_4_2_0_p1 : Coverage 4 6 242675 91201 14390 41498 2 2 1288604 3127 28919956932654854450281 949724 1350074 0 6 :=
  (Coverage.join pass_small6_4_2_0_p1_0 pass_small6_4_2_0_p1_1)

private theorem pass_small6_4_2_0_p2_0 : Coverage 4 6 242675 91201 14390 41498 2 2 1288604 3127 28919956932654854450281 1350074 1547791 0 6 :=
  agree (xs:=[⟨207451, 3671, 1366277, 54979738827653371983, 0, 7, 236197017648198623, 271323286923921215⟩, ⟨207801, 3673, 1382497, 55211613084635531184, 0, 7, 236321925844417058, 256844496041896894⟩, ⟨208114, 3673, 1397691, 55427920459805845680, 0, 7, 238741321526964214, 245636427061634647⟩, ⟨208432, 3676, 1411936, 55633572959926003588, 0, 7, 237268850251040299, 231228153891118107⟩, ⟨208742, 3678, 1426170, 55838842582121870490, 0, 7, 237087268521108015, 218177735553581287⟩, ⟨209007, 3679, 1438613, 56018169773435818644, 0, 7, 237899198873914670, 207632718688810573⟩, ⟨209297, 3681, 1451852, 56210062373192466070, 0, 7, 237558437453619084, 195337949473867065⟩, ⟨209605, 3683, 1465949, 56414769137147811315, 0, 7, 237367282578127627, 182416155419700078⟩, ⟨209895, 3683, 1479988, 56617863831912580549, 0, 7, 239763578457239784, 171417275799938071⟩, ⟨210203, 3685, 1494061, 56823262357923776371, 0, 7, 239580315782843984, 158424567563541757⟩, ⟨210512, 3687, 1508168, 57029640292390417115, 0, 7, 239407232083674125, 145426669397507096⟩, ⟨210820, 3689, 1522211, 57235589053363775963, 0, 7, 239227684182870283, 132502226276137736⟩, ⟨211111, 3691, 1535418, 57429792593494664563, 0, 7, 238907809684234105, 120288711489115490⟩, ⟨211385, 3693, 1547790, 57612182544053135449, 0, 7, 238446656670596936, 108802930009117596⟩]) (by decide +kernel)

private theorem pass_small6_4_2_0_p2_1 : Coverage 4 6 242675 91201 14390 41498 2 2 1288604 3127 28919956932654854450281 1547791 1596243 0 6 :=
  agree (xs:=[⟨211643, 3695, 1559376, 57783412966045098643, 0, 7, 237833499798413813, 98011600430384232⟩, ⟨210807, 3578, 1570240, 57882046368011967666, 0, 7, 390174791579744339, 144621749109792474⟩, ⟨211071, 3580, 1582484, 58061727838377253348, 0, 9, 157575939384784830, 208622936166838576⟩, ⟨211366, 3582, 1596242, 58255938475854883405, 0, 9, 157566021554724283, 200340330171058812⟩]) (by decide +kernel)

private theorem pass_small6_4_2_0_p2 : Coverage 4 6 242675 91201 14390 41498 2 2 1288604 3127 28919956932654854450281 1350074 1596243 0 6 :=
  (Coverage.join pass_small6_4_2_0_p2_0 pass_small6_4_2_0_p2_1)

private theorem pass_small6_4_2_0_p3 : Coverage 4 6 242675 91201 14390 41498 2 2 1288604 3127 28919956932654854450281 1596243 1783441 0 6 :=
  agree (xs:=[⟨211660, 3582, 1610892, 58460675671594604699, 0, 9, 158954485496157977, 193222497708262285⟩, ⟨211991, 3584, 1626433, 58680657103182879643, 0, 9, 159119470488975137, 183989778656794268⟩, ⟨212351, 3587, 1642928, 58915711535317739610, 0, 9, 158720693494980672, 173541422313378716⟩, ⟨212703, 3589, 1659473, 59151118948883855716, 0, 9, 158988573175126509, 163799884328531807⟩, ⟨213064, 3592, 1675967, 59384992130782893939, 0, 10, 79601250231735347, 156602912819908810⟩, ⟨213417, 3594, 1692520, 59616897689208113625, 0, 10, 79854743149973154, 152059217670992657⟩, ⟨213779, 3597, 1709013, 59849776522150798553, 0, 9, 79437606508544496, 66829419809627065⟩, ⟨214091, 3597, 1724478, 60065526360437318284, 0, 10, 80939532607421439, 144257525126300869⟩, ⟨214404, 3599, 1739000, 60270944297895445648, 0, 10, 81012666934651482, 139900010091076347⟩, ⟨209979, 3127, 1756247, 59945406107671460867, 0, 10, 399027835111727140, 662824530471405975⟩, ⟨210448, 3127, 1782987, 60304286353768791254, 0, 10, 402056832678270642, 626844184545280301⟩, ⟨210458, 3127, 1783530, 60311911721859932201, 0, 10, 402121558953368020, 626112152056283968⟩]) (by decide +kernel)

theorem plan_small6_4_2 : PlanD 4 6 2 :=
  ⟨242675,91201,14390,41498,1288604,3127,28919956932654854450281,card_small6_4_2,(Coverage.join (Coverage.join pass_small6_4_2_0_p0 pass_small6_4_2_0_p1) (Coverage.join pass_small6_4_2_0_p2 pass_small6_4_2_0_p3))⟩

private def ns_small6_4_3 : List Node := [⟨1,2779864⟩, ⟨37,2797646⟩, ⟨75,2816551⟩, ⟨113,2816551⟩, ⟨150,2816551⟩, ⟨188,2816569⟩, ⟨226,2818495⟩, ⟨452,2840844⟩, ⟨679,2881646⟩, ⟨905,2939737⟩, ⟨1132,3014592⟩, ⟨1358,3104357⟩, ⟨1585,3208533⟩, ⟨1811,3324891⟩, ⟨2038,3453165⟩, ⟨2264,3591005⟩, ⟨2491,3738490⟩, ⟨2717,3893287⟩, ⟨2944,4055835⟩, ⟨3170,4223878⟩, ⟨3397,4398174⟩, ⟨3623,4576550⟩, ⟨3850,4760027⟩, ⟨4076,4946503⟩, ⟨4303,5137202⟩, ⟨4529,5330075⟩, ⟨4756,5526505⟩, ⟨4982,5724482⟩, ⟨5209,5925508⟩, ⟨5435,6127598⟩, ⟨5662,6332347⟩, ⟨5888,6537786⟩, ⟨6115,6745584⟩, ⟨6341,6953778⟩, ⟨6568,7164094⟩, ⟨6794,7374577⟩, ⟨7021,7586996⟩, ⟨7247,7799396⟩, ⟨7474,8013584⟩, ⟨7700,8227605⟩, ⟨7927,8443294⟩, ⟨8153,8658696⟩, ⟨8380,8875668⟩, ⟨8606,9092255⟩, ⟨8833,9310331⟩, ⟨9059,9527940⟩, ⟨9286,9746974⟩, ⟨9512,9965473⟩, ⟨9739,10185341⟩, ⟨9965,10404616⟩, ⟨10192,10625216⟩, ⟨10418,10845174⟩, ⟨10644,11065442⟩, ⟨10871,11286979⟩, ⟨11097,11507815⟩, ⟨11324,11729890⟩, ⟨11550,11951231⟩, ⟨11777,12173784⟩, ⟨12003,12395577⟩, ⟨12230,12618559⟩, ⟨12456,12840756⟩, ⟨12683,13064123⟩, ⟨12909,13286683⟩, ⟨13136,13510398⟩, ⟨13362,13733286⟩, ⟨13589,13957315⟩, ⟨13815,14180501⟩, ⟨14042,14404814⟩, ⟨14268,14628271⟩, ⟨14495,14852843⟩, ⟨14721,15076546⟩, ⟨14948,15301354⟩, ⟨15174,15525282⟩, ⟨15401,15750307⟩, ⟨15627,15974441⟩, ⟨15854,16202233⟩, ⟨16080,16429784⟩, ⟨16307,16658343⟩, ⟨16533,16885896⟩, ⟨16760,17114456⟩, ⟨16986,17342011⟩, ⟨17213,17570573⟩, ⟨17439,17798129⟩, ⟨17666,18026692⟩, ⟨17892,18254250⟩, ⟨18119,18482814⟩, ⟨18345,18710373⟩, ⟨18572,18938939⟩, ⟨18798,19166499⟩, ⟨19025,19395066⟩, ⟨19251,19622627⟩, ⟨19478,19851195⟩, ⟨19704,20078757⟩, ⟨19931,20307327⟩, ⟨20157,20534889⟩, ⟨20384,20763460⟩]

theorem card_small6_4_3 : Swell.CardD 4 6 56000 20384 3261 8684 3 297360 678 77255629749923434913 := by
  have hp : Swell.pageMix 4 6 56000 20384 297360 678 0 2779371 ns_small6_4_3=true := by decide +kernel
  exact Swell.cardD (cuts:=[6, 9783, 17369]) hp (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private theorem pass_small6_4_3_0_p0_0 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 524284 1104479 0 6 :=
  agree (xs:=[⟨44910, 936, 604689, 123563701170773500, 0, 7, 224402250943485, 909714076675062⟩, ⟨44796, 907, 668248, 123435305603884180, 0, 7, 228759323744744, 871912797524074⟩, ⟨45166, 913, 735747, 125883694102143205, 0, 7, 193892340772868, 689092805145681⟩, ⟨45263, 885, 780018, 127283574333988669, 0, 7, 390874129664792, 1323154495906755⟩, ⟨45496, 885, 826919, 128971067140270885, 0, 7, 396283271877793, 1270564797709467⟩, ⟨45726, 887, 871142, 130590237807130154, 0, 7, 387520543969792, 1177096017545938⟩, ⟨45890, 887, 904080, 131774827125748931, 0, 7, 198221866524482, 577193849512736⟩, ⟨45749, 835, 933175, 132342880451635454, 0, 7, 568343894271906, 1591856788006423⟩, ⟨46040, 861, 963809, 133675691348868113, 0, 7, 389621414971474, 1045747599447953⟩, ⟨46198, 861, 996499, 134849263155590908, 0, 7, 394386778818430, 1009356882540651⟩, ⟨46352, 862, 1027114, 135964254402079704, 0, 7, 391772472532432, 956912155085510⟩, ⟨46491, 862, 1055839, 137005681569633782, 0, 7, 396013206698743, 923876223682900⟩, ⟨46619, 863, 1080984, 137932334331530343, 0, 7, 392594518029521, 878242730910903⟩, ⟨46397, 811, 1104478, 138187022976459423, 0, 7, 768239573922823, 1649717586018474⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p0_1 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1104479 1226544 0 6 :=
  agree (xs:=[⟨46511, 812, 1128069, 139046277288449835, 0, 7, 765435701107558, 1574813059723842⟩, ⟨46800, 838, 1153078, 140261399297504433, 0, 7, 391307206922723, 767746937264062⟩, ⟨46918, 838, 1178161, 141160614290313270, 0, 7, 395655028831505, 738419512102774⟩, ⟨47043, 839, 1203241, 142076239698763289, 0, 7, 392741970069284, 695408159397923⟩, ⟨47153, 839, 1226543, 142920030322910565, 0, 7, 396835397546874, 667381453966932⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p0 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 524284 1226544 0 6 :=
  (Coverage.join pass_small6_4_3_0_p0_0 pass_small6_4_3_0_p0_1)

private theorem pass_small6_4_3_0_p1_0 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1226544 1393181 0 6 :=
  agree (xs:=[⟨47257, 840, 1247135, 143678461100240890, 0, 7, 393136004978752, 630278251451206⟩, ⟨47342, 840, 1265161, 144334088652568514, 0, 7, 396321729264716, 608133064224570⟩, ⟨47424, 841, 1280970, 144924834688344028, 0, 7, 391784352988094, 577543557095745⟩, ⟨47489, 841, 1294738, 145428189534778464, 0, 7, 394230594008255, 560444362670396⟩, ⟨47513, 838, 1304638, 145746955964767709, 0, 7, 418072874824104, 578550188652765⟩, ⟨47396, 817, 1313836, 145774292818000216, 0, 7, 574203356984131, 774463962283627⟩, ⟨47441, 817, 1323647, 146131015631923337, 0, 7, 576103823381137, 755465981375413⟩, ⟨47486, 817, 1333458, 146488251873735701, 0, 7, 578008362485580, 736330935040796⟩, ⟨47534, 817, 1343924, 146870181244285901, 0, 7, 580448447589907, 716265200512993⟩, ⟨47582, 817, 1354389, 147253459886163889, 0, 7, 583805560838874, 697101841877372⟩, ⟨47635, 818, 1364219, 147627116178708958, 0, 7, 576628387070155, 666909144556576⟩, ⟨47681, 818, 1374235, 147994171527007038, 0, 7, 578583974433068, 647064370607440⟩, ⟨47726, 818, 1384035, 148354274551412768, 0, 7, 581051378447818, 628101769112154⟩, ⟨47768, 818, 1393180, 148691373766720149, 0, 7, 583890360494216, 610801383960292⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p1_1 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1393181 1422985 0 6 :=
  agree (xs:=[⟨47808, 818, 1401891, 149013603216284252, 0, 7, 587303555895483, 594855894636494⟩, ⟨47850, 819, 1409258, 149297944012968663, 0, 7, 576544751517860, 567756174144106⟩, ⟨47883, 819, 1416435, 149562747676033147, 0, 7, 579399559521766, 554704615984867⟩, ⟨47914, 819, 1422984, 149812003583359796, 0, 7, 581436448278116, 542128980869421⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p1 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1226544 1422985 0 6 :=
  (Coverage.join pass_small6_4_3_0_p1_0 pass_small6_4_3_0_p1_1)

private theorem pass_small6_4_3_0_p2_0 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1422985 1494811 0 6 :=
  agree (xs:=[⟨47942, 819, 1429267, 150038219636649863, 0, 7, 583252752216834, 529843243256243⟩, ⟨47967, 819, 1434705, 150240319588810963, 0, 7, 585155611921404, 519433197211161⟩, ⟨47989, 819, 1439490, 150418571984129883, 0, 7, 587049331409991, 510398618383939⟩, ⟨48010, 819, 1444057, 150588869064322096, 0, 7, 588859730129992, 501713683566297⟩, ⟨48040, 820, 1448757, 150775230321679855, 0, 7, 577232073804948, 481457579442512⟩, ⟨48063, 820, 1453754, 150960821515042250, 0, 7, 579239723972657, 472090627693962⟩, ⟨48087, 820, 1458967, 151155027566820564, 0, 7, 580879519671681, 461875710299856⟩, ⟨48111, 820, 1464181, 151349464971687657, 0, 7, 582446033950821, 451536541937467⟩, ⟨48136, 820, 1469611, 151552179304629706, 0, 7, 584080322199050, 440704984013981⟩, ⟨48161, 820, 1475042, 151755524844475134, 0, 7, 586070305196369, 430064499621560⟩, ⟨48186, 820, 1480473, 151959297226736930, 0, 7, 588241808776528, 419471000824061⟩, ⟨48209, 820, 1485469, 152146948259488045, 0, 7, 590242951354258, 409649016725691⟩, ⟨48231, 820, 1490248, 152326603987804627, 0, 7, 592160097467985, 400184244336064⟩, ⟨48252, 820, 1494810, 152498242770640548, 0, 7, 593992843427715, 391085772721290⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p2_1 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1494811 1513116 0 6 :=
  agree (xs:=[⟨48283, 821, 1499659, 152689532638195190, 0, 7, 581855774159894, 372331850234984⟩, ⟨48305, 821, 1504433, 152868747984735849, 0, 7, 583302596511083, 362634941334536⟩, ⟨48325, 821, 1508772, 153031790939105198, 0, 7, 584619577085855, 353777091947317⟩, ⟨48346, 821, 1513115, 153203014825174851, 0, 7, 586273087185020, 345064776973205⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p2 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1422985 1513116 0 6 :=
  (Coverage.join pass_small6_4_3_0_p2_0 pass_small6_4_3_0_p2_1)

private theorem pass_small6_4_3_0_p3_0 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1513116 1548489 0 6 :=
  agree (xs:=[⟨48365, 821, 1517450, 153359194524010518, 0, 7, 587936684328917, 336321386090191⟩, ⟨48383, 821, 1521356, 153506814827547093, 0, 7, 589514739837490, 328440199864446⟩, ⟨48398, 821, 1524610, 153629911107522391, 0, 7, 590831283254082, 321839690870475⟩, ⟨48413, 821, 1527865, 153753100904923405, 0, 7, 592117163999771, 315187916495102⟩, ⟨48426, 821, 1530685, 153859939090238011, 0, 7, 593200975559555, 309383508985435⟩, ⟨48438, 821, 1533289, 153958609416499588, 0, 7, 594202322296172, 304003268659193⟩, ⟨48450, 821, 1535892, 154057323928682083, 0, 7, 595204537533886, 298605840870786⟩, ⟨48460, 821, 1538062, 154139623408205749, 0, 7, 596040379920755, 294091212846642⟩, ⟨48470, 821, 1540232, 154221955165991113, 0, 7, 596876824693726, 289563039030456⟩, ⟨48480, 821, 1542401, 154304316929559798, 0, 7, 597713871509519, 285023584396543⟩, ⟨48487, 821, 1543920, 154361990972057083, 0, 7, 598300162310076, 281836295482719⟩, ⟨48495, 821, 1545656, 154427923542901376, 0, 7, 598970569801822, 278185527318465⟩, ⟨48502, 821, 1547174, 154485629215161400, 0, 7, 599557491975280, 274986253262221⟩, ⟨48517, 822, 1548488, 154542184974614451, 0, 7, 584907792083386, 265335330272568⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p3_1 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1548489 1552890 0 6 :=
  agree (xs:=[⟨48523, 822, 1549788, 154591456517696676, 0, 7, 585320333293892, 262619808049625⟩, ⟨48529, 822, 1551088, 154640877117927914, 0, 7, 585821977740448, 259939730860952⟩, ⟨48534, 822, 1552172, 154682071309335256, 0, 7, 586240180230935, 257701114382673⟩, ⟨48538, 822, 1552889, 154714696380176739, 0, 7, 586574850485904, 256243866550805⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p3 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1513116 1552890 0 6 :=
  (Coverage.join pass_small6_4_3_0_p3_0 pass_small6_4_3_0_p3_1)

private theorem pass_small6_4_3_0_p4_0 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1552890 1559369 0 6 :=
  agree (xs:=[⟨48542, 822, 1553905, 154747995654728633, 0, 7, 586909616948683, 254115403874559⟩, ⟨48546, 822, 1554772, 154780966687492069, 0, 7, 587244479595519, 252318171366736⟩, ⟨48549, 822, 1555422, 154805697789259897, 0, 7, 587495689687065, 250969380622544⟩, ⟨48552, 822, 1556072, 154830431794321664, 0, 7, 587746953858642, 249619367068855⟩, ⟨48554, 822, 1556506, 154846924239214104, 0, 7, 587914493345785, 248717183349790⟩, ⟨48556, 822, 1556939, 154863415732105753, 0, 7, 588082056860961, 247816698361434⟩, ⟨48558, 822, 1557372, 154879908515132722, 0, 7, 588249644401146, 246915669906752⟩, ⟨48551, 821, 1557806, 154890026051121525, 0, 7, 603674184737272, 252390635098285⟩, ⟨48553, 821, 1558240, 154906548628659571, 0, 7, 603842518855023, 251461305287656⟩, ⟨48464, 811, 1558464, 154851449263757091, 0, 7, 756429585247790, 314357573990115⟩, ⟨48465, 811, 1558684, 154859844811688000, 0, 7, 756517262638923, 313759116472736⟩, ⟨48466, 811, 1558904, 154868240690966792, 0, 7, 756604945882460, 313160514214091⟩, ⟨48467, 811, 1559123, 154876634015046691, 0, 7, 756692634978072, 312564653752634⟩, ⟨48351, 798, 1559368, 154804818922988743, 0, 7, 951581400084854, 392177396020383⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p4_1 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1559369 1560557 0 6 :=
  agree (xs:=[⟨48397, 803, 1559580, 154843329765435888, 0, 7, 878783606441155, 361464390366073⟩, ⟨48353, 798, 1559814, 154821970429104437, 0, 7, 951735705716230, 390621750066454⟩, ⟨48355, 798, 1560261, 154839126831276780, 0, 7, 951890027116955, 389061954328331⟩, ⟨48357, 798, 1560556, 154855732471854680, 0, 7, 952044364283742, 388053666396018⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p4 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1552890 1560557 0 6 :=
  (Coverage.join pass_small6_4_3_0_p4_0 pass_small6_4_3_0_p4_1)

private theorem pass_small6_4_3_0_p5_0 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1560557 1572984 0 6 :=
  agree (xs:=[⟨48359, 798, 1561153, 154873436169190459, 0, 7, 952198717213300, 385948067856082⟩, ⟨48361, 798, 1561600, 154890596368495450, 0, 7, 952353085902333, 384386713436058⟩, ⟨48363, 798, 1562046, 154907754200417775, 0, 7, 952507470347540, 382828472426669⟩, ⟨48366, 798, 1562716, 154933496954570702, 0, 7, 952739076550885, 380486503311585⟩, ⟨48369, 798, 1563385, 154959238921488075, 0, 7, 952970718187123, 378146999651118⟩, ⟨48372, 798, 1564055, 154984987370944521, 0, 7, 953202395244822, 375802691463270⟩, ⟨48376, 798, 1564948, 155019321854975533, 0, 7, 953511353069329, 372676339007481⟩, ⟨48380, 798, 1565841, 155053661401846183, 0, 7, 953820373818906, 369547905986469⟩, ⟨48384, 798, 1566734, 155088006011718988, 0, 7, 954129457466810, 366417391746897⟩, ⟨48389, 798, 1567850, 155130942983856101, 0, 7, 954515900436661, 362502231536377⟩, ⟨48394, 798, 1568966, 155173887866763874, 0, 7, 954902441590583, 358583817864139⟩, ⟨48400, 798, 1570305, 155225431440024335, 0, 7, 955366420504239, 353878153981712⟩, ⟨48406, 798, 1571644, 155276986405073780, 0, 7, 955830540635740, 349167801789702⟩, ⟨48412, 798, 1572983, 155328552762445317, 0, 7, 956294801893254, 344452759091059⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p5_1 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1572984 1580603 0 6 :=
  agree (xs:=[⟨48420, 798, 1574769, 155397328061470342, 0, 7, 956914036273197, 338156301796875⟩, ⟨48428, 798, 1576555, 155466123618849881, 0, 7, 957533521160244, 331851493571965⟩, ⟨48437, 798, 1578564, 155543541923665166, 0, 7, 958230740817519, 324749509718742⟩, ⟨48447, 798, 1580602, 155625602195221404, 0, 9, 387003926039981, 515152915892789⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p5 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1560557 1580603 0 6 :=
  (Coverage.join pass_small6_4_3_0_p5_0 pass_small6_4_3_0_p5_1)

private theorem pass_small6_4_3_0_p6_0 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1580603 1630927 0 6 :=
  agree (xs:=[⟨48457, 798, 1583028, 155706704579568787, 0, 9, 387498593401850, 512225294429000⟩, ⟨48469, 798, 1585706, 155803718131769082, 0, 9, 388092641135316, 509045891183973⟩, ⟨48482, 798, 1588608, 155908860427493099, 0, 9, 388736742303803, 505587319925473⟩, ⟨48494, 798, 1591287, 156005954935817050, 0, 9, 389331803717170, 502382445986866⟩, ⟨48509, 798, 1594635, 156127375605705474, 0, 9, 390076313192236, 498361238223181⟩, ⟨48523, 798, 1597760, 156240755643176868, 0, 9, 390771871988406, 494591519954808⟩, ⟨48539, 798, 1601331, 156370395775188804, 0, 9, 391567602677550, 490264614041224⟩, ⟨48564, 799, 1604843, 156509636851248625, 0, 9, 384676866269786, 476483425963834⟩, ⟨48582, 799, 1608856, 156655518887328827, 0, 9, 385570918323624, 471688385318284⟩, ⟨48599, 799, 1612646, 156793374990099088, 0, 9, 386416296481333, 467135887222749⟩, ⟨48618, 799, 1616882, 156947540113005109, 0, 9, 387362272927845, 462020062072004⟩, ⟨48638, 799, 1621340, 157109920970474023, 0, 9, 388359336904809, 456604885968899⟩, ⟨48659, 799, 1626022, 157280536399723880, 0, 9, 389407684726498, 450882475775392⟩, ⟨48681, 799, 1630926, 157459400106026776, 0, 9, 390507521628123, 444850609354692⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p6_1 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1630927 1649826 0 6 :=
  agree (xs:=[⟨48703, 799, 1635831, 157638393363223301, 0, 9, 391608958387271, 438777891725734⟩, ⟨48725, 799, 1640735, 157817513190359359, 0, 9, 392711990579698, 432667211758710⟩, ⟨48746, 799, 1645417, 157988612035240491, 0, 9, 393766369182276, 426796034907789⟩, ⟨48776, 800, 1649825, 158167756366913945, 0, 9, 387099128421963, 413060393134436⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p6 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1580603 1649826 0 6 :=
  (Coverage.join pass_small6_4_3_0_p6_0 pass_small6_4_3_0_p6_1)

private theorem pass_small6_4_3_0_p7_0 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1649826 1707464 0 6 :=
  agree (xs:=[⟨48798, 800, 1654881, 158347332332316052, 0, 9, 388202979166728, 406750961626991⟩, ⟨48820, 800, 1659780, 158526804337481713, 0, 9, 389308411656165, 400633736467299⟩, ⟨48842, 800, 1664678, 158706402730140087, 0, 9, 390415421471350, 394478277267301⟩, ⟨48864, 800, 1669576, 158884516196300818, 0, 10, 196692435982443, 391756673012852⟩, ⟨48885, 800, 1674252, 159052717661786989, 0, 10, 197738995548808, 390313954676690⟩, ⟨48904, 800, 1678482, 159204999442585812, 0, 10, 198687450649668, 388980041209478⟩, ⟨48922, 800, 1682490, 159349354521682562, 0, 10, 199587360859262, 387690286632460⟩, ⟨48940, 800, 1686498, 159493794897146206, 0, 10, 200488607495382, 386375589569995⟩, ⟨48967, 801, 1690340, 159645361923623244, 0, 9, 193535011509582, 176603355801418⟩, ⟨48983, 801, 1693898, 159773792643687752, 0, 9, 194335586095236, 174696233881052⟩, ⟨48999, 801, 1697456, 159902290678589021, 0, 9, 195137217814122, 172768316007045⟩, ⟨49015, 801, 1701014, 160030856037018642, 0, 10, 195939906253312, 366759465028286⟩, ⟨49030, 801, 1704350, 160151447493031313, 0, 10, 196693385964521, 365666738470052⟩, ⟨49044, 801, 1707463, 160264052467305374, 0, 10, 197397470886965, 364631556415809⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p7_1 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1707464 1717788 0 6 :=
  agree (xs:=[⟨49057, 801, 1710354, 160368660667584565, 0, 10, 198051987462955, 363656401235270⟩, ⟨49070, 801, 1713245, 160473313332968792, 0, 10, 198707200335416, 362668080494993⟩, ⟨49081, 801, 1715691, 160561900146351549, 0, 10, 199262154813012, 361821683797676⟩, ⟨49091, 801, 1717787, 160642363978113506, 0, 10, 199767091074413, 361141291922767⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p7 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1649826 1717788 0 6 :=
  (Coverage.join pass_small6_4_3_0_p7_0 pass_small6_4_3_0_p7_1)

private theorem pass_small6_4_3_0_p8_0 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1717788 1736150 0 6 :=
  agree (xs:=[⟨49100, 801, 1719916, 160714988801241479, 0, 10, 200221885479677, 360337374450039⟩, ⟨49109, 801, 1721917, 160787537398976803, 0, 10, 200677012994979, 359624653372735⟩, ⟨49118, 801, 1723919, 160860108082554711, 0, 10, 201132473475213, 358904811019393⟩, ⟨49126, 801, 1725698, 160924632830899148, 0, 10, 201537606638581, 358260034725769⟩, ⟨49133, 801, 1727254, 160981105324524086, 0, 10, 201892313781839, 357692208148335⟩, ⟨49139, 801, 1728589, 161029521576356222, 0, 10, 202196508594692, 357201439333896⟩, ⟨49145, 801, 1729923, 161077946535077014, 0, 10, 202500851157340, 356708604964355⟩, ⟨49150, 801, 1731035, 161118308164872670, 0, 10, 202754582787905, 356295483980154⟩, ⟨49155, 801, 1732147, 161158676377127712, 0, 10, 203008416957462, 355880390119746⟩, ⟨49169, 802, 1733040, 161204796287390705, 0, 9, 195371854614980, 146455853082236⟩, ⟨49173, 802, 1733928, 161237073248322192, 0, 9, 195574373445954, 145945167855241⟩, ⟨49167, 801, 1734815, 161255586323018523, 0, 10, 203618037143307, 354876728790271⟩, ⟨49170, 801, 1735482, 161279819733726710, 0, 10, 203770534397841, 354624035029250⟩, ⟨49173, 801, 1736149, 161304055514231514, 0, 10, 203923068521404, 354370629309017⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p8_1 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1736150 1740172 0 6 :=
  agree (xs:=[⟨49176, 801, 1736816, 161328293664584190, 0, 10, 204075639507803, 354116511337396⟩, ⟨49179, 801, 1737484, 161352534963904382, 0, 10, 204228247349187, 353860901750466⟩, ⟨47952, 678, 1738510, 159701004048980936, 0, 10, 1165139240261855, 2014245839915575⟩, ⟨47958, 678, 1740086, 159755236690254681, 0, 10, 1165572558456250, 2007987564007988⟩, ⟨47959, 678, 1740171, 159763486586749630, 0, 10, 1165644788964968, 2007734039489094⟩]) (by decide +kernel)

private theorem pass_small6_4_3_0_p8 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1717788 1740172 0 6 :=
  (Coverage.join pass_small6_4_3_0_p8_0 pass_small6_4_3_0_p8_1)

private theorem pass_small6_4_3_0_p9 : Coverage 4 6 56000 20384 3261 8684 2 3 297360 678 77255629749923434913 1740172 1783441 0 6 :=
  agree (xs:=[⟨47973, 678, 1744026, 159890869249796043, 0, 10, 1166656340199516, 1992319910066364⟩, ⟨47999, 678, 1750855, 160126136650335181, 0, 10, 1168536538789183, 1965089718716753⟩, ⟨48002, 678, 1751643, 160153297134796390, 0, 10, 1168753618758659, 1961941523316828⟩, ⟨48056, 678, 1765826, 160642679370595096, 0, 10, 1172665786769401, 1905062993163724⟩, ⟨48059, 678, 1766614, 160669895187589772, 0, 10, 1172883391639943, 1901890839074352⟩, ⟨48122, 678, 1783162, 161242100153497395, 0, 10, 1177459443305524, 1834983296556443⟩, ⟨48124, 678, 1783530, 161259579653026340, 0, 10, 1177604912795778, 1833556868081573⟩]) (by decide +kernel)

theorem plan_small6_4_3 : PlanD 4 6 3 :=
  ⟨56000,20384,3261,8684,297360,678,77255629749923434913,card_small6_4_3,(Coverage.join (Coverage.join (Coverage.join pass_small6_4_3_0_p0 pass_small6_4_3_0_p1) (Coverage.join pass_small6_4_3_0_p2 (Coverage.join pass_small6_4_3_0_p3 pass_small6_4_3_0_p4))) (Coverage.join (Coverage.join pass_small6_4_3_0_p5 pass_small6_4_3_0_p6) (Coverage.join pass_small6_4_3_0_p7 (Coverage.join pass_small6_4_3_0_p8 pass_small6_4_3_0_p9))))⟩

end Aster71.Bevel.Spot
end

section
set_option linter.all false

set_option Elab.async false

set_option maxRecDepth 38000

set_option maxHeartbeats 7000000

namespace Aster71.Bevel.Spot

open Swell

private def ns_small6_5_2 : List Node := [⟨1,13009368⟩, ⟨172,13093807⟩, ⟨344,13179340⟩, ⟨516,13179340⟩, ⟨688,13179340⟩, ⟨861,13182126⟩, ⟨1033,13190547⟩, ⟨2066,13289700⟩, ⟨3100,13470580⟩, ⟨4133,13729417⟩, ⟨5166,14061934⟩, ⟨6200,14463425⟩, ⟨7233,14927567⟩, ⟨8267,15449551⟩, ⟨9300,16022745⟩, ⟨10333,16642249⟩, ⟨11367,17303699⟩, ⟨12400,18001212⟩, ⟨13433,18731250⟩, ⟨14467,19490849⟩, ⟨15500,20275247⟩, ⟨16534,21083055⟩, ⟨17567,21910164⟩, ⟨18600,22755116⟩, ⟨19634,23616798⟩, ⟨20667,24491837⟩, ⟨21700,25379564⟩, ⟨22734,26279547⟩, ⟨23767,27188893⟩, ⟨24801,28108353⟩, ⟨25834,29035257⟩, ⟨26867,29969706⟩, ⟨27901,30911918⟩, ⟨28934,31859454⟩, ⟨29967,32812676⟩, ⟨31001,33772025⟩, ⟨32034,34735209⟩, ⟨33068,35703701⟩, ⟨34101,36675279⟩, ⟨35134,37650562⟩, ⟨36168,38630215⟩, ⟨37201,39612087⟩, ⟨38234,40596890⟩, ⟨39268,41585373⟩, ⟨40301,42575432⟩, ⟨41335,43568809⟩, ⟨42368,44563424⟩, ⟨43401,45560090⟩, ⟨44435,46559644⟩, ⟨45468,47560028⟩, ⟨46502,48563069⟩, ⟨47535,49566723⟩, ⟨48568,50571864⟩, ⟨49602,51579379⟩, ⟨50635,52587240⟩, ⟨51668,53596344⟩, ⟨52702,54607601⟩, ⟨53735,55618991⟩, ⟨54769,56632411⟩, ⟨55802,57645846⟩, ⟨56835,58660224⟩, ⟨57869,59676479⟩, ⟨58902,60692600⟩, ⟨59935,61709528⟩, ⟨60969,62728210⟩, ⟨62002,63746637⟩, ⟨63036,64766746⟩, ⟨64069,65786533⟩, ⟨65102,66806952⟩, ⟨66136,67828964⟩, ⟨67169,68850565⟩, ⟨68202,69872718⟩, ⟨69236,70896389⟩, ⟨70269,71925647⟩, ⟨71303,72966710⟩, ⟨72336,74006772⟩, ⟨73369,75046839⟩, ⟨74403,76087918⟩, ⟨75436,77127994⟩, ⟨76469,78168075⟩, ⟨77503,79209167⟩, ⟨78536,80249256⟩, ⟨79570,81290355⟩, ⟨80603,82330452⟩, ⟨81636,83370552⟩, ⟨82670,84411663⟩, ⟨83703,85451770⟩, ⟨84736,86491880⟩, ⟨85770,87533001⟩, ⟨86803,88573117⟩, ⟨87837,89614243⟩, ⟨88870,90654365⟩, ⟨89903,91694489⟩, ⟨90937,92735623⟩, ⟨91970,93775753⟩, ⟨93004,94816892⟩]

theorem card_small6_5_2 : Swell.CardD 5 6 250000 93004 13963 42276 2 1300728 3027 32619044000745392672939 := by
  have hp : Swell.pageMix 5 6 250000 93004 1300728 3027 0 13008876 ns_small6_5_2=true := by decide +kernel
  exact Swell.cardD (cuts:=[4, 27926, 79041, 84553]) hp (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private theorem pass_small6_5_2_0_p0_0 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 655355 885772 0 6 :=
  agree (xs:=[⟨201311, 3988, 719697, 51407595931702125689, 0, 7, 155811052581320541, 513483316896347226⟩, ⟨200886, 3855, 746234, 51474556160956777667, 0, 7, 239623433476009860, 765434088656132997⟩, ⟨200892, 3855, 746512, 51478592374411354748, 0, 7, 239638196079362928, 765227112231667445⟩, ⟨201319, 3856, 766050, 51763609018023990353, 0, 7, 240049580260417470, 748649500424903355⟩, ⟨201329, 3856, 766512, 51770354828777009562, 0, 7, 240074177218160690, 748303107299407161⟩, ⟨202396, 3982, 788545, 52149893125659015712, 0, 7, 161747870183647476, 490567868866275581⟩, ⟨202406, 3982, 788993, 52156517617703384659, 0, 7, 161767453324515416, 490350804857456849⟩, ⟨203002, 3984, 815246, 52541208207952405457, 0, 7, 81725606182985584, 239542719904933179⟩, ⟨203012, 3984, 815694, 52547722038402404493, 0, 7, 81746700604286975, 239464845102078321⟩, ⟨203614, 3987, 841966, 52932495394188293454, 0, 7, 81070728506160901, 229359798772083933⟩, ⟨203624, 3987, 842413, 52939033960573230523, 0, 7, 81091862909647471, 229281315405236579⟩, ⟨204184, 3989, 866998, 53300323803019869369, 0, 7, 80974526844034399, 221355414324378214⟩, ⟨204194, 3989, 867445, 53306886666859584375, 0, 7, 80995727969283380, 221275259163703745⟩, ⟨204604, 3989, 885771, 53576369647674924125, 0, 7, 81867181636210609, 217932833469791528⟩]) (by decide +kernel)

private theorem pass_small6_5_2_0_p0_1 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 885772 1038448 0 6 :=
  agree (xs:=[⟨204614, 3989, 886218, 53582952308270560792, 0, 7, 81888490030854690, 217849923269797098⟩, ⟨203711, 3743, 904539, 53706032756386465279, 0, 7, 241112308703619770, 624585770166171899⟩, ⟨203721, 3743, 905016, 53712923751321489887, 0, 7, 241143474295369251, 624227715385797958⟩, ⟨204146, 3746, 924482, 53996807103431375240, 0, 7, 240486169011010259, 604668448117115501⟩, ⟨204156, 3746, 924958, 54003715192090784976, 0, 7, 240517298050897068, 604309987360486038⟩, ⟨204619, 3751, 945670, 54308067463235595710, 0, 7, 238645678242098330, 580752065258221589⟩, ⟨204629, 3751, 946145, 54314991701226074660, 0, 7, 238676694450463771, 580395066532467216⟩, ⟨205759, 3873, 966881, 54700071312594441602, 0, 7, 161024407907128407, 378829109064192836⟩, ⟨205770, 3873, 967388, 54707551497444644334, 0, 7, 161053336747030325, 378585682157827502⟩, ⟨206278, 3873, 990774, 55053626031081728453, 0, 7, 162391966906454263, 367245309925411581⟩, ⟨206288, 3873, 991234, 55060450936554601069, 0, 7, 162418369125879513, 367020012496320720⟩, ⟨206814, 3876, 1014627, 55410116272729873012, 0, 7, 161807864294324703, 351201159737856198⟩, ⟨206824, 3876, 1015087, 55416963128903293857, 0, 7, 161834248366097968, 350974445521719553⟩, ⟨207344, 3878, 1038447, 55766839870717979015, 0, 7, 161870047556125364, 336627629301642407⟩]) (by decide +kernel)

private theorem pass_small6_5_2_0_p0_2 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 1038448 1079367 0 6 :=
  agree (xs:=[⟨207355, 3878, 1038953, 55774396712623751681, 0, 7, 161899089091137882, 336375520976087649⟩, ⟨207811, 3880, 1059348, 56081202384081002016, 0, 7, 81616565768437227, 163223791262166457⟩, ⟨207821, 3880, 1059807, 56087951126844614208, 0, 7, 81644282144188635, 163136266108870936⟩, ⟨206740, 3643, 1078904, 56174405923947541238, 0, 7, 239359941113929034, 460836185455635876⟩, ⟨206750, 3643, 1079366, 56181440861461845714, 0, 7, 239397065113706077, 460485748721829041⟩]) (by decide +kernel)

private theorem pass_small6_5_2_0_p0 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 655355 1079367 0 6 :=
  (Coverage.join pass_small6_5_2_0_p0_0 (Coverage.join pass_small6_5_2_0_p0_1 pass_small6_5_2_0_p0_2))

private theorem pass_small6_5_2_0_p1_0 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 1079367 1323816 0 6 :=
  agree (xs:=[⟨207188, 3645, 1100200, 56483798038971754694, 0, 7, 239687236658330871, 441994660660007831⟩, ⟨207613, 3645, 1120989, 56785480681988823910, 0, 7, 242518474965734807, 427982976277249676⟩, ⟨208065, 3649, 1141794, 57091449414434079961, 0, 7, 240440997864808891, 405234215349757941⟩, ⟨209353, 3768, 1165198, 57544054329594268711, 0, 7, 162764387233750598, 259788214621349793⟩, ⟨209861, 3770, 1188580, 57892232199380106457, 0, 7, 163055099549698654, 245708479899289171⟩, ⟨210377, 3773, 1211981, 58243060828278127318, 0, 7, 162679525225505204, 230620493171418653⟩, ⟨210863, 3776, 1233929, 58573585742066198002, 0, 7, 162200816427284675, 216361598533033841⟩, ⟨211284, 3778, 1253120, 58862967078851295537, 0, 7, 162199079540517281, 204485034946546150⟩, ⟨211655, 3780, 1269931, 59117514749019251962, 0, 7, 162030637763359545, 193881837083518239⟩, ⟨211982, 3782, 1284651, 59341259462910743599, 0, 7, 161714900306398759, 184423362812421573⟩, ⟨212235, 3782, 1296578, 59521176309202793039, 0, 7, 162551353223915035, 177981528523078478⟩, ⟨212448, 3783, 1306262, 59668612981788942326, 0, 7, 162556664931397194, 171982252802785581⟩, ⟨211758, 3669, 1314776, 59668068956956241617, 0, 7, 240329098311551471, 246458707805993583⟩, ⟨211944, 3669, 1323815, 59803956396090742041, 0, 7, 241397556862263595, 239230776576249395⟩]) (by decide +kernel)

private theorem pass_small6_5_2_0_p1_1 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 1323816 1364599 0 6 :=
  agree (xs:=[⟨212149, 3670, 1333400, 59949092243838034546, 0, 7, 241509549584043559, 230511239483738718⟩, ⟨212367, 3671, 1343612, 60103914859855097041, 0, 7, 241696616063735722, 221274328901673091⟩, ⟨212577, 3671, 1353812, 60258406214198867254, 0, 7, 243256585038655025, 213237395104876300⟩, ⟨212815, 3673, 1364598, 60423012203751382764, 0, 7, 242215900756141159, 202359085055545665⟩]) (by decide +kernel)

private theorem pass_small6_5_2_0_p1 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 1079367 1364599 0 6 :=
  (Coverage.join pass_small6_5_2_0_p1_0 pass_small6_5_2_0_p1_1)

private theorem pass_small6_5_2_0_p2_0 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 1364599 1481057 0 6 :=
  agree (xs:=[⟨213055, 3675, 1375478, 60589435298153004105, 0, 7, 241383096295906091, 191644977820870753⟩, ⟨213264, 3675, 1385618, 60743715186759374100, 0, 7, 242800615706008215, 183378632745365732⟩, ⟨213489, 3677, 1395748, 60899204924152740686, 0, 7, 241746216332654291, 173240511733321265⟩, ⟨213694, 3678, 1405294, 61045484767567176846, 0, 7, 241858511614689768, 164513683025507209⟩, ⟨213878, 3678, 1414213, 61182037611560986914, 0, 7, 243224504476746133, 157167543361013251⟩, ⟨214067, 3680, 1422576, 61311077281979045024, 0, 7, 241868231917329084, 148574986975278863⟩, ⟨214219, 3680, 1429941, 61424119741919043827, 0, 7, 242979019643451311, 142430767263454230⟩, ⟨214369, 3681, 1436805, 61530012088739919484, 0, 7, 242696816250438400, 135910550393602781⟩, ⟨214510, 3682, 1443230, 61629249119487956327, 0, 7, 242344288901045967, 129773414225666918⟩, ⟨214652, 3682, 1450106, 61735271644935461796, 0, 7, 243450329591817928, 123980022432356618⟩, ⟨214810, 3683, 1457348, 61847357827730111755, 0, 7, 243230732220497457, 117148688463957092⟩, ⟨214979, 3684, 1465119, 61967750648150633614, 0, 7, 243096841675321041, 109877836149535233⟩, ⟨215147, 3685, 1472838, 62087482652757267077, 0, 7, 242955090618413055, 102659795675736912⟩, ⟨215334, 3687, 1481056, 62215631939347483386, 0, 7, 241671823612851245, 94541341825477200⟩]) (by decide +kernel)

private theorem pass_small6_5_2_0_p2_1 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 1481057 1512872 0 6 :=
  agree (xs:=[⟨215504, 3687, 1489277, 62342978450889108591, 0, 7, 242835865536279995, 87381226959883711⟩, ⟨215682, 3688, 1497466, 62470506428836103593, 0, 7, 242772465215862462, 79774551977899141⟩, ⟨215850, 3689, 1505167, 62590607410118463060, 0, 7, 242630652091271247, 72600195767926122⟩, ⟨216019, 3690, 1512871, 62711509933505973448, 0, 7, 242496609341260860, 65433493277565334⟩]) (by decide +kernel)

private theorem pass_small6_5_2_0_p2 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 1364599 1512872 0 6 :=
  (Coverage.join pass_small6_5_2_0_p2_0 pass_small6_5_2_0_p2_1)

private theorem pass_small6_5_2_0_p3_0 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 1512872 1591122 0 6 :=
  agree (xs:=[⟨216177, 3691, 1520122, 62824276542258889848, 0, 7, 242276011775327650, 58672524763278581⟩, ⟨216317, 3691, 1526885, 62929969514546720329, 0, 7, 243377459938965920, 52660419102470725⟩, ⟨216458, 3692, 1533268, 63030017701485131008, 0, 7, 243023535043171290, 46666407421124101⟩, ⟨216590, 3693, 1539213, 63123303012502394099, 0, 7, 242598256381156188, 41083009321322123⟩, ⟨216715, 3694, 1544817, 63211350599464205761, 0, 7, 242131370782575773, 35827765431538893⟩, ⟨216823, 3694, 1550029, 63293132110040265943, 0, 7, 242969376944357576, 31120997503893639⟩, ⟨216918, 3694, 1554615, 63365158776594003092, 0, 7, 243719750305667433, 26953427433439653⟩, ⟨217010, 3695, 1558620, 63428268813914857743, 0, 7, 242978003009023587, 23159211666807034⟩, ⟨217088, 3695, 1562384, 63487474395912692923, 0, 7, 243594694719856681, 19720331616763299⟩, ⟨216167, 3583, 1566856, 63478385200479997519, 0, 9, 161274671802412032, 171579507132194142⟩, ⟨216278, 3584, 1571928, 63554766348017085723, 0, 9, 161029270382259815, 168202807901806438⟩, ⟨216391, 3584, 1577549, 63638614927644559577, 0, 9, 161535739224335708, 165268122847389454⟩, ⟨216519, 3584, 1583917, 63733583051781663591, 0, 10, 81559131817372836, 163021504258238092⟩, ⟨216673, 3585, 1591121, 63839853175376042965, 0, 10, 81498287605281231, 160660227129531851⟩]) (by decide +kernel)

private theorem pass_small6_5_2_0_p3_1 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 1591122 1626482 0 6 :=
  agree (xs:=[⟨216853, 3587, 1599155, 63959261093686415751, 0, 9, 80800924711160563, 76008239857286983⟩, ⟨217035, 3588, 1607740, 64086106234176471167, 0, 9, 80866529877388332, 73421641449421680⟩, ⟨217218, 3588, 1616833, 64219754878647859461, 0, 10, 81692793412883380, 153030947975631429⟩, ⟨217422, 3589, 1626481, 64362953958696120341, 0, 10, 81860223495642524, 150331786246138589⟩]) (by decide +kernel)

private theorem pass_small6_5_2_0_p3 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 1512872 1626482 0 6 :=
  (Coverage.join pass_small6_5_2_0_p3_0 pass_small6_5_2_0_p3_1)

private theorem pass_small6_5_2_0_p4_0 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 1626482 1760521 0 6 :=
  agree (xs:=[⟨217648, 3591, 1636793, 64516410712689009224, 0, 10, 81371491088961019, 146233332914354801⟩, ⟨217877, 3592, 1647691, 64678250340083402184, 0, 10, 81654155625745107, 143346738363017179⟩, ⟨218116, 3594, 1658605, 64841532044261525303, 0, 9, 81225027259318696, 57986670404225148⟩, ⟨218346, 3595, 1669537, 65004484699974157037, 0, 10, 81514578720435964, 136308617340675918⟩, ⟨218566, 3595, 1680448, 65166462819891282379, 0, 10, 82520682045410955, 134556333380061077⟩, ⟨218816, 3598, 1691397, 65332156061045657996, 0, 10, 81382567948728341, 129301435100332290⟩, ⟨219022, 3598, 1701605, 65484229762431506855, 0, 10, 82328218245061500, 127597997522612731⟩, ⟨219236, 3600, 1711232, 65629849419888888226, 0, 10, 81786761829091164, 123755266268352353⟩, ⟨219428, 3601, 1720250, 65765613534259142902, 0, 10, 81907545826154693, 121120333458839072⟩, ⟨219608, 3602, 1728669, 65892613881442806092, 0, 10, 81973713157318273, 118585515487991417⟩, ⟨219768, 3602, 1736589, 66011278101190652531, 0, 10, 82713389366877993, 117156582026934178⟩, ⟨219918, 3603, 1743517, 66116232403757966166, 0, 10, 82642295204623610, 114871794127560185⟩, ⟨218995, 3495, 1751753, 66126421223754074036, 0, 10, 161090230411871361, 218852370258767236⟩, ⟨219177, 3496, 1760520, 66257950841952477479, 0, 10, 161236674714161304, 213659014290455127⟩]) (by decide +kernel)

private theorem pass_small6_5_2_0_p4_1 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 1760521 1803674 0 6 :=
  agree (xs:=[⟨219380, 3497, 1770354, 66405566151711608496, 0, 10, 161489558758340665, 207936041501198990⟩, ⟨219605, 3499, 1780780, 66563373863072629454, 0, 10, 161082766538924466, 201005661367850257⟩, ⟨219823, 3499, 1791888, 66729467265853211471, 0, 10, 162185009768674945, 195508713519897059⟩, ⟨220076, 3501, 1803673, 66908928612717313336, 0, 10, 161920677141592779, 187910729677934634⟩]) (by decide +kernel)

private theorem pass_small6_5_2_0_p4 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 1626482 1803674 0 6 :=
  (Coverage.join pass_small6_5_2_0_p4_0 pass_small6_5_2_0_p4_1)

private theorem pass_small6_5_2_0_p5 : Coverage 5 6 250000 93004 13963 42276 2 2 1300728 3027 32619044000745392672939 1803674 1961785 0 6 :=
  agree (xs:=[⟨220332, 3502, 1816227, 67097759539046894449, 0, 10, 162445762123361238, 180740616230905159⟩, ⟨220600, 3504, 1828800, 67289126189088140017, 0, 10, 162258226077549708, 172749699969816811⟩, ⟨220867, 3506, 1841308, 67479927441743492228, 0, 10, 162065563037861553, 164811745407147827⟩, ⟨221151, 3508, 1854666, 67681244008306498694, 0, 11, 81355823987076664, 159944586638899515⟩, ⟨221418, 3510, 1867145, 67868622028736881486, 0, 10, 81142683746270640, 74520187260554925⟩, ⟨221664, 3510, 1879641, 68054184957632008755, 0, 11, 82402137773888673, 154151005393606886⟩, ⟨221916, 3512, 1891337, 68230691612519245180, 0, 11, 82115577153239420, 149951205821353392⟩, ⟨222155, 3514, 1902361, 68397525503692567014, 0, 11, 81762696527883030, 145868425842555053⟩, ⟨222369, 3515, 1912661, 68552597445618313338, 0, 11, 82073590687689125, 143198290588238483⟩, ⟨222548, 3514, 1922301, 68695443254231245226, 0, 11, 83791384579024241, 143114102009805971⟩, ⟨217446, 3027, 1938573, 68295618172064762230, 0, 11, 442838212871067834, 728871114793454296⟩, ⟨217457, 3027, 1939221, 68304867483599516331, 0, 11, 442914263000826999, 727901436016949788⟩, ⟨217831, 3027, 1961248, 68619820600284821757, 0, 11, 445503892606827074, 694723267588595732⟩, ⟨217842, 3027, 1961883, 68629076343770878962, 0, 11, 445580173077770761, 693762876672964191⟩]) (by decide +kernel)

theorem plan_small6_5_2 : PlanD 5 6 2 :=
  ⟨250000,93004,13963,42276,1300728,3027,32619044000745392672939,card_small6_5_2,(Coverage.join (Coverage.join pass_small6_5_2_0_p0 (Coverage.join pass_small6_5_2_0_p1 pass_small6_5_2_0_p2)) (Coverage.join pass_small6_5_2_0_p3 (Coverage.join pass_small6_5_2_0_p4 pass_small6_5_2_0_p5)))⟩

private def ns_small6_5_3 : List Node := [⟨1,4936531⟩, ⟨61,4966149⟩, ⟨123,4997490⟩, ⟨185,4997877⟩, ⟨247,4999065⟩, ⟨309,5001053⟩, ⟨371,5003840⟩, ⟨743,5037189⟩, ⟨1115,5098496⟩, ⟨1487,5186702⟩, ⟨1859,5300425⟩, ⟨2231,5438050⟩, ⟨2603,5597806⟩, ⟨2975,5777853⟩, ⟨3347,5976352⟩, ⟨3719,6191517⟩, ⟨4091,6421661⟩, ⟨4463,6665215⟩, ⟨4835,6920744⟩, ⟨5207,7186953⟩, ⟨5579,7462680⟩, ⟨5951,7746890⟩, ⟨6323,8038669⟩, ⟨6695,8337205⟩, ⟨7066,8640960⟩, ⟨7438,8950944⟩, ⟨7810,9265791⟩, ⟨8182,9585014⟩, ⟨8554,9908182⟩, ⟨8926,10234915⟩, ⟨9298,10564876⟩, ⟨9670,10897766⟩, ⟨10042,11233323⟩, ⟨10414,11571308⟩, ⟨10786,11911514⟩, ⟨11158,12253752⟩, ⟨11530,12597854⟩, ⟨11902,12943670⟩, ⟨12274,13291063⟩, ⟨12646,13639913⟩, ⟨13018,13990108⟩, ⟨13390,14341549⟩, ⟨13761,14693196⟩, ⟨14133,15046863⟩, ⟨14505,15401528⟩, ⟨14877,15757125⟩, ⟨15249,16113589⟩, ⟨15621,16470866⟩, ⟨15993,16828901⟩, ⟨16365,17187648⟩, ⟨16737,17547063⟩, ⟨17109,17907104⟩, ⟨17481,18267735⟩, ⟨17853,18628921⟩, ⟨18225,18990630⟩, ⟨18597,19352832⟩, ⟨18969,19715501⟩, ⟨19341,20078610⟩, ⟨19713,20442137⟩, ⟨20085,20806058⟩, ⟨20456,21169375⟩, ⟨20828,21534025⟩, ⟨21200,21899014⟩, ⟨21572,22264323⟩, ⟨21944,22629938⟩, ⟨22316,22995843⟩, ⟨22688,23362025⟩, ⟨23060,23728471⟩, ⟨23432,24095169⟩, ⟨23804,24462108⟩, ⟨24176,24829276⟩, ⟨24548,25196665⟩, ⟨24920,25564263⟩, ⟨25292,25932063⟩, ⟨25664,26300055⟩, ⟨26036,26668232⟩, ⟨26408,27036587⟩, ⟨26780,27405111⟩, ⟨27151,27772807⟩, ⟨27523,28141651⟩, ⟨27895,28510645⟩, ⟨28267,28879785⟩, ⟨28639,29249064⟩, ⟨29011,29618476⟩, ⟨29383,29988018⟩, ⟨29755,30357685⟩, ⟨30127,30727471⟩, ⟨30499,31101134⟩, ⟨30871,31475700⟩, ⟨31243,31850267⟩, ⟨31615,32224835⟩, ⟨31987,32599404⟩, ⟨32359,32973973⟩, ⟨32731,33348544⟩, ⟨33103,33723115⟩, ⟨33475,34097687⟩]

theorem card_small6_5_3 : Swell.CardD 5 6 87308 33475 6063 13714 3 528398 1303 553676901269500849611 := by
  have hp : Swell.pageMix 5 6 87308 33475 528398 1303 0 4936039 ns_small6_5_3=true := by decide +kernel
  exact Swell.cardD (cuts:=[6, 18189, 27429]) hp (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private theorem pass_small6_5_3_0_p0 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 655355 720681 6 6 :=
  agree (xs:=[⟨70859, 1555, 720357, 815210162227739179, 12122, 7, 1497746790750101, 4932130506012855⟩, ⟨70862, 1555, 720680, 815297634517790653, 12122, 7, 1497936612344632, 4930909916473785⟩]) (by decide +kernel)

private theorem pass_small6_5_3_1_p0 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 655355 720681 5 5 :=
  agree (xs:=[⟨70880, 1560, 720298, 815084165506431742, 12123, 4, 1409440538405324, 413330653497496⟩, ⟨70884, 1560, 720680, 815200232657842216, 12123, 4, 1409664524405990, 411342155952117⟩]) (by decide +kernel)

private theorem pass_small6_5_3_2_p0 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 655355 720681 4 4 :=
  agree (xs:=[⟨70906, 1566, 699118, 814890645356307238, 12124, 4, 1293099220099498, 483688877586656⟩, ⟨70871, 1557, 720680, 814950797604358990, 12124, 7, 1548976916905206, 5098924465169303⟩]) (by decide +kernel)

private theorem pass_small6_5_3_3_p0 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 655355 720681 3 3 :=
  agree (xs:=[⟨70608, 1534, 701696, 809566234218597531, 12050, 7, 2240810127516456, 7538577497703696⟩, ⟨70772, 1534, 720680, 814384319920052036, 12050, 7, 2254146297869319, 7420202057781906⟩]) (by decide +kernel)

private theorem pass_small6_5_3_4_p0 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 655355 720681 2 2 :=
  agree (xs:=[⟨70739, 1553, 698341, 811084202337440247, 12126, 7, 1761503340199979, 5948628442619836⟩, ⟨70742, 1553, 707918, 811233595611648691, 12126, 7, 1761765216162487, 5885149607127746⟩, ⟨70432, 1455, 720680, 812835871590219191, 12126, 7, 4542167008878212, 14951911957943878⟩]) (by decide +kernel)

private theorem pass_small6_5_3_5_p0 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 655355 720681 1 1 :=
  agree (xs:=[⟨70500, 1521, 695439, 807402939958779702, 12051, 7, 2705172323545004, 9165362499565107⟩, ⟨70585, 1521, 705399, 809908377858897876, 12051, 7, 2713696798051180, 9091138930992632⟩, ⟨70455, 1461, 720430, 812659103879426825, 12126, 7, 4422566287026879, 14562427815897801⟩, ⟨70458, 1461, 720680, 812748331995483383, 12126, 7, 4422996544419616, 14559626449927679⟩]) (by decide +kernel)

private theorem pass_small6_5_3_6_p0 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 655355 720681 0 0 :=
  agree (xs:=[⟨70521, 1526, 695459, 807295563899883491, 12051, 7, 2615349966805080, 8860836894867063⟩, ⟨70562, 1526, 700248, 808500434310202593, 12051, 7, 2619562363912955, 8827252848287277⟩, ⟨70461, 1465, 719065, 812192677429361533, 12126, 7, 4358627326731374, 14374588118284869⟩, ⟨70464, 1465, 719430, 812283674926835411, 12126, 7, 4359063087430827, 14369955835890283⟩, ⟨70484, 1468, 720292, 814229986550604777, 0, 7, 4066330472172028, 13391571141253365⟩, ⟨70488, 1468, 720680, 814350107786035902, 0, 7, 4066827292666454, 13387187989622087⟩]) (by decide +kernel)

private theorem pass_small6_5_3_7_p0_0 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 720681 960918 0 6 :=
  agree (xs:=[⟨70570, 1468, 730733, 816847407889953992, 0, 7, 4077016249304646, 13264377897618108⟩, ⟨70673, 1468, 743238, 819988439948963293, 0, 7, 4089825376718607, 13110955704430627⟩, ⟨70795, 1468, 758049, 823717626355764292, 0, 7, 4105012029387878, 12927709258824800⟩, ⟨70933, 1468, 774803, 827947323937589577, 0, 7, 4122208156650577, 12718407912153078⟩, ⟨71079, 1468, 792528, 832435409032392036, 0, 7, 4140419854959614, 12494640571677175⟩, ⟨71359, 1492, 812475, 837944576295290815, 0, 7, 1964275704266083, 5778174927163730⟩, ⟨71526, 1492, 832424, 842941498215844059, 0, 7, 1984614768718155, 5686976971417393⟩, ⟨71683, 1492, 851178, 847655200887752454, 0, 7, 2003829975434320, 5598683094968445⟩, ⟨71810, 1492, 866349, 851479539397885387, 0, 7, 2019439210951209, 5525424614445615⟩, ⟨71550, 1419, 880662, 853208287580142792, 0, 7, 4166569034899421, 11172732176469187⟩, ⟨71685, 1419, 897618, 857435058222644202, 0, 7, 4188342834922566, 10960208605357594⟩, ⟨71837, 1419, 916708, 862208679719699087, 0, 7, 4212922602007146, 10717733983739325⟩, ⟨72007, 1419, 938059, 867565921402902920, 0, 7, 4240491518622266, 10442491830337707⟩, ⟨72189, 1419, 960917, 873322735516906256, 0, 7, 4270095391460441, 10143056599476282⟩]) (by decide +kernel)

private theorem pass_small6_5_3_7_p0_1 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 960918 1057325 0 6 :=
  agree (xs:=[⟨72520, 1443, 985041, 880187193172670444, 0, 7, 3592743836274870, 8203471047820539⟩, ⟨72871, 1467, 1010806, 887567002421289752, 0, 7, 2912868057061497, 6364787380542089⟩, ⟨73082, 1467, 1036440, 894176395558403254, 0, 7, 2942410038444901, 6141611980803461⟩, ⟨73143, 1449, 1057324, 898948353591522327, 0, 7, 3503105945642148, 7032858288896335⟩]) (by decide +kernel)

private theorem pass_small6_5_3_7_p0 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 720681 1057325 0 6 :=
  (Coverage.join pass_small6_5_3_7_p0_0 pass_small6_5_3_7_p0_1)

private theorem pass_small6_5_3_7_p1_0 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 1057325 1369035 0 6 :=
  agree (xs:=[⟨73292, 1449, 1075723, 903594166314897655, 0, 7, 2016732767490709, 3907258179288802⟩, ⟨73024, 1377, 1099713, 906898188356958157, 0, 7, 4221171319775273, 7791882528076233⟩, ⟨73221, 1377, 1125210, 913285095495568764, 0, 7, 4259704493258316, 7448698047224575⟩, ⟨73591, 1401, 1152205, 921080409876930479, 0, 7, 3573173457775214, 5880243693762531⟩, ⟨73969, 1425, 1179292, 929009395988288550, 0, 7, 2882564086236327, 4445880950784890⟩, ⟨74200, 1425, 1208183, 936429698790407789, 0, 7, 2922920901537190, 4185988363715349⟩, ⟨74415, 1425, 1235072, 943367889839913392, 0, 7, 2960698906524997, 3936402254817136⟩, ⟨74618, 1425, 1260460, 949946987499955509, 0, 7, 2996553276697907, 3693863697631156⟩, ⟨74800, 1424, 1284156, 956063058282787415, 0, 7, 3053617025259188, 3488180611472564⟩, ⟨74954, 1424, 1303430, 961093992234404362, 0, 7, 3072610131802752, 3283964600707885⟩, ⟨75079, 1424, 1319074, 965188155899809353, 0, 7, 3088094938224170, 3116225930016769⟩, ⟨74840, 1376, 1335748, 967100252483759587, 0, 7, 4685520532609927, 4430174820601010⟩, ⟨74968, 1376, 1352326, 971449063357197948, 0, 7, 4735282819138855, 4177765695230233⟩, ⟨75097, 1376, 1369034, 975846532260654990, 0, 7, 4785664232047091, 3917196447749360⟩]) (by decide +kernel)

private theorem pass_small6_5_3_7_p1_1 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 1369035 1425794 0 6 :=
  agree (xs:=[⟨75217, 1376, 1384576, 979950439167932810, 0, 7, 4832737505607801, 3669203741993410⟩, ⟨75330, 1376, 1399211, 983826629835740973, 0, 7, 4877246371981847, 3430709246679659⟩, ⟨75436, 1376, 1412940, 987473028850172525, 0, 7, 4919157450088812, 3202563954837254⟩, ⟨75536, 1376, 1425793, 990920321301618405, 0, 7, 4958837057476913, 2985263643461624⟩]) (by decide +kernel)

private theorem pass_small6_5_3_7_p1 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 1057325 1425794 0 6 :=
  (Coverage.join pass_small6_5_3_7_p1_0 pass_small6_5_3_7_p1_1)

private theorem pass_small6_5_3_7_p2_0 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 1425794 1631950 0 6 :=
  agree (xs:=[⟨75623, 1376, 1437159, 993930188621751622, 0, 7, 4993469095076353, 2789606355921351⟩, ⟨75710, 1376, 1448427, 996944949027472769, 0, 7, 5028203784282836, 2592878568098333⟩, ⟨75802, 1376, 1460343, 1000140325467584281, 0, 7, 5065045915099557, 2381640451938311⟩, ⟨75900, 1376, 1473035, 1003552387242505679, 0, 7, 5104415930424056, 2153016562816308⟩, ⟨76004, 1376, 1486505, 1007182756597734531, 0, 7, 5146336798332586, 1906259343928880⟩, ⟨76115, 1376, 1500881, 1011068139376767091, 0, 7, 5191237861599210, 1638203247454813⟩, ⟨76233, 1376, 1516164, 1015210651811411512, 0, 7, 5239148903600499, 1347880097795962⟩, ⟨76351, 1376, 1531447, 1019365643339527036, 0, 7, 5287242423098436, 1052006826577725⟩, ⟨76468, 1376, 1546601, 1023497765761396092, 0, 7, 5335107103170854, 753119042788839⟩, ⟨76586, 1376, 1561884, 1027518057823044880, 0, 9, 1978064231430829, 2141972279050230⟩, ⟨76485, 1352, 1577114, 1030584087992154744, 0, 9, 2777130030702953, 2845905696593927⟩, ⟨76615, 1352, 1594250, 1034956005286736155, 0, 9, 1282824794500676, 1230737441318206⟩, ⟨76754, 1352, 1612572, 1039603669968472937, 0, 9, 1316104819928326, 1170679816060055⟩, ⟨76901, 1352, 1631949, 1044533974661873332, 0, 9, 1351513883896062, 1102275924266288⟩]) (by decide +kernel)

private theorem pass_small6_5_3_7_p2_1 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 1631950 1718033 0 6 :=
  agree (xs:=[⟨77047, 1351, 1652450, 1049725542482721566, 0, 9, 1422029947207472, 1048577838116471⟩, ⟨77213, 1351, 1674347, 1055333170124390989, 0, 9, 1462620731130328, 956335377418257⟩, ⟨77379, 1351, 1696244, 1060960691248035035, 0, 9, 1503491349925687, 857471381233176⟩, ⟨77545, 1351, 1718032, 1066607469584065205, 0, 10, 1544640788099840, 2297198283882827⟩]) (by decide +kernel)

private theorem pass_small6_5_3_7_p2 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 1425794 1718033 0 6 :=
  (Coverage.join pass_small6_5_3_7_p2_0 pass_small6_5_3_7_p2_1)

private theorem pass_small6_5_3_7_p3 : Coverage 5 6 87308 33475 6063 13714 2 3 528398 1303 553676901269500849611 1718033 1961785 0 6 :=
  agree (xs:=[⟨77700, 1351, 1738588, 1071899281442714113, 0, 10, 1583313782841815, 2230557555718152⟩, ⟨77603, 1327, 1757836, 1075727154441553252, 0, 10, 2412307182282103, 3221311293088182⟩, ⟨77746, 1327, 1777040, 1080697128484232124, 0, 10, 2449953794406922, 3092105913904982⟩, ⟨77641, 1303, 1796256, 1084454749595268804, 0, 10, 3280996985453424, 3900464395724236⟩, ⟨77791, 1303, 1816771, 1089763317659974732, 0, 10, 3322502759317727, 3689792521670740⟩, ⟨77940, 1303, 1837149, 1095053316495975520, 0, 10, 3363930705806773, 3474301982664698⟩, ⟨78099, 1303, 1858895, 1100640792295014327, 0, 11, 1891731970307873, 3688604562755878⟩, ⟨78257, 1303, 1880504, 1106162576105977303, 0, 11, 1936062140565655, 3615448928526563⟩, ⟨78416, 1303, 1902250, 1111738334459044922, 0, 11, 1980959907968810, 3534962743487982⟩, ⟨78575, 1303, 1923996, 1117333186736019600, 0, 11, 2026144439614240, 3447515556848201⟩, ⟨78734, 1303, 1945742, 1122947141091441663, 0, 11, 2071614007041428, 3353033205916022⟩, ⟨78853, 1303, 1961883, 1127160203440486101, 0, 11, 2105829834244367, 3278751281723059⟩]) (by decide +kernel)

theorem plan_small6_5_3 : PlanD 5 6 3 :=
  ⟨87308,33475,6063,13714,528398,1303,553676901269500849611,card_small6_5_3,(Coverage.join (Coverage.stack (Coverage.stack pass_small6_5_3_6_p0 (Coverage.stack pass_small6_5_3_5_p0 pass_small6_5_3_4_p0)) (Coverage.stack (Coverage.stack pass_small6_5_3_3_p0 pass_small6_5_3_2_p0) (Coverage.stack pass_small6_5_3_1_p0 pass_small6_5_3_0_p0))) (Coverage.join (Coverage.join pass_small6_5_3_7_p0 pass_small6_5_3_7_p1) (Coverage.join pass_small6_5_3_7_p2 pass_small6_5_3_7_p3)))⟩

end Aster71.Bevel.Spot
end

section
set_option linter.all false

set_option Elab.async false

set_option maxRecDepth 38000

set_option maxHeartbeats 7000000

namespace Aster71.Bevel.Spot

open Swell

private def ns_small6_6_2 : List Node := [⟨1,10136988⟩, ⟨124,10197689⟩, ⟨248,10262665⟩, ⟨373,10263373⟩, ⟨497,10265641⟩, ⟨622,10269505⟩, ⟨746,10274898⟩, ⟨1493,10340039⟩, ⟨2240,10460144⟩, ⟨2987,10633216⟩, ⟨3733,10856316⟩, ⟨4480,11126980⟩, ⟨5227,11441572⟩, ⟨5974,11796571⟩, ⟨6721,12188438⟩, ⟨7467,12613129⟩, ⟨8214,13068500⟩, ⟨8961,13550937⟩, ⟨9708,14057617⟩, ⟨10454,14585258⟩, ⟨11201,15132970⟩, ⟨11948,15697996⟩, ⟨12695,16278502⟩, ⟨13442,16872859⟩, ⟨14188,17478809⟩, ⟨14935,18096704⟩, ⟨15682,18724617⟩, ⟨16429,19361556⟩, ⟨17175,20005772⟩, ⟨17922,20658219⟩, ⟨18669,21317347⟩, ⟨19416,21982547⟩, ⟨20163,22653274⟩, ⟨20909,23328136⟩, ⟨21656,24008510⟩, ⟨22403,24693109⟩, ⟨23150,25381584⟩, ⟨23896,26072696⟩, ⟨24643,26768019⟩, ⟨25390,27466374⟩, ⟨26137,28167533⟩, ⟨26884,28871290⟩, ⟨27630,29576510⟩, ⟨28377,30284914⟩, ⟨29124,30995401⟩, ⟨29871,31707832⟩, ⟨30617,32421118⟩, ⟨31364,33137055⟩, ⟨32111,33854578⟩, ⟨32858,34573588⟩, ⟨33605,35293993⟩, ⟨34351,36014741⟩, ⟨35098,36737688⟩, ⟨35845,37461796⟩, ⟨36592,38186998⟩, ⟨37338,38912259⟩, ⟨38085,39639468⟩, ⟨38832,40367599⟩, ⟨39579,41096603⟩, ⟨40326,41826434⟩, ⟨41072,42556071⟩, ⟨41819,43287430⟩, ⟨42566,44019496⟩, ⟨43313,44752234⟩, ⟨44059,45484629⟩, ⟨44806,46218614⟩, ⟨45553,46953180⟩, ⟨46300,47688298⟩, ⟨47047,48423945⟩, ⟨47793,49159109⟩, ⟨48540,49895741⟩, ⟨49287,50632833⟩, ⟨50034,51378844⟩, ⟨50780,52129885⟩, ⟨51527,52881938⟩, ⟨52274,53633996⟩, ⟨53021,54386060⟩, ⟨53768,55138128⟩, ⟨54514,55889194⟩, ⟨55261,56641272⟩, ⟨56008,57393353⟩, ⟨56755,58145439⟩, ⟨57501,58896522⟩, ⟨58248,59648615⟩, ⟨58995,60400713⟩, ⟨59742,61152813⟩, ⟨60489,61904917⟩, ⟨61235,62656017⟩, ⟨61982,63408128⟩, ⟨62729,64160241⟩, ⟨63476,64912357⟩, ⟨64222,65663469⟩, ⟨64969,66415590⟩, ⟨65716,67167714⟩, ⟨66463,67919841⟩, ⟨67210,68671970⟩]

theorem card_small6_6_2 : Swell.CardD 6 6 178000 67210 10753 30582 2 1144540 2155 9110823197164073862165 := by
  have hp : Swell.pageMix 6 6 178000 67210 1144540 2155 0 10136496 ns_small6_6_2=true := by decide +kernel
  exact Swell.cardD (cuts:=[4, 21506, 56457, 61165]) hp (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private theorem pass_small6_6_2_0_p0_0 : Coverage 6 6 178000 67210 10753 30582 2 2 1144540 2155 9110823197164073862165 786426 968151 0 6 :=
  agree (xs:=[⟨145824, 2871, 830440, 14195931874855136614, 0, 7, 44283662145835091, 113075171645771223⟩, ⟨145824, 2871, 871077, 14202796633074360783, 0, 7, 44283662145835091, 106210413426547054⟩, ⟨145175, 2771, 876711, 14159069236679608929, 0, 7, 68003431802625480, 161638635021426862⟩, ⟨145345, 2769, 888324, 14205032786171765729, 0, 7, 68692426666726061, 160233239910213414⟩, ⟨145352, 2769, 888774, 14206828584003935610, 0, 7, 68700671485322740, 160134539409712694⟩, ⟨145557, 2769, 901973, 14259483458834118481, 0, 7, 68942207292754628, 157226282548711309⟩, ⟨145564, 2769, 902424, 14261283499894132868, 0, 7, 68950457536511071, 157126473327926851⟩, ⟨145806, 2771, 917308, 14321106103325732316, 0, 7, 68744287737649007, 152753487085743222⟩, ⟨145813, 2771, 917759, 14322909808274268403, 0, 7, 68752514272926605, 152653483104759642⟩, ⟨146064, 2772, 933554, 14386404587351308012, 0, 7, 68801332059432581, 148616378331443091⟩, ⟨146071, 2772, 934004, 14388212356005992265, 0, 7, 68809549411615767, 148516009049190613⟩, ⟨146344, 2774, 950842, 14456254783027733985, 0, 7, 68636483026146808, 143733819076407075⟩, ⟨146352, 2774, 951356, 14458325564265945617, 0, 7, 68645846819456604, 143618830444835565⟩, ⟨146619, 2775, 968150, 14526234338964217230, 0, 7, 68711080044060364, 139353401076907947⟩]) (by decide +kernel)

private theorem pass_small6_6_2_0_p0_1 : Coverage 6 6 178000 67210 10753 30582 2 2 1144540 2155 9110823197164073862165 968151 1083819 0 6 :=
  agree (xs:=[⟨146626, 2775, 968599, 14528050688807181893, 0, 7, 68719263352750845, 139252295409487602⟩, ⟨147462, 2868, 987637, 14621144153371646837, 0, 7, 23637698017550442, 46182617782405061⟩, ⟨147469, 2868, 988072, 14622888126648179144, 0, 7, 23644986087203442, 46157620660205712⟩, ⟨147801, 2869, 1008342, 14704462045608121938, 0, 7, 23740970478987198, 44509248029651505⟩, ⟨147808, 2869, 1008777, 14706211636173817886, 0, 7, 23748275725926618, 44483536077217183⟩, ⟨148146, 2871, 1029031, 14788221723586760420, 0, 7, 23599483437869068, 42381465207911722⟩, ⟨148153, 2871, 1029465, 14789976437970254664, 0, 7, 23606790759733970, 42355505267044201⟩, ⟨148470, 2873, 1048387, 14866909820036319105, 0, 7, 23434769022914708, 40355300893993891⟩, ⟨148477, 2873, 1048822, 14868669446758250383, 0, 7, 23442075941831308, 40328983980372812⟩, ⟨148750, 2874, 1065375, 14936038788970866832, 0, 7, 23475165130402721, 38903577662528932⟩, ⟨148757, 2874, 1065810, 14937802941883947370, 0, 7, 23482482189228689, 38876736985002495⟩, ⟨147893, 2693, 1083396, 14967917313960097567, 0, 7, 68308863897341321, 108507133542983625⟩, ⟨147900, 2693, 1083818, 14969754762078603453, 0, 7, 68318817033782089, 108412964097018980⟩]) (by decide +kernel)

private theorem pass_small6_6_2_0_p0 : Coverage 6 6 178000 67210 10753 30582 2 2 1144540 2155 9110823197164073862165 786426 1083819 0 6 :=
  (Coverage.join pass_small6_6_2_0_p0_0 pass_small6_6_2_0_p0_1)

private theorem pass_small6_6_2_0_p1_0 : Coverage 6 6 178000 67210 10753 30582 2 2 1144540 2155 9110823197164073862165 1083819 1323220 0 6 :=
  agree (xs:=[⟨148189, 2693, 1102992, 15046196099774993994, 0, 7, 68741065441956158, 104055088585984767⟩, ⟨148510, 2695, 1123373, 15128358158188942914, 0, 7, 68675954390039529, 98617155223486900⟩, ⟨149425, 2786, 1143702, 15233565180967421952, 0, 7, 46607276156103396, 63312673447773146⟩, ⟨149804, 2789, 1166648, 15327974562037650323, 0, 7, 46308197430798002, 58852945097541049⟩, ⟨150184, 2789, 1190938, 15427469370978013104, 0, 7, 46779101647938617, 55116911193067568⟩, ⟨150579, 2791, 1215283, 15528155238953140489, 0, 7, 46753668442449976, 50744987511639383⟩, ⟨150927, 2793, 1236592, 15616719755057732334, 0, 7, 46668127457974457, 46858613970654635⟩, ⟨151254, 2795, 1256532, 15698299162791089955, 0, 7, 23814094849469967, 22099876824989153⟩, ⟨151516, 2796, 1272771, 15764695170740428985, 0, 7, 23969925763557858, 20759628661076958⟩, ⟨151754, 2798, 1286993, 15823318457645560506, 0, 7, 23534337559822912, 19105579296564458⟩, ⟨151942, 2799, 1298491, 15870645718344653949, 0, 7, 23496682572427069, 18044413193009015⟩, ⟨152086, 2800, 1307179, 15906537880111108007, 0, 7, 23343634157933768, 17153221957932693⟩, ⟨151525, 2711, 1314736, 15913905134887442882, 0, 7, 68970223504595549, 48692013793928139⟩, ⟨151654, 2711, 1323219, 15949220533750588733, 0, 7, 69254188906861286, 46651418519958167⟩]) (by decide +kernel)

private theorem pass_small6_6_2_0_p1_1 : Coverage 6 6 178000 67210 10753 30582 2 2 1144540 2155 9110823197164073862165 1323220 1362969 0 6 :=
  agree (xs:=[⟨151792, 2711, 1332294, 15987161689463674127, 0, 7, 69634736441203919, 44497123606639674⟩, ⟨151946, 2712, 1341909, 16027465019399888471, 0, 7, 69555072776481778, 41895055107834408⟩, ⟨152117, 2714, 1352119, 16070448394988420123, 0, 7, 69077946678558756, 38917216152634838⟩, ⟨152291, 2715, 1362968, 16116334202457673623, 0, 7, 69061768655587025, 36049935528920049⟩]) (by decide +kernel)

private theorem pass_small6_6_2_0_p1 : Coverage 6 6 178000 67210 10753 30582 2 2 1144540 2155 9110823197164073862165 1083819 1362969 0 6 :=
  (Coverage.join pass_small6_6_2_0_p1_0 pass_small6_6_2_0_p1_1)

private theorem pass_small6_6_2_0_p2_0 : Coverage 6 6 178000 67210 10753 30582 2 2 1144540 2155 9110823197164073862165 1362969 1487145 0 6 :=
  agree (xs:=[⟨152456, 2715, 1373864, 16161890970509683897, 0, 7, 69456093336671353, 33368832805660490⟩, ⟨152629, 2716, 1384696, 16207630470800719822, 0, 7, 69431389501103907, 30488003713501246⟩, ⟨152793, 2717, 1394931, 16250919847553905339, 0, 7, 69379685273997733, 27756479237024353⟩, ⟨152956, 2718, 1405092, 16293977760316322723, 0, 7, 69326769926542300, 25048125026025876⟩, ⟨153110, 2719, 1414655, 16334599650351592793, 0, 7, 69264930663088576, 22499000972338315⟩, ⟨153246, 2720, 1423032, 16370257389696692012, 0, 7, 69162887649730876, 20255705018693688⟩, ⟨153373, 2721, 1430812, 16403437000901981545, 0, 7, 69040536486400617, 18170863244410416⟩, ⟨153478, 2721, 1437692, 16432654338255466650, 0, 7, 69272661828713378, 16413887469591914⟩, ⟨153583, 2721, 1444572, 16462019543273195328, 0, 7, 69568419985271081, 14658134878030635⟩, ⟨153709, 2722, 1452276, 16494923347770251816, 0, 7, 69401982298215235, 12583451151405983⟩, ⟨153843, 2723, 1460499, 16530114292706086860, 0, 7, 69272134807898009, 10386962138725460⟩, ⟨153984, 2724, 1469174, 16567326233148757401, 0, 7, 69179392036368272, 8083736941749698⟩, ⟨154118, 2724, 1477943, 16604938016286424987, 0, 7, 69536217219457969, 5799371021534002⟩, ⟨153837, 2675, 1487144, 16638048501589697721, 0, 9, 36439610030761589, 38199705025152089⟩]) (by decide +kernel)

private theorem pass_small6_6_2_0_p2_1 : Coverage 6 6 178000 67210 10753 30582 2 2 1144540 2155 9110823197164073862165 1487145 1523043 0 6 :=
  agree (xs:=[⟨153976, 2675, 1496408, 16675923215903486170, 0, 9, 36667981372229428, 37143284261873423⟩, ⟨154115, 2675, 1505672, 16713334158796884393, 0, 9, 13720165642758521, 13413149301890824⟩, ⟨154246, 2675, 1514402, 16748359026244618279, 0, 9, 13937134706524184, 13161124505350680⟩, ⟨154376, 2675, 1523042, 16783163484116104375, 0, 9, 14152988361375377, 12898491452939867⟩]) (by decide +kernel)

private theorem pass_small6_6_2_0_p2 : Coverage 6 6 178000 67210 10753 30582 2 2 1144540 2155 9110823197164073862165 1362969 1523043 0 6 :=
  (Coverage.join pass_small6_6_2_0_p2_0 pass_small6_6_2_0_p2_1)

private theorem pass_small6_6_2_0_p3_0 : Coverage 6 6 178000 67210 10753 30582 2 2 1144540 2155 9110823197164073862165 1523043 1638861 0 6 :=
  agree (xs:=[⟨154330, 2656, 1531208, 16812244887142999226, 0, 9, 19384758739083436, 17062675479788170⟩, ⟨154444, 2656, 1538860, 16842992752026802007, 0, 9, 19579254658936767, 16662353217552960⟩, ⟨154544, 2656, 1545572, 16869995238928641863, 0, 9, 19750201242059417, 16302143266122179⟩, ⟨154637, 2656, 1551815, 16895133363678764171, 0, 9, 19909463221148951, 15959453788666285⟩, ⟨154719, 2656, 1557319, 16917318704910853356, 0, 9, 20050112712508479, 15651224573033609⟩, ⟨154795, 2656, 1562420, 16937897935729509452, 0, 9, 20180658811603032, 15360438738552677⟩, ⟨154782, 2645, 1568235, 16959050366062849804, 0, 9, 23248773311644767, 17180008400212349⟩, ⟨154893, 2646, 1575104, 16986987192582182794, 0, 9, 23161095919717988, 16508324158537396⟩, ⟨155008, 2646, 1582852, 17018299717141995592, 0, 10, 23361923806525403, 39322898804622199⟩, ⟨155163, 2648, 1592057, 17055994965906920176, 0, 9, 23069378095726094, 14951041613835118⟩, ⟨155316, 2648, 1602357, 17097752485190969118, 0, 10, 23337241721095995, 37544930693549582⟩, ⟨155489, 2649, 1613378, 17142736519109151534, 0, 10, 23358371663757744, 36596897034652426⟩, ⟨155682, 2650, 1625735, 17193254660310358369, 0, 10, 23414867578316290, 35581677374383922⟩, ⟨155896, 2652, 1638860, 17247261355050712709, 0, 9, 23225292016922006, 10905461099101752⟩]) (by decide +kernel)

private theorem pass_small6_6_2_0_p3_1 : Coverage 6 6 178000 67210 10753 30582 2 2 1144540 2155 9110823197164073862165 1638861 1694619 0 6 :=
  agree (xs:=[⟨156113, 2653, 1652807, 17304513857874319840, 0, 10, 23324455890507268, 33035534874796951⟩, ⟨156320, 2653, 1666717, 17361492192305991415, 0, 10, 23690688257739161, 32297161474174683⟩, ⟨156547, 2655, 1680668, 17419304097643556687, 0, 10, 23524226758013004, 30818294901265617⟩, ⟨156765, 2656, 1694618, 17477115267692850373, 0, 10, 23626594170909295, 29695113147943538⟩]) (by decide +kernel)

private theorem pass_small6_6_2_0_p3 : Coverage 6 6 178000 67210 10753 30582 2 2 1144540 2155 9110823197164073862165 1523043 1694619 0 6 :=
  (Coverage.join pass_small6_6_2_0_p3_0 pass_small6_6_2_0_p3_1)

private theorem pass_small6_6_2_0_p4_0 : Coverage 6 6 178000 67210 10753 30582 2 2 1144540 2155 9110823197164073862165 1694619 1941848 0 6 :=
  agree (xs:=[⟨156980, 2658, 1707761, 17531754041484130992, 0, 10, 23438477305013413, 28283553471858245⟩, ⟨156647, 2554, 1755955, 17699366854066979836, 0, 10, 52661707814749269, 53866034209209649⟩, ⟨157065, 2580, 1766673, 17751160287623595757, 0, 10, 22940344408372494, 22527032462874053⟩, ⟨157263, 2580, 1780355, 17806451823456106788, 0, 11, 23328539795871996, 45019194402904941⟩, ⟨157517, 2583, 1795763, 17869853255416325921, 0, 10, 22948335139411328, 19988312952869140⟩, ⟨157754, 2583, 1812121, 17936294900426368566, 0, 11, 23415387749278174, 42349370550249176⟩, ⟨158027, 2585, 1829510, 18007807328503132336, 0, 11, 23366902266812376, 40711664346758586⟩, ⟨158301, 2587, 1846942, 18079717815877824018, 0, 11, 23320723185873315, 39080430651326766⟩, ⟨158575, 2589, 1864346, 18151745139058688963, 0, 10, 23274863276400522, 14183474955285761⟩, ⟨158833, 2591, 1880623, 18219359587023014759, 0, 10, 23197388744280625, 12695894472239248⟩, ⟨159071, 2591, 1896999, 18286814504363720709, 0, 11, 23673123893123718, 35150539669172603⟩, ⟨159304, 2592, 1912275, 18350282239369972271, 0, 11, 23843683975016277, 34014341699024246⟩, ⟨159535, 2594, 1926640, 18410541191000914675, 0, 11, 23713565214856958, 32529261108902482⟩, ⟨158864, 2514, 1941847, 18440923937628548341, 0, 11, 46175283500196735, 60662658919968619⟩]) (by decide +kernel)

private theorem pass_small6_6_2_0_p4_1 : Coverage 6 6 178000 67210 10753 30582 2 2 1144540 2155 9110823197164073862165 1941848 1958963 0 6 :=
  agree (xs:=[⟨159151, 2518, 1958962, 18513204843519114356, 0, 11, 45599778293995328, 56929447330267391⟩]) (by decide +kernel)

private theorem pass_small6_6_2_0_p4 : Coverage 6 6 178000 67210 10753 30582 2 2 1144540 2155 9110823197164073862165 1694619 1958963 0 6 :=
  (Coverage.join pass_small6_6_2_0_p4_0 pass_small6_6_2_0_p4_1)

private theorem pass_small6_6_2_0_p5 : Coverage 6 6 178000 67210 10753 30582 2 2 1144540 2155 9110823197164073862165 1958963 2140129 0 6 :=
  agree (xs:=[⟨159408, 2518, 1977203, 18588323167538047325, 0, 11, 46157734737372592, 54414198129897838⟩, ⟨159705, 2520, 1996608, 18669527289898046392, 0, 11, 46203555923996828, 51048034295147710⟩, ⟨160001, 2522, 2015911, 18750583712209867659, 0, 11, 46247465198608076, 47691110705353261⟩, ⟨160299, 2524, 2035325, 18831389817109704511, 0, 11, 23321226856668095, 22322078683041235⟩, ⟨160596, 2526, 2054637, 18911340356883436776, 0, 11, 23380537202406724, 20656417070825957⟩, ⟨160871, 2526, 2074046, 18991103211005734570, 0, 11, 24583778103785897, 19899295972437046⟩, ⟨161152, 2528, 2092184, 19066774827760469743, 0, 11, 24579647871715938, 18195262863532885⟩, ⟨156897, 2155, 2110349, 19023783693129518868, 0, 11, 186143169336873701, 124895232816670907⟩, ⟨157251, 2155, 2139632, 19146062881541742638, 0, 11, 187502324369997826, 104862082544662098⟩, ⟨157259, 2155, 2140236, 19148791202274458340, 0, 11, 187533085324678898, 104447195143027376⟩]) (by decide +kernel)

theorem plan_small6_6_2 : PlanD 6 6 2 :=
  ⟨178000,67210,10753,30582,1144540,2155,9110823197164073862165,card_small6_6_2,(Coverage.join (Coverage.join pass_small6_6_2_0_p0 (Coverage.join pass_small6_6_2_0_p1 pass_small6_6_2_0_p2)) (Coverage.join pass_small6_6_2_0_p3 (Coverage.join pass_small6_6_2_0_p4 pass_small6_6_2_0_p5)))⟩

private def ns_small6_6_3 : List Node := [⟨1,5280348⟩, ⟨65,5311933⟩, ⟨130,5345573⟩, ⟨195,5345951⟩, ⟨261,5347176⟩, ⟨326,5349212⟩, ⟨391,5352067⟩, ⟨783,5386541⟩, ⟨1175,5450062⟩, ⟨1566,5541290⟩, ⟨1958,5659301⟩, ⟨2350,5802257⟩, ⟨2741,5967908⟩, ⟨3133,6155228⟩, ⟨3525,6361938⟩, ⟨3916,6585610⟩, ⟨4308,6825648⟩, ⟨4700,7079878⟩, ⟨5091,7346111⟩, ⟨5483,7624360⟩, ⟨5875,7912742⟩, ⟨6267,8210171⟩, ⟨6658,8514893⟩, ⟨7050,8827615⟩, ⟨7442,9146811⟩, ⟨7833,9470977⟩, ⟨8225,9801186⟩, ⟨8617,10136095⟩, ⟨9008,10474375⟩, ⟨9400,10817352⟩, ⟨9792,11163804⟩, ⟨10183,11512518⟩, ⟨10575,11864995⟩, ⟨10967,12220093⟩, ⟨11358,12576672⟩, ⟨11750,12936355⟩, ⟨12142,13298052⟩, ⟨12534,13661601⟩, ⟨12925,14025922⟩, ⟨13317,14392747⟩, ⟨13709,14761028⟩, ⟨14100,15129713⟩, ⟨14492,15500591⟩, ⟨14884,15872630⟩, ⟨15275,16244797⟩, ⟨15667,16618924⟩, ⟨16059,16993990⟩, ⟨16450,17368976⟩, ⟨16842,17745743⟩, ⟨17234,18123281⟩, ⟨17626,18501543⟩, ⟨18017,18879517⟩, ⟨18409,19259095⟩, ⟨18801,19639276⟩, ⟨19192,20019052⟩, ⟨19584,20400334⟩, ⟨19976,20782122⟩, ⟨20367,21163412⟩, ⟨20759,21546130⟩, ⟨21151,21929276⟩, ⟨21542,22311850⟩, ⟨21934,22695787⟩, ⟨22326,23080091⟩, ⟨22717,23463762⟩, ⟨23109,23848744⟩, ⟨23501,24234043⟩, ⟨23893,24619642⟩, ⟨24284,25004543⟩, ⟨24676,25390701⟩, ⟨25068,25777121⟩, ⟨25459,26162803⟩, ⟨25851,26549710⟩, ⟨26243,26936846⟩, ⟨26634,27323211⟩, ⟨27026,27710774⟩, ⟨27418,28098538⟩, ⟨27809,28485504⟩, ⟨28201,28873644⟩, ⟨28593,29261961⟩, ⟨28984,29649458⟩, ⟨29376,30038109⟩, ⟨29768,30426917⟩, ⟨30160,30815877⟩, ⟨30551,31203989⟩, ⟨30943,31593235⟩, ⟨31335,31982615⟩, ⟨31726,32375703⟩, ⟨32118,32770402⟩, ⟨32510,33165102⟩, ⟨32901,33558796⟩, ⟨33293,33953499⟩, ⟨33685,34348202⟩, ⟨34076,34741900⟩, ⟨34468,35136605⟩, ⟨34860,35531311⟩, ⟨35252,35926018⟩]

theorem card_small6_6_3 : Swell.CardD 6 6 91116 35252 6179 14552 3 599305 1355 693674732171282415512 := by
  have hp : Swell.pageMix 6 6 91116 35252 599305 1355 0 5279856 ns_small6_6_3=true := by decide +kernel
  exact Swell.cardD (cuts:=[6, 18537, 29105]) hp (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private theorem pass_small6_6_3_0_p0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 786426 854116 6 6 :=
  agree (xs:=[⟨74856, 1562, 835469, 1020755074142488480, 12354, 7, 1982265033227362, 5023544332043327⟩, ⟨74860, 1562, 854115, 1021030935079210877, 12354, 7, 1982659522714584, 4883519782566461⟩]) (by decide +kernel)

private theorem pass_small6_6_3_1_p0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 786426 854116 5 5 :=
  agree (xs:=[⟨75205, 1567, 827730, 1031498538635025108, 12355, 7, 1905555552480705, 4885399450260247⟩, ⟨74813, 1539, 854115, 1022764139046671314, 12220, 7, 2823046386329067, 6953489853802496⟩]) (by decide +kernel)

private theorem pass_small6_6_3_2_p0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 786426 854116 4 4 :=
  agree (xs:=[⟨75128, 1551, 835105, 1031120872748713616, 12356, 7, 2506179838011228, 6354752519630055⟩, ⟨75128, 1551, 854115, 1031302614382016661, 12356, 7, 2506179838011228, 6173010886327010⟩]) (by decide +kernel)

private theorem pass_small6_6_3_3_p0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 786426 854116 3 3 :=
  agree (xs:=[⟨74865, 1522, 847568, 1026540035291683867, 12357, 7, 3527146022119234, 8775858563137073⟩, ⟨74804, 1551, 854115, 1020145144455944557, 12357, 7, 2526268914884065, 6222492606813075⟩]) (by decide +kernel)

private theorem pass_small6_6_3_4_p0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 786426 854116 2 2 :=
  agree (xs:=[⟨74597, 1532, 837659, 1015704499040180506, 12237, 7, 3202396356179974, 8088902054044728⟩, ⟨74692, 1532, 852295, 1019068529386907093, 12237, 7, 3215559570039726, 7942620059036228⟩, ⟨74829, 1556, 854115, 1019995771521967436, 12358, 7, 2416631092997068, 5952441967271308⟩]) (by decide +kernel)

private theorem pass_small6_6_3_5_p0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 786426 854116 1 1 :=
  agree (xs:=[⟨74663, 1532, 833666, 1017600429705112951, 12358, 7, 3270981998359254, 8311965745494970⟩, ⟨74772, 1561, 844728, 1017016420118650137, 12358, 7, 2296968182817634, 5739949505858650⟩, ⟨74855, 1561, 854115, 1019880074548269228, 12358, 7, 2307400676452548, 5683394814221657⟩]) (by decide +kernel)

private theorem pass_small6_6_3_6_p0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 786426 854116 0 0 :=
  agree (xs:=[⟨74415, 1537, 817250, 1008201761655079601, 12235, 7, 3116091169993424, 8113505266670347⟩, ⟨74615, 1537, 840442, 1015150046966421065, 12235, 7, 3145397572855358, 7911536885178376⟩, ⟨74733, 1537, 854115, 1019262700860145807, 12235, 7, 3162531768603706, 7789681626134855⟩]) (by decide +kernel)

private theorem pass_small6_6_3_7_p0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 854116 921806 6 6 :=
  agree (xs:=[⟨75016, 1520, 897383, 1033320634530974891, 12354, 7, 3442012681827303, 7909956382081792⟩, ⟨75241, 1562, 897672, 1034256197694629798, 12354, 7, 2021179452957034, 4642566180140803⟩, ⟨75042, 1487, 921449, 1039902024239334432, 12354, 7, 4587219476343253, 10120584467618769⟩, ⟨75045, 1487, 921805, 1040010425639959867, 12354, 7, 4587633620763248, 10115268022288429⟩]) (by decide +kernel)

private theorem pass_small6_6_3_8_p0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 854116 921806 5 5 :=
  agree (xs:=[⟨75015, 1525, 894171, 1032218649029293209, 12355, 7, 3327873412311297, 7688433128605470⟩, ⟨75045, 1525, 897677, 1033280221733265980, 12355, 7, 3331725594640525, 7652773287106722⟩, ⟨74939, 1468, 921474, 1039265864888099408, 12355, 7, 5287646737088447, 11665402651801436⟩, ⟨74942, 1468, 921805, 1039374619408481345, 12355, 7, 5288093161286687, 11659710446612802⟩]) (by decide +kernel)

private theorem pass_small6_6_3_9_p0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 854116 921806 4 4 :=
  agree (xs:=[⟨75041, 1530, 894125, 1032074297403912762, 12356, 7, 3217527317935700, 7434063581293536⟩, ⟨75056, 1530, 895872, 1032603640363416007, 12356, 7, 3219427577458879, 7416998956928446⟩, ⟨74952, 1473, 919760, 1038628001686356324, 12356, 7, 5173225587384019, 11446795688857081⟩, ⟨74956, 1473, 920244, 1038773468723083905, 12356, 7, 5173877365079645, 11438685277787358⟩, ⟨74966, 1473, 921454, 1040177925713406070, 0, 7, 5179974063593307, 11428254545697465⟩, ⟨74969, 1473, 921805, 1040287076592083930, 0, 7, 5180501892390978, 11422482583251486⟩]) (by decide +kernel)

private theorem pass_small6_6_3_10_p0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 854116 921806 3 3 :=
  agree (xs:=[⟨74857, 1507, 886722, 1029385041812791403, 11512, 7, 4034681459041757, 9436029997387529⟩, ⟨74879, 1476, 908982, 1035223583024172016, 12357, 7, 5114325000972338, 11526740853784487⟩, ⟨74986, 1476, 921805, 1039103402099326669, 12357, 7, 5131858520860673, 11315228870071372⟩]) (by decide +kernel)

private theorem pass_small6_6_3_11_p0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 854116 921806 2 2 :=
  agree (xs:=[⟨75050, 1499, 914650, 1037257561488713879, 12125, 7, 4400213552315741, 9822125859904746⟩, ⟨75013, 1481, 921805, 1038974329419453997, 12358, 7, 5020436041813732, 11069553575913921⟩]) (by decide +kernel)

private theorem pass_small6_6_3_12_p0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 854116 921806 1 1 :=
  agree (xs:=[⟨74704, 1502, 871674, 1024122656996678296, 12258, 7, 4301083016488024, 10305968770266172⟩, ⟨75113, 1561, 883662, 1028815121967615770, 12358, 7, 2339567709088672, 5498926569170878⟩, ⟨74816, 1486, 894995, 1030771896418494067, 12358, 7, 4872389631262500, 11241435414403930⟩, ⟨74965, 1486, 912865, 1036138828239103387, 12358, 7, 4897043741187678, 10964491846071002⟩, ⟨74969, 1486, 913345, 1036283135319468074, 12358, 7, 4897702904082368, 10956999751400183⟩, ⟨74966, 1473, 921454, 1040177925713406070, 0, 7, 5179974063593307, 11428254545697465⟩, ⟨74969, 1473, 921805, 1040287076592083930, 0, 7, 5180501892390978, 11422482583251486⟩]) (by decide +kernel)

private theorem pass_small6_6_3_13_p0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 854116 921806 0 0 :=
  agree (xs:=[⟨75015, 1502, 908577, 1034981890446684306, 12282, 7, 4407942159939133, 9941494885553946⟩, ⟨75062, 1490, 921805, 1038709352606828746, 12358, 7, 4832389442061227, 10654929847338986⟩]) (by decide +kernel)

private theorem pass_small6_6_3_14_p0_0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 921806 1165814 0 6 :=
  agree (xs:=[⟨75073, 1473, 934401, 1044083551367431193, 0, 7, 5198803033955879, 11213032643943114⟩, ⟨75177, 1472, 947659, 1048068643961121541, 0, 7, 5252045129299586, 11062244270352853⟩, ⟨75293, 1472, 961704, 1052323702436697438, 0, 7, 5272536364202644, 10822915506935772⟩, ⟨75410, 1472, 975869, 1056623102985237540, 0, 7, 3507525395741730, 7010354359698237⟩, ⟨75828, 1520, 992593, 1062866955150272403, 0, 7, 1878144700278327, 3633954650353512⟩, ⟨75980, 1520, 1010416, 1068243664305881404, 0, 7, 1902590169367419, 3551897441813359⟩, ⟨76132, 1520, 1028239, 1073636939339783792, 0, 7, 1927119114562983, 3466666334141243⟩, ⟨76284, 1520, 1046061, 1079046761859538528, 0, 7, 1951729909897915, 3378248931757467⟩, ⟨75814, 1423, 1061673, 1080798260871681855, 0, 7, 5342115382902175, 8928516536930384⟩, ⟨75954, 1423, 1079207, 1086036455796188227, 0, 7, 5372633781096514, 8620164473325396⟩, ⟨76111, 1423, 1098870, 1091933559730069254, 0, 7, 5416908203154005, 8284887341841713⟩, ⟨76269, 1423, 1118658, 1097900605258231198, 0, 7, 5482630851883925, 7971549163566033⟩, ⟨76766, 1471, 1140854, 1106316909616066172, 0, 7, 3801168056237592, 5204913620462784⟩, ⟨76972, 1471, 1165813, 1113958632696335582, 0, 7, 3840840450627019, 4893546389107780⟩]) (by decide +kernel)

private theorem pass_small6_6_3_14_p0_1 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 1165814 1268398 0 6 :=
  agree (xs:=[⟨77247, 1479, 1192394, 1122451066710732044, 0, 7, 3601581854046154, 4223516391433854⟩, ⟨77481, 1479, 1220591, 1131176190317283888, 0, 7, 3645842488317514, 3883262292387293⟩, ⟨77700, 1479, 1246981, 1139316335723504302, 0, 7, 1940030025056459, 1871063579883191⟩, ⟨77878, 1479, 1268397, 1145870149821893708, 0, 7, 2011866340620134, 1775985633913286⟩]) (by decide +kernel)

private theorem pass_small6_6_3_14_p0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 921806 1268398 0 6 :=
  (Coverage.join pass_small6_6_3_14_p0_0 pass_small6_6_3_14_p0_1)

private theorem pass_small6_6_3_14_p1_0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 1268398 1449403 0 6 :=
  agree (xs:=[⟨78034, 1479, 1287229, 1151638659200272643, 0, 7, 2075158705045254, 1682781265420551⟩, ⟨78161, 1479, 1302533, 1156351347411770866, 0, 7, 2126914521173886, 1600581391660827⟩, ⟨78248, 1478, 1313937, 1159834807090920319, 0, 7, 2238043731141187, 1586849022916722⟩, ⟨77987, 1431, 1326108, 1161995382184657179, 0, 7, 5651984555933017, 3745034841142475⟩, ⟨78278, 1455, 1339114, 1166808389535357623, 0, 7, 3993484101719390, 2447971142858475⟩, ⟨78390, 1455, 1352833, 1171100493287824016, 0, 7, 4042690044081497, 2266564498324546⟩, ⟨78494, 1454, 1366543, 1175367619553875878, 0, 7, 4164755252513100, 2117186657774556⟩, ⟨78606, 1454, 1380271, 1179687875836905256, 0, 7, 4214380645888560, 1921714746499210⟩, ⟨78718, 1454, 1393999, 1184020291189342849, 0, 7, 4264152041479763, 1721104183398625⟩, ⟨78824, 1454, 1406992, 1188131826388604725, 0, 7, 4311390272789734, 1526479251017404⟩, ⟨78922, 1454, 1419004, 1191942751448143937, 0, 7, 4355177410023938, 1342418842638985⟩, ⟨79008, 1454, 1429545, 1195294712389742788, 0, 7, 4393692260723268, 1177616927836141⟩, ⟨79089, 1454, 1439474, 1198458375996105850, 0, 7, 4430043592188701, 1019567070022311⟩, ⟨79170, 1454, 1449402, 1201628722270382516, 0, 7, 4464782528256483, 858470529763182⟩]) (by decide +kernel)

private theorem pass_small6_6_3_14_p1_1 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 1449403 1490942 0 6 :=
  agree (xs:=[⟨79251, 1454, 1459330, 1204805785063716020, 0, 7, 4496571873124931, 694287273928088⟩, ⟨79332, 1454, 1469259, 1207988888260975958, 0, 7, 4528432625803368, 527687192613279⟩, ⟨79213, 1430, 1479863, 1211065518598155219, 0, 9, 2270516564965933, 2443249535604649⟩, ⟨79302, 1430, 1490941, 1214482910640316705, 0, 9, 2292219815516553, 2369736480649282⟩]) (by decide +kernel)

private theorem pass_small6_6_3_14_p1 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 1268398 1490942 0 6 :=
  (Coverage.join pass_small6_6_3_14_p1_0 pass_small6_6_3_14_p1_1)

private theorem pass_small6_6_3_14_p2_0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 1490942 1748023 0 6 :=
  agree (xs:=[⟨79403, 1430, 1503542, 1218342795855290504, 0, 9, 490322192155671, 483334262964487⟩, ⟨79511, 1430, 1517002, 1222412948652300798, 0, 9, 516994054623066, 483080519454234⟩, ⟨79625, 1430, 1531210, 1226719126729721714, 0, 9, 545263858449515, 479943018717350⟩, ⟨79730, 1429, 1545409, 1231004407756004202, 0, 9, 611244023877176, 504911011407423⟩, ⟨79844, 1429, 1559626, 1235332945935562715, 0, 9, 639814681186490, 493812048173429⟩, ⟨79747, 1405, 1574752, 1239216623801609032, 0, 9, 1574820249152466, 1124584964755414⟩, ⟨79881, 1405, 1591749, 1244388432892076472, 0, 9, 1610440225736475, 1045602939073844⟩, ⟨80032, 1405, 1610903, 1250233600690902313, 0, 9, 1650769421159231, 951170992881158⟩, ⟨80202, 1405, 1632466, 1256836094268667242, 0, 9, 1696413267422643, 837930204463781⟩, ⟨80382, 1405, 1655298, 1263852195967380525, 0, 9, 1745017273035228, 709951714339268⟩, ⟨80564, 1404, 1679612, 1271314039039250958, 0, 10, 1835044789370420, 2411422344710926⟩, ⟨80755, 1404, 1703857, 1278820119997296625, 0, 10, 1887338155259518, 2305585894873971⟩, ⟨80935, 1404, 1726705, 1285920653203637857, 0, 10, 1936900025528503, 2197314306991180⟩, ⟨80962, 1390, 1748022, 1291962242607495504, 0, 10, 2517108196814651, 2650844932979638⟩]) (by decide +kernel)

private theorem pass_small6_6_3_14_p2_1 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 1748023 1837425 0 6 :=
  agree (xs:=[⟨81027, 1380, 1769416, 1298133052587696473, 0, 10, 1128389532007109, 1096252400331522⟩, ⟨81192, 1379, 1792056, 1304997060433647730, 0, 10, 1218592376679909, 1078642798996172⟩, ⟨81368, 1379, 1814801, 1311963387511355172, 0, 10, 1270632740399913, 1014459755464626⟩, ⟨81290, 1355, 1837424, 1317739203963077416, 0, 11, 2255923643571167, 3862343269980429⟩]) (by decide +kernel)

private theorem pass_small6_6_3_14_p2 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 1490942 1837425 0 6 :=
  (Coverage.join pass_small6_6_3_14_p2_0 pass_small6_6_3_14_p2_1)

private theorem pass_small6_6_3_14_p3_0 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 1837425 2130532 0 6 :=
  agree (xs:=[⟨81473, 1355, 1861568, 1325121664252865668, 0, 11, 2312979128076601, 3746997247010384⟩, ⟨81668, 1355, 1887215, 1333018417743001479, 0, 11, 2374143831323408, 3613807655357972⟩, ⟨81863, 1355, 1912862, 1340947040481471379, 0, 11, 2435682885930120, 3469183094852617⟩, ⟨82058, 1355, 1938509, 1348907530096761820, 0, 11, 2497590107890425, 3313005487925070⟩, ⟨82253, 1355, 1964155, 1356899871123559020, 0, 11, 2559859072456591, 3145168646370072⟩, ⟨82435, 1355, 1988092, 1364388134330556130, 0, 11, 2618297473713462, 2977885889426322⟩, ⟨82607, 1355, 2010714, 1371490449757895235, 0, 11, 2673804733293012, 2810277463286681⟩, ⟨82778, 1355, 2033204, 1378512706884014054, 0, 11, 907546702244330, 876007737181441⟩, ⟨82928, 1355, 2052933, 1384611181149823520, 0, 11, 956554481102652, 851321957449547⟩, ⟨83068, 1355, 2071346, 1390320095596543899, 0, 11, 1002538900436792, 821829183169033⟩, ⟨83200, 1355, 2088707, 1395717832161514081, 0, 11, 1046109374307150, 788265345826208⟩, ⟨83316, 1355, 2103963, 1400473352771013626, 0, 11, 1084568265062088, 754126283699768⟩, ⟨83424, 1355, 2118168, 1404911052742471259, 0, 11, 1120516269589085, 718403508872366⟩, ⟨83518, 1355, 2130531, 1408781453779510754, 0, 11, 1151914498268268, 684208491446904⟩]) (by decide +kernel)

private theorem pass_small6_6_3_14_p3_1 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 2130532 2140129 0 6 :=
  agree (xs:=[⟨83592, 1355, 2140236, 1411833454207217138, 0, 11, 1176703875815417, 655369259936533⟩]) (by decide +kernel)

private theorem pass_small6_6_3_14_p3 : Coverage 6 6 91116 35252 6179 14552 2 3 599305 1355 693674732171282415512 1837425 2140129 0 6 :=
  (Coverage.join pass_small6_6_3_14_p3_0 pass_small6_6_3_14_p3_1)

theorem plan_small6_6_3 : PlanD 6 6 3 :=
  ⟨91116,35252,6179,14552,599305,1355,693674732171282415512,card_small6_6_3,(Coverage.join (Coverage.stack (Coverage.stack pass_small6_6_3_6_p0 (Coverage.stack pass_small6_6_3_5_p0 pass_small6_6_3_4_p0)) (Coverage.stack (Coverage.stack pass_small6_6_3_3_p0 pass_small6_6_3_2_p0) (Coverage.stack pass_small6_6_3_1_p0 pass_small6_6_3_0_p0))) (Coverage.join (Coverage.stack (Coverage.stack pass_small6_6_3_13_p0 (Coverage.stack pass_small6_6_3_12_p0 pass_small6_6_3_11_p0)) (Coverage.stack (Coverage.stack pass_small6_6_3_10_p0 pass_small6_6_3_9_p0) (Coverage.stack pass_small6_6_3_8_p0 pass_small6_6_3_7_p0))) (Coverage.join (Coverage.join pass_small6_6_3_14_p0 pass_small6_6_3_14_p1) (Coverage.join pass_small6_6_3_14_p2 pass_small6_6_3_14_p3))))⟩

end Aster71.Bevel.Spot
end

section
set_option linter.all false

set_option Elab.async false

set_option maxRecDepth 38000

set_option maxHeartbeats 7000000

namespace Aster71.Bevel.Spot

open Swell

private def ns_small6_7_2 : List Node := [⟨1,12049224⟩, ⟨176,12199421⟩, ⟨353,12199421⟩, ⟨530,12200938⟩, ⟨707,12205707⟩, ⟨884,12213144⟩, ⟨1060,12223177⟩, ⟨2121,12338763⟩, ⟨3182,12546426⟩, ⟨4243,12841488⟩, ⟨5304,13218001⟩, ⟨6365,13669204⟩, ⟨7425,14187436⟩, ⟨8486,14766537⟩, ⟨9547,15399193⟩, ⟨10608,16079024⟩, ⟨11669,16800235⟩, ⟨12730,17557655⟩, ⟨13790,18345969⟩, ⟨14851,19162691⟩, ⟨15912,20003640⟩, ⟨16973,20865831⟩, ⟨18034,21746692⟩, ⟨19095,22644003⟩, ⟨20156,23555850⟩, ⟨21216,24479701⟩, ⟨22277,25415871⟩, ⟨23338,26362254⟩, ⟨24399,27317770⟩, ⟨25460,28281478⟩, ⟨26521,29252558⟩, ⟨27581,30229364⟩, ⟨28642,31213106⟩, ⟨29703,32202306⟩, ⟨30764,33196470⟩, ⟨31825,34195160⟩, ⟨32886,35197987⟩, ⟨33947,36204601⟩, ⟨35007,37213740⟩, ⟨36068,38227029⟩, ⟨37129,39243266⟩, ⟨38190,40262228⟩, ⟨39251,41283709⟩, ⟨40312,42307526⟩, ⟨41372,43332544⟩, ⟨42433,44360546⟩, ⟨43494,45390426⟩, ⟨44555,46422060⟩, ⟨45616,47455332⟩, ⟨46677,48490136⟩, ⟨47738,49526376⟩, ⟨48798,50562985⟩, ⟨49859,51601836⟩, ⟨50920,52641877⟩, ⟨51981,53683038⟩, ⟨53042,54725255⟩, ⟨54103,55768469⟩, ⟨55163,56811639⟩, ⟨56224,57856683⟩, ⟨57285,58902569⟩, ⟨58346,59949254⟩, ⟨59407,60996695⟩, ⟨60468,62044855⟩, ⟨61528,63092709⟩, ⟨62589,64142199⟩, ⟨63650,65192307⟩, ⟨64711,66243002⟩, ⟨65772,67294258⟩, ⟨66833,68346048⟩, ⟨67894,69398348⟩, ⟨68954,70450142⟩, ⟨70015,71503394⟩, ⟨71076,72557091⟩, ⟨72137,73611213⟩, ⟨73198,74672153⟩, ⟨74259,75740466⟩, ⟨75319,76807775⟩, ⟨76380,77876094⟩, ⟨77441,78944416⟩, ⟨78502,80012742⟩, ⟨79563,81081070⟩, ⟨80624,82149401⟩, ⟨81685,83217734⟩, ⟨82745,84285063⟩, ⟨83806,85353402⟩, ⟨84867,86421743⟩, ⟨85928,87490086⟩, ⟨86989,88558431⟩, ⟨88050,89626778⟩, ⟨89110,90694121⟩, ⟨90171,91762472⟩, ⟨91232,92830825⟩, ⟨92293,93899180⟩, ⟨93354,94967537⟩, ⟨94415,96035895⟩, ⟨95476,97104255⟩]

theorem card_small6_7_2 : Swell.CardD 7 6 250000 95476 15082 42911 2 1607500 3138 36105050294180879609808 := by
  have hp : Swell.pageMix 7 6 250000 95476 1607500 3138 0 12048732 ns_small6_7_2=true := by decide +kernel
  exact Swell.cardD (cuts:=[4, 30164, 80394, 85823]) hp (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private theorem pass_small6_7_2_0_p0 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 917497 1086860 6 6 :=
  agree (xs:=[⟨205628, 3923, 948072, 57246467592083768802, 30160, 7, 173785770698347705, 310212214759676494⟩, ⟨206299, 3923, 978568, 57726585211707367192, 30160, 7, 175779560462032426, 293322217443048631⟩, ⟨207097, 3923, 1014837, 58300727277245582199, 30160, 7, 178183330536264267, 272680772887812041⟩, ⟨207795, 3923, 1046561, 58805742352137447799, 30160, 7, 180307050695911785, 254110482575802343⟩, ⟨208297, 3923, 1069377, 59170579834708672485, 30160, 7, 181841850780984408, 240446696832129838⟩, ⟨207894, 3799, 1086859, 59398559421802356471, 30160, 7, 269211248625980767, 338020610242827192⟩]) (by decide +kernel)

private theorem pass_small6_7_2_1_p0 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 917497 1086860 5 5 :=
  agree (xs:=[⟨205600, 3923, 946799, 57217570283608930957, 30161, 7, 175851641448271579, 314753803745342875⟩, ⟨206285, 3923, 977932, 57707506436026790229, 30161, 7, 177927702782139004, 297338487505274818⟩, ⟨207055, 3923, 1012928, 58261254073810689703, 30161, 7, 180279176397175970, 277200965361865599⟩, ⟨207777, 3923, 1045743, 58783391593463998323, 30161, 7, 182491482958677132, 257758498972811397⟩, ⟨208319, 3923, 1070376, 59177207296961998844, 30161, 7, 184151133300767867, 242798447428681937⟩, ⟨207894, 3799, 1086859, 59389907192958707879, 30161, 7, 272408196559952547, 342034685795283130⟩]) (by decide +kernel)

private theorem pass_small6_7_2_2_p0 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 917497 1086860 4 4 :=
  agree (xs:=[⟨205600, 3923, 946799, 57208655284701907135, 30162, 7, 177999099118989392, 318597500993055937⟩, ⟨206244, 3923, 976069, 57669080295125441558, 30162, 7, 179991508694883941, 302066514437489152⟩, ⟨207010, 3923, 1010883, 58219641555128201936, 30162, 7, 182363866835624452, 281829058929629077⟩, ⟨207679, 3923, 1041289, 58703076787233385207, 30162, 7, 184430441900563224, 263630759802449606⟩, ⟨208223, 3923, 1066013, 59097963737776299374, 30162, 7, 186101333881330404, 248467117878450287⟩, ⟨207838, 3799, 1084273, 59339640626890875574, 30162, 7, 275578253773540408, 348733523784858246⟩, ⟨207894, 3799, 1086859, 59418861842997613920, 0, 7, 273889832670718758, 343895022407795208⟩]) (by decide +kernel)

private theorem pass_small6_7_2_3_p0 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 917497 1086860 3 3 :=
  agree (xs:=[⟨205600, 3923, 946799, 57199739323481576483, 30163, 7, 180147775088773215, 322443378853141837⟩, ⟨206244, 3923, 976069, 57660049054777237960, 30163, 7, 182180740047908317, 305740540445162358⟩, ⟨206969, 3923, 1009020, 58180937172133711770, 30163, 7, 184458004892363151, 286376287762158620⟩, ⟨207604, 3923, 1037880, 58639493931367833305, 30163, 7, 186437225067871498, 268923805870109474⟩, ⟨208119, 3923, 1061287, 59012991050559852750, 30163, 7, 188025197165652344, 254425468114483008⟩, ⟨207716, 3798, 1078843, 59244754468259306562, 30163, 7, 279688792874327123, 359728670012995741⟩, ⟨207894, 3799, 1086859, 59418861842997613920, 0, 7, 273889832670718758, 343895022407795208⟩]) (by decide +kernel)

private theorem pass_small6_7_2_4_p0 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 917497 1086860 2 2 :=
  agree (xs:=[⟨205600, 3923, 946799, 57190823094220330139, 30164, 7, 182295523335644639, 326287596198073631⟩, ⟨206204, 3923, 974251, 57622368460371752094, 30164, 7, 184240757293748492, 310475447610091648⟩, ⟨206884, 3923, 1005156, 58110577589384476746, 30164, 7, 186410150052225046, 292154732318712845⟩, ⟨207521, 3923, 1034108, 58570181950180852191, 30164, 7, 188416019011190528, 274489215195982514⟩, ⟨208039, 3923, 1057651, 58945535816801840203, 30164, 7, 190022976218017169, 259764418192320032⟩, ⟨208427, 3923, 1075285, 59227630372857471778, 30164, 7, 191209776475702012, 248524422647772465⟩, ⟨207894, 3799, 1086859, 59418861842997613920, 0, 7, 273889832670718758, 343895022407795208⟩]) (by decide +kernel)

private theorem pass_small6_7_2_5_p0 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 917497 1086860 1 1 :=
  agree (xs:=[⟨205573, 3923, 945572, 57162671620340631366, 30164, 7, 184354806357110458, 330836368460849385⟩, ⟨206151, 3923, 971842, 57575411117717550495, 30164, 7, 186254571500042477, 315580656035403697⟩, ⟨206801, 3923, 1001384, 58041730449671409815, 30164, 7, 188362139367781043, 297924373431961485⟩, ⟨207411, 3923, 1029108, 58481431055071468917, 30164, 7, 190305896734899273, 280872233714824901⟩, ⟨207907, 3923, 1051651, 58840434077624663407, 30164, 7, 191857756618469845, 266663867617502519⟩, ⟨208310, 3923, 1069967, 59133093793968171581, 30164, 7, 193096559564542423, 254894029141062528⟩, ⟨208307, 3864, 1086859, 59378938937915284519, 30164, 7, 235053703331197252, 295132527505316093⟩]) (by decide +kernel)

private theorem pass_small6_7_2_6_p0 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 917497 1086860 0 0 :=
  agree (xs:=[⟨205545, 3923, 944299, 57133822606307502983, 30164, 7, 186406038172400349, 335422641937974744⟩, ⟨206098, 3923, 969433, 57528488515351877609, 30164, 7, 188260891561248761, 320710110195852443⟩, ⟨206719, 3923, 997657, 57973668206338306183, 30164, 7, 190309380913865589, 303709942611445447⟩, ⟨207302, 3923, 1024154, 58393506262188790256, 30164, 7, 192191760908807145, 287287620146323766⟩, ⟨207812, 3923, 1047334, 58762275047192320587, 30164, 7, 193802786309106370, 272558825813868956⟩, ⟨208226, 3923, 1066150, 59062650605283311974, 30164, 7, 195083172297534544, 260356972989373189⟩, ⟨208215, 3864, 1082639, 59301782137962505066, 30164, 7, 236963262620261602, 301344802741732595⟩, ⟨207894, 3799, 1086859, 59418861842997613920, 0, 7, 273889832670718758, 343895022407795208⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p0_0 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1086860 1288366 0 6 :=
  agree (xs:=[⟨208199, 3801, 1100611, 59638269767738666445, 0, 7, 273614847945865591, 329195995208306419⟩, ⟨208524, 3803, 1115245, 59872958438756669258, 0, 7, 273421411275309511, 313699711138051467⟩, ⟨208836, 3803, 1129872, 60107675216033059365, 0, 7, 275139840149217420, 300319149098419865⟩, ⟨209167, 3806, 1144451, 60342817035207230673, 0, 7, 273822969650776571, 283653246015612151⟩, ⟨210365, 3934, 1159982, 60657944713748952823, 0, 7, 94742261821156299, 92530413972853547⟩, ⟨210793, 3937, 1178446, 60954298578102463565, 0, 7, 93346087629597898, 84592043217801195⟩, ⟨211239, 3939, 1198012, 61268840328273503050, 0, 7, 93542192412437267, 77787920733477972⟩, ⟨211645, 3939, 1216389, 61564493371576777132, 0, 7, 96411032701837143, 73414921244974613⟩, ⟨212047, 3942, 1233610, 61843755464783344285, 0, 7, 94814524354997949, 65970573365227531⟩, ⟨212395, 3944, 1248693, 62088768564019932301, 0, 7, 94310905658297095, 60193788751246116⟩, ⟨212701, 3946, 1261863, 62303331357419833292, 0, 7, 93505467213158925, 54982045107414078⟩, ⟨212946, 3947, 1272599, 62478378186418333386, 0, 7, 93752972026393631, 51287965619617582⟩, ⟨213154, 3949, 1281322, 62621409170525230790, 0, 7, 92548523952682251, 47549459076091981⟩, ⟨213310, 3949, 1288365, 62736245497124798039, 0, 7, 93352115784303804, 45454244273469245⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p0_1 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1288366 1303070 0 6 :=
  agree (xs:=[⟨213428, 3949, 1293693, 62823326971887012254, 0, 7, 94189544180092021, 43947623128126508⟩, ⟨213524, 3950, 1297687, 62888985175322679856, 0, 7, 93377157978660534, 42145889110096495⟩, ⟨213590, 3950, 1300666, 62937753764199194090, 0, 7, 93845711908431069, 41290910383294828⟩, ⟨213651, 3951, 1303069, 62977567280473739718, 0, 7, 92795069290529039, 39978014909608757⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p0 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1086860 1303070 0 6 :=
  (Coverage.join pass_small6_7_2_7_p0_0 pass_small6_7_2_7_p0_1)

private theorem pass_small6_7_2_7_p1_0 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1303070 1330641 0 6 :=
  agree (xs:=[⟨213688, 3953, 1304064, 62995123082154694833, 0, 7, 91436578215779648, 39045690302394124⟩, ⟨213705, 3953, 1304831, 63007653868239922901, 0, 7, 91495694185405373, 38803229526757974⟩, ⟨212736, 3823, 1305604, 62980401236635999818, 0, 7, 276236915786339870, 116337234407972314⟩, ⟨212762, 3824, 1306463, 62994784224555800789, 0, 7, 275266360112885733, 115026485007651679⟩, ⟨212785, 3824, 1307535, 63012572056045630393, 0, 7, 275403092856721720, 113957400837941977⟩, ⟨212812, 3824, 1308794, 63033458256920673925, 0, 7, 275563621439063997, 112700374533557621⟩, ⟨212844, 3824, 1310286, 63058218046329910081, 0, 7, 275753900175921939, 111208733850854749⟩, ⟨212881, 3824, 1312011, 63086854438417830024, 0, 7, 275973940483692885, 109481467974096838⟩, ⟨212927, 3824, 1314156, 63122501650865623522, 0, 7, 276267900941204296, 107337515681692724⟩, ⟨212978, 3824, 1316534, 63162174887595849498, 0, 7, 276677526294548326, 104986827451977962⟩, ⟨213047, 3825, 1319394, 63209649920205263130, 0, 7, 275839766848463125, 101659513682417752⟩, ⟨213115, 3825, 1322563, 63262402844805813241, 0, 7, 276273381593442497, 98479513535446347⟩, ⟨213205, 3826, 1326400, 63326332952990739102, 0, 7, 275656667001516652, 94224896634437183⟩, ⟨213296, 3826, 1330640, 63396978139507575753, 0, 7, 276221219161262027, 89950182323151757⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p1_1 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1330641 1352396 0 6 :=
  agree (xs:=[⟨213407, 3827, 1335452, 63477261552939859951, 0, 7, 275733580549036457, 84729930296123820⟩, ⟨213517, 3827, 1340577, 63562902272257204329, 0, 7, 276488911418962392, 79556587598498971⟩, ⟨213648, 3828, 1346316, 63658680312597021413, 0, 7, 276040565281416521, 73384349801871938⟩, ⟨213779, 3828, 1352395, 63761079572632237172, 0, 7, 277084715022771024, 67236464719060850⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p1 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1303070 1352396 0 6 :=
  (Coverage.join pass_small6_7_2_7_p1_0 pass_small6_7_2_7_p1_1)

private theorem pass_small6_7_2_7_p2_0 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1352396 1408149 0 6 :=
  agree (xs:=[⟨213926, 3829, 1358897, 63869514062470461469, 0, 7, 276754984369758134, 60292054757585591⟩, ⟨214082, 3830, 1365792, 63985039926487015653, 0, 7, 276496155449771909, 52963172720927607⟩, ⟨214238, 3831, 1372684, 64100639935160338613, 0, 7, 276235891780621536, 45650830473785729⟩, ⟨214404, 3832, 1380037, 64224167325549154803, 0, 7, 276054503473441476, 37877671949143281⟩, ⟨214478, 3832, 1383480, 64282314393752647941, 0, 7, 276648979255627677, 34325732037614997⟩, ⟨214551, 3832, 1386877, 64339713987017991605, 0, 7, 277235667928454296, 30805960735656529⟩, ⟨212393, 3551, 1391981, 64408500514991245045, 0, 10, 299030743888273468, 625467087835734901⟩, ⟨212429, 3551, 1393789, 64436987546176296579, 0, 10, 299222500559244961, 623804445908089322⟩, ⟨212484, 3551, 1396550, 64480523441754658270, 0, 10, 299515531882126994, 621260732146130600⟩, ⟨212566, 3551, 1400667, 64545466835903276154, 0, 10, 299952570915856621, 617456458990520327⟩, ⟨212689, 3551, 1406843, 64642960255275576139, 0, 10, 300608477593913291, 611724445270350032⟩, ⟨212694, 3551, 1407094, 64646925310515675635, 0, 10, 300635149262495741, 611490866038371006⟩, ⟨212702, 3551, 1407496, 64653270178323674333, 0, 10, 300677825357177692, 611116577128042449⟩, ⟨212715, 3551, 1408148, 64663579996345992520, 0, 10, 300747177749342826, 610509520151526594⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p2_1 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1408149 1421706 0 6 :=
  agree (xs:=[⟨212735, 3551, 1409153, 64679445495938400445, 0, 10, 300853882766605501, 609572723947668504⟩, ⟨212766, 3551, 1410709, 64704039886169959884, 0, 10, 301019297141363396, 608121126085696922⟩, ⟨212813, 3551, 1413069, 64741340493402964289, 0, 10, 301270136646599793, 605915633367552092⟩, ⟨212814, 3551, 1413119, 64742134026785693344, 0, 10, 301275474310425066, 605868904760735832⟩, ⟨212816, 3551, 1413220, 64743722261336104669, 0, 10, 301286149719617824, 605774292287131671⟩, ⟨212820, 3551, 1413420, 64746896505765175764, 0, 10, 301307500864111812, 605587342110740840⟩, ⟨212826, 3551, 1413722, 64751660356139923676, 0, 10, 301339528395897091, 605304558359086315⟩, ⟨212836, 3551, 1414224, 64759599067395930674, 0, 10, 301392909787981214, 604834625443127736⟩, ⟨212852, 3551, 1415027, 64772302057590042943, 0, 10, 301478325659458120, 604082548844019273⟩, ⟨212876, 3551, 1416232, 64791282302591806201, 0, 10, 211393967733147275, 422605688164400586⟩, ⟨212912, 3551, 1418040, 64819254391170675281, 0, 10, 211588768266046028, 421535799339353951⟩, ⟨212927, 3551, 1418793, 64830911527396924726, 0, 10, 211669951982391903, 421089521899297179⟩, ⟨212950, 3551, 1419948, 64848788831644210383, 0, 10, 211794452903976079, 420404038966264102⟩, ⟨212985, 3551, 1421705, 64875999217550060506, 0, 10, 211983955472002904, 419359388291437202⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p2_2 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1421706 1449773 0 6 :=
  agree (xs:=[⟨213026, 3551, 1423764, 64907884534345406813, 0, 10, 212206012711346328, 418131911261717677⟩, ⟨213088, 3551, 1426877, 64956120631026256820, 0, 10, 212541946974705986, 416269869956636898⟩, ⟨213119, 3551, 1428433, 64980247198533168675, 0, 10, 212709977472222942, 415336386790884045⟩, ⟨213166, 3551, 1430793, 65016838269240389024, 0, 10, 212964813944197051, 413916723897485129⟩, ⟨213200, 3551, 1432500, 65043316740772677390, 0, 10, 213149224236141625, 412887180983609391⟩, ⟨213251, 3551, 1435061, 65083048274304070059, 0, 10, 213425934886318272, 411338139955212553⟩, ⟨213276, 3551, 1436316, 65102530078615464117, 0, 10, 213561619082924390, 410577231072136185⟩, ⟨213314, 3551, 1438224, 65132150157666009110, 0, 10, 213767911616573840, 409417935887654220⟩, ⟨213342, 3551, 1439630, 65153981285578996197, 0, 10, 213919957201062695, 408561788376284992⟩, ⟨213385, 3551, 1441789, 65187516936463232875, 0, 10, 214153522765538146, 407244117226541875⟩, ⟨213405, 3551, 1442793, 65203118661881366072, 0, 10, 214262185551749511, 406630140587543233⟩, ⟨213436, 3551, 1444349, 65227306066324671145, 0, 10, 214430647542841910, 405677061064280437⟩, ⟨213479, 3551, 1446508, 65260866740424562170, 0, 10, 214664390391663492, 404351313300849720⟩, ⟨213544, 3551, 1449772, 65311620046101518250, 0, 10, 215017876450754885, 402339930696018935⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p2_3 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1449773 1450676 0 6 :=
  agree (xs:=[⟨213562, 3551, 1450675, 65325678712770325948, 0, 10, 215115797626136935, 401782156821867141⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p2 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1352396 1450676 0 6 :=
  (Coverage.join pass_small6_7_2_7_p2_0 (Coverage.join pass_small6_7_2_7_p2_1 (Coverage.join pass_small6_7_2_7_p2_2 pass_small6_7_2_7_p2_3)))

private theorem pass_small6_7_2_7_p3_0 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1450676 1540864 0 6 :=
  agree (xs:=[⟨214828, 3690, 1455436, 65428022083154786222, 0, 10, 112399572172349169, 207892729813922399⟩, ⟨214937, 3690, 1460702, 65511037198706020749, 0, 10, 112930837644253964, 206606774473125637⟩, ⟨215061, 3690, 1466694, 65605562207761112003, 0, 10, 113535898504936599, 205118566634895222⟩, ⟨215192, 3690, 1473024, 65705521733804815855, 0, 10, 114175907590590098, 203517823562069073⟩, ⟨215332, 3690, 1479788, 65812460234671068937, 0, 10, 114860784439481614, 201774903866149597⟩, ⟨215480, 3690, 1486939, 65925635444605841147, 0, 10, 115585803794375139, 199895485226436390⟩, ⟨215628, 3690, 1494091, 66038940313236706770, 0, 10, 116311855634932370, 197977824859137452⟩, ⟨215777, 3690, 1501290, 66153140693084452069, 0, 10, 117043853733772804, 196009521349110397⟩, ⟨215925, 3690, 1508441, 66266704410203188369, 0, 10, 117771969916983638, 194016183946835079⟩, ⟨216073, 3690, 1515592, 66380397328359503764, 0, 10, 118501110524857619, 191984781807434389⟩, ⟨216212, 3690, 1522309, 66487294527556752528, 0, 10, 119186841558426493, 190041778445430365⟩, ⟨216351, 3690, 1529025, 66594305228479231058, 0, 10, 119873470614245029, 188065499824714427⟩, ⟨216482, 3690, 1535355, 66695261584276413399, 0, 10, 120521400743974795, 186171781524140966⟩, ⟨216596, 3690, 1540863, 66783198837741819493, 0, 10, 121085893183465853, 184499585724506184⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p3_1 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1540864 1558509 0 6 :=
  agree (xs:=[⟨216703, 3690, 1546033, 66865806255756362124, 0, 10, 121616268043242446, 182909208126055946⟩, ⟨216797, 3690, 1550575, 66938433025983169652, 0, 10, 122082638394654699, 181495375642877329⟩, ⟨216885, 3690, 1554827, 67006471224386189682, 0, 10, 122519606903112279, 180157719856727527⟩, ⟨216962, 3690, 1558508, 67066023584619543474, 0, 10, 122902244298634274, 178994584052270450⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p3 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1450676 1558509 0 6 :=
  (Coverage.join pass_small6_7_2_7_p3_0 pass_small6_7_2_7_p3_1)

private theorem pass_small6_7_2_7_p4_0 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1558509 1705200 0 6 :=
  agree (xs:=[⟨217501, 3741, 1562351, 67144814514693316531, 0, 9, 85103910252735310, 37593642056871399⟩, ⟨217493, 3732, 1565849, 67197951338870773102, 0, 9, 92196076581453857, 39496275314994238⟩, ⟨217600, 3732, 1570961, 67280252294724445642, 0, 9, 92710862429676045, 37908876926325018⟩, ⟨217742, 3733, 1577310, 67382931145892146811, 0, 9, 92601200532761188, 35621280905623009⟩, ⟨217909, 3734, 1584849, 67504945925002380274, 0, 9, 92611738147689770, 32961913226766980⟩, ⟨218115, 3736, 1593807, 67650452732573858144, 0, 9, 92015152556487103, 29605232284819762⟩, ⟨218339, 3736, 1604497, 67823459187504469171, 0, 10, 93095858481327407, 119252433740441510⟩, ⟨218609, 3738, 1616492, 68018782644373044141, 0, 9, 92807176089956356, 21828860715311161⟩, ⟨218910, 3740, 1629952, 68238371302250015776, 0, 9, 92667229415819234, 17037868970427152⟩, ⟨218632, 3679, 1644281, 68443304050940080187, 0, 10, 140077334820873796, 158175323914838085⟩, ⟨218946, 3679, 1659498, 68690369645120164701, 0, 10, 141678534382832424, 151759207689521077⟩, ⟨219260, 3679, 1674716, 68938018125128837413, 0, 10, 143283817814983609, 145160788603468768⟩, ⟨219575, 3679, 1689982, 69182877427186516549, 0, 10, 52675948840221003, 50298393654225920⟩, ⟨219889, 3679, 1705199, 69426339460856143682, 0, 10, 54305306666941768, 48701881679018688⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p4_1 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1705200 1758713 0 6 :=
  agree (xs:=[⟨220183, 3679, 1719447, 69654823553696255398, 0, 10, 55836227368879823, 47040036414089211⟩, ⟨220460, 3679, 1732871, 69870564201797430108, 0, 10, 57283329842737310, 45325775627022175⟩, ⟨220719, 3679, 1745423, 70072696681627700593, 0, 10, 58640502776823550, 43591817537774589⟩, ⟨220579, 3638, 1758712, 70262015568352893864, 0, 10, 91629594814449938, 63470020620717806⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p4 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1558509 1758713 0 6 :=
  (Coverage.join pass_small6_7_2_7_p4_0 pass_small6_7_2_7_p4_1)

private theorem pass_small6_7_2_7_p5_0 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1758713 2046780 0 6 :=
  agree (xs:=[⟨220902, 3638, 1774590, 70517102139063316843, 0, 11, 93385092146166639, 152414798372471253⟩, ⟨221317, 3643, 1792401, 70808244244823294568, 0, 10, 91512715973767900, 51628456510576080⟩, ⟨221704, 3643, 1811341, 71115241458943898908, 0, 11, 93624083977546247, 139679330335107439⟩, ⟨222146, 3646, 1831427, 71443995225442814785, 0, 11, 93553537392658516, 132405820700026049⟩, ⟨222615, 3649, 1852799, 71794960632699081664, 0, 11, 93630733960604793, 124881577267654034⟩, ⟨223096, 3653, 1874196, 72148472061976768216, 0, 11, 92939736042695655, 116373919823175457⟩, ⟨223539, 3656, 1894223, 72480024149959235385, 0, 11, 92872045426905348, 109194021153463866⟩, ⟨222869, 3560, 1913008, 72706915357847559278, 0, 11, 169524872489014474, 187170348527891003⟩, ⟨223221, 3560, 1930637, 72995686446261925000, 0, 11, 171602255502415378, 177923830596206673⟩, ⟨223460, 3546, 1950461, 73304934255317336127, 0, 11, 94308981772919918, 90651299668102425⟩, ⟨223937, 3549, 1972736, 73666695738698272377, 0, 11, 94856004049036674, 83116965645110405⟩, ⟨224455, 3553, 1996457, 74054196281365617292, 0, 11, 94173416588849274, 73997247781325387⟩, ⟨225003, 3557, 2021628, 74466959201196902343, 0, 11, 93857474694003865, 64736824033442836⟩, ⟨225540, 3560, 2046779, 74880501123462523828, 0, 11, 95155280903119012, 56502440910715493⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p5_1 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 2046780 2140983 0 6 :=
  agree (xs:=[⟨226059, 3564, 2070393, 75271346558502928662, 0, 11, 94501269769584488, 47601395289324889⟩, ⟨226579, 3568, 2094004, 75663754906568349263, 0, 11, 93862934541035492, 38825734878626413⟩, ⟨225699, 3459, 2116101, 75961131715452004539, 0, 11, 273493780025942254, 90075044578932862⟩, ⟨226231, 3463, 2140982, 76382202585486006781, 0, 11, 273451509509437774, 64106887696884185⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p5 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 1758713 2140983 0 6 :=
  (Coverage.join pass_small6_7_2_7_p5_0 pass_small6_7_2_7_p5_1)

private theorem pass_small6_7_2_7_p6_0 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 2140983 2251766 0 6 :=
  agree (xs:=[⟨226745, 3463, 2167457, 76832293553377838742, 0, 11, 279870070684011195, 37346400995626051⟩, ⟨227393, 3472, 2188157, 77294990045044503040, 0, 11, 273004607208493044, 14872660810640293⟩, ⟨227404, 3472, 2195558, 77311729835113080548, 0, 11, 273112823414592584, 7167878055924976⟩, ⟨227621, 3472, 2206701, 77497554369336137746, 0, 0, 0, 0⟩, ⟨227947, 3472, 2223442, 77767946695187755396, 0, 0, 0, 0⟩, ⟨227951, 3472, 2223647, 77771266976890612516, 0, 0, 0, 0⟩, ⟨228021, 3477, 2223972, 77777004167934621753, 0, 0, 0, 0⟩, ⟨228031, 3477, 2224485, 77785239547536685652, 0, 0, 0, 0⟩, ⟨228047, 3477, 2225305, 77798416949037646152, 0, 0, 0, 0⟩, ⟨228071, 3477, 2226536, 77818184883576136122, 0, 0, 0, 0⟩, ⟨228108, 3477, 2228433, 77848664755880948581, 0, 0, 0, 0⟩, ⟨228164, 3477, 2231305, 77894806387536958849, 0, 0, 0, 0⟩, ⟨228552, 3477, 2251201, 78216749649365901676, 0, 0, 0, 0⟩, ⟨228563, 3477, 2251765, 78225903737857360450, 0, 0, 0, 0⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p6_1 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 2251766 2318473 0 6 :=
  agree (xs:=[⟨228632, 3481, 2252658, 78241249200758586244, 0, 0, 0, 0⟩, ⟨228659, 3481, 2254041, 78263543456550554892, 0, 0, 0, 0⟩, ⟨228700, 3481, 2256141, 78297402984613117221, 0, 0, 0, 0⟩, ⟨228762, 3481, 2259316, 78348617303724874743, 0, 0, 0, 0⟩, ⟨229118, 3481, 2277550, 78644996883873610966, 0, 0, 0, 0⟩, ⟨229129, 3481, 2278113, 78654172891515828718, 0, 0, 0, 0⟩, ⟨224672, 3138, 2278983, 78655841306791824031, 0, 0, 0, 0⟩, ⟨224695, 3138, 2280289, 78675029193614987026, 0, 0, 0, 0⟩, ⟨224730, 3138, 2282278, 78704232073769652763, 0, 0, 0, 0⟩, ⟨225203, 3138, 2309152, 79099351425722316502, 0, 0, 0, 0⟩, ⟨225214, 3138, 2309777, 79108550492463817078, 0, 0, 0, 0⟩, ⟨225358, 3138, 2317958, 79229017483277533114, 0, 0, 0, 0⟩, ⟨225370, 3138, 2318589, 79239059990236285243, 0, 0, 0, 0⟩]) (by decide +kernel)

private theorem pass_small6_7_2_7_p6 : Coverage 7 6 250000 95476 15082 42911 2 2 1607500 3138 36105050294180879609808 2140983 2318473 0 6 :=
  (Coverage.join pass_small6_7_2_7_p6_0 pass_small6_7_2_7_p6_1)

theorem plan_small6_7_2 : PlanD 7 6 2 :=
  ⟨250000,95476,15082,42911,1607500,3138,36105050294180879609808,card_small6_7_2,(Coverage.join (Coverage.stack (Coverage.stack pass_small6_7_2_6_p0 (Coverage.stack pass_small6_7_2_5_p0 pass_small6_7_2_4_p0)) (Coverage.stack (Coverage.stack pass_small6_7_2_3_p0 pass_small6_7_2_2_p0) (Coverage.stack pass_small6_7_2_1_p0 pass_small6_7_2_0_p0))) (Coverage.join (Coverage.join pass_small6_7_2_7_p0 (Coverage.join pass_small6_7_2_7_p1 pass_small6_7_2_7_p2)) (Coverage.join (Coverage.join pass_small6_7_2_7_p3 pass_small6_7_2_7_p4) (Coverage.join pass_small6_7_2_7_p5 pass_small6_7_2_7_p6))))⟩

private def ns_small6_7_3 : List Node := [⟨1,11654319⟩, ⟨171,11799567⟩, ⟨342,11799567⟩, ⟨513,11801049⟩, ⟨684,11805662⟩, ⟨855,11812848⟩, ⟨1026,11822600⟩, ⟨2053,11934582⟩, ⟨3080,12135751⟩, ⟨4106,12421251⟩, ⟨5133,12785877⟩, ⟨6160,13222836⟩, ⟨7186,13724683⟩, ⟨8213,14285479⟩, ⟨9240,14898121⟩, ⟨10266,15555766⟩, ⟨11293,16254086⟩, ⟨12320,16987451⟩, ⟨13346,17750691⟩, ⟨14373,18541444⟩, ⟨15400,19355639⟩, ⟨16426,20189565⟩, ⟨17453,21042358⟩, ⟨18480,21911066⟩, ⟨19506,22792971⟩, ⟨20533,23688193⟩, ⟨21560,24594493⟩, ⟨22586,25509775⟩, ⟨23613,26434779⟩, ⟨24640,27367709⟩, ⟨25666,28306850⟩, ⟨26693,29253336⟩, ⟨27720,30205642⟩, ⟨28746,31162292⟩, ⟨29773,32124674⟩, ⟨30800,33091433⟩, ⟨31826,34061246⟩, ⟨32853,35035666⟩, ⟨33880,36013450⟩, ⟨34906,36993371⟩, ⟨35933,37977098⟩, ⟨36960,38963459⟩, ⟨37986,39951294⟩, ⟨39013,40942349⟩, ⟨40040,41935502⟩, ⟨41066,42929636⟩, ⟨42093,43926556⟩, ⟨43120,44925170⟩, ⟨44146,45924395⟩, ⟨45173,46926074⟩, ⟨46200,47929142⟩, ⟨47226,48932535⟩, ⟨48253,49938128⟩, ⟨49280,50944871⟩, ⟨50306,51951717⟩, ⟨51333,52960564⟩, ⟨52360,53970375⟩, ⟨53386,54980112⟩, ⟨54413,55991693⟩, ⟨55440,57004089⟩, ⟨56466,58016269⟩, ⟨57493,59030168⟩, ⟨58520,60044762⟩, ⟨59546,61059026⟩, ⟨60573,62074907⟩, ⟨61600,63091384⟩, ⟨62626,64107439⟩, ⟨63653,65125026⟩, ⟨64680,66143129⟩, ⟨65706,67160734⟩, ⟨66733,68179801⟩, ⟨67760,69199318⟩, ⟨68786,70218272⟩, ⟨69813,71250652⟩, ⟨70840,72284722⟩, ⟨71866,73317790⟩, ⟨72893,74351868⟩, ⟨73920,75385948⟩, ⟨74946,76419026⟩, ⟨75973,77453113⟩, ⟨77000,78487203⟩, ⟨78026,79520289⟩, ⟨79053,80554384⟩, ⟨80080,81588482⟩, ⟨81106,82621575⟩, ⟨82133,83655678⟩, ⟨83160,84689783⟩, ⟨84186,85722883⟩, ⟨85213,86756992⟩, ⟨86240,87791103⟩, ⟨87266,88824210⟩, ⟨88293,89858325⟩, ⟨89320,90892441⟩, ⟨90346,91925553⟩, ⟨91373,92959673⟩, ⟨92400,93993795⟩]

theorem card_small6_7_3 : Swell.CardD 7 6 240000 92400 14322 39270 3 1560000 2976 32555699928904874652313 := by
  have hp : Swell.pageMix 7 6 240000 92400 1560000 2976 0 11653827 ns_small6_7_3=true := by decide +kernel
  exact Swell.cardD (cuts:=[6, 42966, 78541]) hp (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)

private theorem pass_small6_7_3_0_p0 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 917497 1069316 6 6 :=
  agree (xs:=[⟨196958, 3705, 943067, 49524736962468732449, 28640, 7, 143984568612355377, 259765311794123610⟩, ⟨197350, 3704, 962204, 49781109711838886935, 28640, 7, 145651509392562815, 252139840184645807⟩, ⟨197798, 3704, 983769, 50071226615599437144, 28640, 7, 146839998089116351, 242117615715199982⟩, ⟨198357, 3704, 1010677, 50434661523357184646, 28640, 7, 148331203239270908, 229350808249551536⟩, ⟨198952, 3704, 1039318, 50823248725719401868, 28640, 7, 149907644529809087, 215409892283038045⟩, ⟨199435, 3704, 1062567, 51139999711872709943, 28640, 7, 151158015641260342, 203800727425504356⟩, ⟨199576, 3704, 1069315, 51232664765723023727, 28640, 7, 151516594683614887, 200383910093143954⟩]) (by decide +kernel)

private theorem pass_small6_7_3_1_p0 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 917497 1069316 5 5 :=
  agree (xs:=[⟨196958, 3705, 943067, 49517001761483805309, 28641, 7, 145770024877827550, 262986487562922987⟩, ⟨197350, 3704, 962204, 49773314249661711648, 28641, 7, 147449076918603535, 255251640334381566⟩, ⟨197872, 3704, 987331, 50111371550860470352, 28641, 7, 148845707385515056, 243402227834646860⟩, ⟨198492, 3704, 1017175, 50514700996634446310, 28641, 7, 150504681122896539, 228980760486320303⟩, ⟨199074, 3704, 1045190, 50895084272646672042, 28641, 7, 152039262056151764, 215067256922202959⟩, ⟨199544, 3704, 1067814, 51203508454638689468, 28641, 7, 153248541335901030, 203551926059074598⟩, ⟨199576, 3704, 1069315, 51224524696312540338, 28641, 7, 153329864803288054, 202781998285357432⟩]) (by decide +kernel)

private theorem pass_small6_7_3_2_p0 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 917497 1069316 4 4 :=
  agree (xs:=[⟨196978, 3704, 944297, 49525507083567290730, 28642, 7, 148241318125214398, 266749435163600000⟩, ⟨197395, 3704, 964370, 49794599074857054052, 28642, 7, 149368907575088871, 257340911642390584⟩, ⟨197969, 3704, 992000, 50166453286656249406, 28642, 7, 150916274637580942, 244100211883476810⟩, ⟨198615, 3704, 1023096, 50586958946785533108, 28642, 7, 152646402505600536, 228791420015241648⟩, ⟨199180, 3704, 1050293, 50956468595838507714, 28642, 7, 154127816106979650, 215021308944442172⟩, ⟨199576, 3704, 1069315, 51216383543214865033, 28642, 7, 155143283346576899, 205180282770950667⟩]) (by decide +kernel)

private theorem pass_small6_7_3_3_p0 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 917497 1069316 3 3 :=
  agree (xs:=[⟨196978, 3704, 944297, 49517767363851828392, 28643, 7, 150027070176028654, 269962765677125169⟩, ⟨197430, 3704, 966055, 49809416325600620155, 28643, 7, 151262941461641715, 259631774038723569⟩, ⟨198052, 3704, 995995, 50212458639386241855, 28643, 7, 152950280136874950, 245059204523349703⟩, ⟨198674, 3704, 1025936, 50617469837439187092, 28643, 7, 154615938457091257, 230068355995016428⟩, ⟨199256, 3704, 1053951, 50998203838097236370, 28643, 7, 156137874414578581, 215646736607247345⟩, ⟨198874, 3592, 1069315, 51166785992915105383, 28638, 7, 227033562118426845, 300256701219175420⟩]) (by decide +kernel)

private theorem pass_small6_7_3_4_p0 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 917497 1069316 2 2 :=
  agree (xs:=[⟨196978, 3704, 944297, 49510026592117490479, 28644, 7, 151813006133492336, 273176427117246766⟩, ⟨197465, 3704, 967739, 49824227718519397597, 28644, 7, 153160015392199610, 261904070357571192⟩, ⟨198074, 3704, 997054, 50218842625764328084, 28644, 7, 154821482042530255, 247431829622963468⟩, ⟨198720, 3704, 1028150, 50639492020908362469, 28644, 7, 156551517453761324, 231626302160438736⟩, ⟨199286, 3704, 1055395, 51009778675771871326, 28644, 7, 158029012495097011, 217388153933980668⟩, ⟨199576, 3704, 1069315, 51200099889193655438, 28644, 7, 158770731772848448, 209977660251848607⟩]) (by decide +kernel)

private theorem pass_small6_7_3_5_p0 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 917497 1069316 1 1 :=
  agree (xs:=[⟨196978, 3704, 944297, 49502290113672703582, 28644, 7, 153599230712803772, 276390607911323373⟩, ⟨197500, 3704, 969424, 49839039551019625540, 28644, 7, 155058072970960646, 264153077482290448⟩, ⟨198119, 3704, 999220, 50240166516365078723, 28644, 7, 156755390807870865, 249227341893193307⟩, ⟨198816, 3704, 1032771, 50694164942360155712, 28644, 7, 158619327200699875, 231889640273133150⟩, ⟨199426, 3704, 1062134, 51093503092616636092, 28644, 7, 160203048995844440, 216260426919011931⟩, ⟨199576, 3704, 1069315, 51191962355635686462, 28644, 7, 160585408823706245, 212377609140394370⟩]) (by decide +kernel)

private theorem pass_small6_7_3_6_p0 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 917497 1069316 0 0 :=
  agree (xs:=[⟨196978, 3704, 944297, 49494554592942784649, 28644, 7, 155384257290510227, 279602632988927035⟩, ⟨197500, 3704, 969424, 49831224392077597838, 28644, 7, 156859177342389010, 267221394103694034⟩, ⟨198119, 3704, 999220, 50232257084915173897, 28644, 7, 158568016510945847, 252109258001446059⟩, ⟨198855, 3704, 1034648, 50711616673478547540, 28644, 7, 160535579016045988, 233541592950444282⟩, ⟨199486, 3704, 1065022, 51124760279496525831, 28644, 7, 162169327379979749, 217128140263118027⟩, ⟨199576, 3704, 1069315, 51183825404548086445, 28644, 7, 162398401593986960, 214775330532153828⟩]) (by decide +kernel)

private theorem pass_small6_7_3_7_p0_0 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 1069316 1283737 0 6 :=
  agree (xs:=[⟨199063, 3588, 1079953, 51349965077314499038, 0, 7, 229029359408778885, 293602002400964243⟩, ⟨199304, 3588, 1091929, 51512672605279269880, 0, 7, 230031142648472194, 284377298797946637⟩, ⟨199574, 3588, 1105346, 51695582229362866125, 0, 7, 231447647577533599, 274282555375810958⟩, ⟨199882, 3591, 1119675, 51891850638839434539, 0, 7, 230099060673733899, 260106982225449524⟩, ⟨200170, 3591, 1133975, 52087767157027714356, 0, 7, 231609083597704461, 249179616760803935⟩, ⟨200885, 3652, 1149157, 52323175262323886865, 0, 7, 193294823798352704, 196764108412806017⟩, ⟨201650, 3713, 1166241, 52584971926202132854, 0, 7, 80299870107255455, 76507938603739390⟩, ⟨202050, 3713, 1185449, 52846960477773646632, 0, 7, 82785645317573505, 72810402021346262⟩, ⟨202489, 3715, 1205854, 53127187196988006048, 0, 7, 82855971746094615, 66422836968937971⟩, ⟨202936, 3718, 1226279, 53409079848305890859, 0, 7, 81635229480651627, 59083584532453885⟩, ⟨203309, 3718, 1244166, 53655815515116179990, 0, 7, 83963351059879486, 55039452538031352⟩, ⟨203650, 3720, 1259816, 53873067795240961548, 0, 7, 83412133352807035, 49698414262294505⟩, ⟨203950, 3722, 1273485, 54063379696458409702, 0, 7, 82599764109439962, 44907382891241046⟩, ⟨204164, 3722, 1283736, 54205939038437190129, 0, 7, 83938751029547764, 42352976221764689⟩]) (by decide +kernel)

private theorem pass_small6_7_3_7_p0_1 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 1283737 1308073 0 6 :=
  agree (xs:=[⟨204339, 3722, 1292119, 54322729646740203141, 0, 7, 85035430860739293, 40187013332536349⟩, ⟨204488, 3723, 1298895, 54417555602385872812, 0, 7, 84620899503412952, 37803795477844979⟩, ⟨204647, 3730, 1303970, 54490833491895601938, 0, 7, 76947775705477944, 32886203761821468⟩, ⟨204733, 3730, 1308072, 54548113508577113052, 0, 7, 77209776195732330, 31790008483544057⟩]) (by decide +kernel)

private theorem pass_small6_7_3_7_p0 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 1069316 1308073 0 6 :=
  (Coverage.join pass_small6_7_3_7_p0_0 pass_small6_7_3_7_p0_1)

private theorem pass_small6_7_3_7_p1_0 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 1308073 1417676 0 6 :=
  agree (xs:=[⟨203897, 3609, 1312209, 54574708504854123518, 0, 7, 233657841033383340, 92517787650078165⟩, ⟨203992, 3609, 1316902, 54641436662136300500, 0, 7, 234328913287430187, 88588457574605870⟩, ⟨204111, 3610, 1322402, 54719297229554242879, 0, 7, 233811336094559165, 83487229552441086⟩, ⟨204237, 3610, 1328625, 54807952606396015972, 0, 7, 234701539599630941, 78233548094769864⟩, ⟨204386, 3611, 1335601, 54907035191160955338, 0, 7, 234394232759907437, 71893571033708028⟩, ⟨204570, 3613, 1343915, 55024927756138881754, 0, 7, 232970630923347591, 64068167701320843⟩, ⟨204749, 3613, 1352749, 55151283147906490399, 0, 7, 234234387950612300, 56522234644286660⟩, ⟨204947, 3614, 1362130, 55285243233026482137, 0, 7, 234268026306024427, 48146912327817428⟩, ⟨205157, 3615, 1372097, 55427848132355875432, 0, 7, 234362762208086935, 39255655387095982⟩, ⟨205371, 3618, 1381467, 55561113328770157770, 0, 7, 231748605710116181, 30534229631888209⟩, ⟨202407, 3227, 1390768, 55667651979617800543, 0, 10, 336462426284767248, 705317883554698969⟩, ⟨202577, 3227, 1400161, 55792473083693141538, 0, 10, 337343907245594097, 695078188523424058⟩, ⟨202746, 3227, 1409498, 55916733211772462133, 0, 10, 338220765778872202, 684838217133950230⟩, ⟨202894, 3227, 1417675, 56025222135023665568, 0, 11, 264617379452234597, 792167391018196026⟩]) (by decide +kernel)

private theorem pass_small6_7_3_7_p1_1 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 1417676 1444623 0 6 :=
  agree (xs:=[⟨203033, 3227, 1425354, 56125500589070062269, 0, 11, 265351501259470716, 786592124956949393⟩, ⟨203154, 3227, 1432039, 56212889921547544444, 0, 11, 265991113536301357, 781705047139179340⟩, ⟨203268, 3227, 1438338, 56295306310357802116, 0, 11, 266594195982636445, 777071476556139021⟩, ⟨203382, 3227, 1444622, 56377786858448867558, 0, 11, 267197735484090694, 772425533728071874⟩]) (by decide +kernel)

private theorem pass_small6_7_3_7_p1 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 1308073 1444623 0 6 :=
  (Coverage.join pass_small6_7_3_7_p1_0 pass_small6_7_3_7_p1_1)

private theorem pass_small6_7_3_7_p2_0 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 1444623 1525590 0 6 :=
  agree (xs:=[⟨205512, 3433, 1463929, 56694546977310093358, 0, 10, 130936358219025023, 237936013347648067⟩, ⟨205613, 3433, 1471005, 56765761931510537536, 0, 10, 131392003641988280, 235217369068699027⟩, ⟨205818, 3433, 1481652, 56908628932690104219, 0, 10, 132318081499132960, 231501119746877056⟩, ⟨205829, 3433, 1482223, 56916301535589239819, 0, 10, 132367820797669532, 231299820101201172⟩, ⟨205846, 3433, 1483106, 56928160816466402930, 0, 10, 132444700079975588, 230988035355239407⟩, ⟨205872, 3433, 1484456, 56946301464813973391, 0, 10, 132562302359303183, 230510462886276414⟩, ⟨205911, 3433, 1486482, 56973520113865078617, 0, 10, 132738756074214573, 229791413770871978⟩, ⟨205970, 3433, 1489546, 57014712906537397565, 0, 10, 133005813443560058, 228699128715735660⟩, ⟨206059, 3433, 1494168, 57076888460910860481, 0, 10, 133408923176673137, 227040059132066650⟩, ⟨206193, 3433, 1501128, 57170586138021480491, 0, 10, 134016441526139064, 224515779721330216⟩, ⟨206304, 3433, 1506892, 57248277588493309573, 0, 10, 134520218398777270, 222401930597178903⟩, ⟨206471, 3433, 1515565, 57365296544904374039, 0, 10, 135279060165425473, 219180831699375136⟩, ⟨206548, 3433, 1519564, 57419304557253009378, 0, 10, 135629310772700514, 217679290471642636⟩, ⟨206664, 3433, 1525589, 57500730855496363012, 0, 10, 136157394479863871, 215397461997115885⟩]) (by decide +kernel)

private theorem pass_small6_7_3_7_p2_1 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 1525590 1603880 0 6 :=
  agree (xs:=[⟨206792, 3433, 1532236, 57590668201904013979, 0, 10, 136740709524475902, 212853013790659285⟩, ⟨206984, 3433, 1542208, 57725748690189799060, 0, 10, 137616858891725470, 208981875948987676⟩, ⟨207022, 3433, 1544181, 57752507746979777357, 0, 10, 137790429957080114, 208208391500812054⟩, ⟨207079, 3433, 1547142, 57792662425833287207, 0, 10, 138050889254260937, 207042630051007064⟩, ⟨207165, 3433, 1551608, 57853280659882932811, 0, 10, 138444095493946913, 205273749165192603⟩, ⟨207222, 3433, 1554568, 57893480883972080507, 0, 10, 138704862569804364, 204094207075501854⟩, ⟨207308, 3433, 1559035, 57954169154450592940, 0, 10, 139098531544200678, 202303188468972802⟩, ⟨207410, 3433, 1564332, 58026201883410098974, 0, 10, 139565799882908198, 200162648222266891⟩, ⟨208457, 3526, 1574779, 58199279518184417132, 0, 9, 77546901627478153, 30578997681175400⟩, ⟨208468, 3526, 1575335, 58206923997261220160, 0, 9, 77593507736567102, 30432802192440592⟩, ⟨208734, 3528, 1587859, 58379911633436477193, 0, 9, 77288736398426520, 26620778267480197⟩, ⟨208744, 3528, 1588364, 58386872554380349565, 0, 9, 77331130699280634, 26486407855856365⟩, ⟨209040, 3528, 1603323, 58593166235352746312, 0, 10, 78587756431258301, 101020030488577045⟩, ⟨209051, 3528, 1603879, 58600841796521279091, 0, 10, 78634520447789989, 100913361345074726⟩]) (by decide +kernel)

private theorem pass_small6_7_3_7_p2_2 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 1603880 1684647 0 6 :=
  agree (xs:=[⟨209451, 3533, 1621729, 58849611720023225572, 0, 9, 76741438425968453, 16516985692716850⟩, ⟨209462, 3533, 1622284, 58857301758927906508, 0, 9, 76788147666824553, 16364466314524919⟩, ⟨209839, 3533, 1639533, 59120728460329058260, 0, 10, 78391751208254938, 89939809742530683⟩, ⟨209849, 3533, 1641814, 59128271728296382285, 0, 10, 78434359414293852, 89306211845315662⟩, ⟨209936, 3535, 1645247, 59176826463694674789, 0, 9, 77363001181121263, 9710215865564090⟩, ⟨210270, 3535, 1656870, 59409806955448721608, 0, 10, 78786570720094002, 85182209090316476⟩, ⟨210280, 3535, 1662597, 59418408411598835731, 0, 10, 78829255594768271, 83506194270707567⟩, ⟨210480, 3538, 1671226, 59540169685636751028, 0, 9, 77514235503777160, 2047380701553928⟩, ⟨210271, 3490, 1684178, 59696727271784191101, 0, 10, 33924464709259033, 33144371808916421⟩, ⟨210747, 3538, 1684646, 59726321446098455976, 0, 10, 792651349304488, 773009232128119⟩]) (by decide +kernel)

private theorem pass_small6_7_3_7_p2 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 1444623 1684647 0 6 :=
  (Coverage.join pass_small6_7_3_7_p2_0 (Coverage.join pass_small6_7_3_7_p2_1 pass_small6_7_3_7_p2_2))

private theorem pass_small6_7_3_7_p3_0 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 1684647 2045308 0 6 :=
  agree (xs:=[⟨209592, 3376, 1706769, 59948068602833957548, 0, 11, 114819731542520955, 217104269080924298⟩, ⟨209983, 3376, 1727418, 60227988555305602861, 0, 11, 116764461803110042, 211583918173650101⟩, ⟨210351, 3376, 1746853, 60492249669655589911, 0, 11, 118601546953330154, 206119864535266564⟩, ⟨211382, 3439, 1767446, 60809723811385324857, 0, 10, 76789325182086454, 50632023922246091⟩, ⟨211830, 3439, 1790673, 61129495553472530160, 0, 11, 78937654457200854, 123992016935612906⟩, ⟨212365, 3442, 1816784, 61492276479325102209, 0, 11, 79273119449412691, 116622908051085670⟩, ⟨212942, 3446, 1844474, 61879352758174453227, 0, 11, 79062729509160236, 107962077735965861⟩, ⟨213521, 3450, 1872203, 62268887433220472406, 0, 11, 78859455550465306, 99342927183944360⟩, ⟨214058, 3450, 1899955, 62657613251949101445, 0, 11, 81464672572347441, 94000543799214824⟩, ⟨214074, 3406, 1925940, 62988043703351905325, 0, 11, 114786092027233436, 121071338170417749⟩, ⟨213977, 3353, 1951963, 63306340455743834542, 0, 11, 78044666888759947, 74570609813545790⟩, ⟨214572, 3357, 1981182, 63711527572565907102, 0, 11, 78131158861795675, 65944624653341155⟩, ⟨215215, 3362, 2012265, 64145448898312458684, 0, 11, 77383628002196843, 56138140442130204⟩, ⟨215885, 3366, 2045307, 64608248660977878829, 0, 11, 78075073057023332, 46798760622112782⟩]) (by decide +kernel)

private theorem pass_small6_7_3_7_p3_1 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 2045308 2171050 0 6 :=
  agree (xs:=[⟨216469, 3366, 2076241, 65041707241539915756, 0, 11, 84356276089067284, 40609393972824188⟩, ⟨217114, 3371, 2107206, 65481270300052692947, 0, 11, 83451159481269189, 30316241530304822⟩, ⟨216523, 3275, 2138167, 65868406046247516121, 0, 11, 228511148635365936, 56025085578703323⟩, ⟨217128, 3275, 2171049, 66345269408363891518, 0, 11, 234607177705862356, 28091753772771123⟩]) (by decide +kernel)

private theorem pass_small6_7_3_7_p3 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 1684647 2171050 0 6 :=
  (Coverage.join pass_small6_7_3_7_p3_0 pass_small6_7_3_7_p3_1)

private theorem pass_small6_7_3_7_p4 : Coverage 7 6 240000 92400 14322 39270 2 3 1560000 2976 32555699928904874652313 2171050 2318473 0 6 :=
  agree (xs:=[⟨217822, 3280, 2189068, 66830711922916982843, 0, 11, 234295126736749782, 11949637773400667⟩, ⟨217833, 3280, 2206044, 66850881770332318641, 0, 0, 0, 0⟩, ⟨218379, 3286, 2231555, 67201028112666669567, 0, 0, 0, 0⟩, ⟨218553, 3286, 2240996, 67331416414573923762, 0, 0, 0, 0⟩, ⟨218879, 3291, 2255181, 67527682996072773086, 0, 0, 0, 0⟩, ⟨219262, 3291, 2275930, 67814968208966735732, 0, 0, 0, 0⟩, ⟨215679, 2976, 2307104, 68200485726529717876, 0, 0, 0, 0⟩, ⟨215807, 2976, 2314772, 68297013667858670132, 0, 0, 0, 0⟩, ⟨215871, 2976, 2318589, 68345299860364098580, 0, 0, 0, 0⟩]) (by decide +kernel)

theorem plan_small6_7_3 : PlanD 7 6 3 :=
  ⟨240000,92400,14322,39270,1560000,2976,32555699928904874652313,card_small6_7_3,(Coverage.join (Coverage.stack (Coverage.stack pass_small6_7_3_6_p0 (Coverage.stack pass_small6_7_3_5_p0 pass_small6_7_3_4_p0)) (Coverage.stack (Coverage.stack pass_small6_7_3_3_p0 pass_small6_7_3_2_p0) (Coverage.stack pass_small6_7_3_1_p0 pass_small6_7_3_0_p0))) (Coverage.join (Coverage.join pass_small6_7_3_7_p0 pass_small6_7_3_7_p1) (Coverage.join pass_small6_7_3_7_p2 (Coverage.join pass_small6_7_3_7_p3 pass_small6_7_3_7_p4))))⟩

end Aster71.Bevel.Spot
end

section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

variable {χ : ℕ}

variable {r₂ z₀ p₀ : ℕ}
theorem selectPairExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hR : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : 6*n<6*Affine.stride (Affine.lane χ)*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hgate hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (Affine.stride (Affine.lane χ)) := by
    rw [Affine.laneStride]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof hR hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h1,h2,_,_,_⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
    rw [Banner.tail_eq]
    rw [Contact.ord_eq] at h2
    omega

  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 hsum

theorem selectPairFExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hx : floorCash u₁≤Affine.fuel (Affine.lane χ) b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hR : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂)
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : 6*n<6*Affine.stride (Affine.lane χ)*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((Affine.fuel (Affine.lane χ) b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hgate hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (Affine.stride (Affine.lane χ)) := by
    rw [Affine.laneStride]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof hR hW
  have hfull : h∈Banner.roof φ l a w (w+1) := by
    refine (Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
    intro F hF
    refine Banner.tail_mem.mpr fun x hx => ?_
    obtain ⟨h1,h2,_,_,_⟩ := DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
    refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
    rw [Banner.tail_eq]
    rw [Contact.ord_eq] at h2
    omega

  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (Affine.clear_price hh g hinc hx).1 hsum

theorem rejectPairExtra (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hgate : floorCash u₁≤cash b u₁)
    (hinc : Affine.budget (Affine.lane χ) b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
    (hR : r₂=2 ∨ r₂=3) (hW : DoubleCut.spanIndex r₂ H = 2*r₂)
    (page : Affine.Basics (Affine.lane χ) b u₁ a w l e)
    (hs : Affine.Mixed (Affine.lane χ) b u₁ a w l e 6 n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47273*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectPairExtra hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof hR hW page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectPairFExtra hh g hn hgate hinc page.floor hp hr hm hφ hf ρ h₀ hroof hR hW page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47273:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆

end Aster71.Swell
end

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel
theorem Trace.gapJ16 {r₂ χ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hu₆ : Raw.index H=6) (hpair : DoubleCut.topPair H=r₂) (hR : r₂=2 ∨ r₂=3) (htop : Clipped.endWeight H = 2)
    (hi : Raw.index H=6 ∨ Raw.index H=7) (hb : 8≤H.totalDegree)
    (hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
    (hm : χ=30+2*(Raw.index H-6) ∨ χ=31+2*(Raw.index H-6))
    (hinc : Affine.budget (Affine.lane χ) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hg : χ%2=1 → ∃ z ∈ fam.labels, eval (jets z) (toE H) ≠ 0)
    (he₁₆ : H.totalDegree=16) (hp : Bevel.JPlan r₂ χ) : False := by
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.tight 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178344 := by
    by_contra! he
    exact hh.high.not_ge (Inlet.tall_cost hh.toRich g he.le hd τ.fits).le
  obtain ⟨a,w,z₀,p₀,l,d₀,c,hfund,p⟩ := hp
  have hfund' : Tilt.MapReady H.totalDegree (Raw.index H) a w z₀ p₀ 2 r₂ l d₀ c χ := by
    rw [hu₆,he₁₆]
    exact hfund
  obtain ⟨L₀,L₁,m,e,δ,ξ,hS,hS',he,hopt,hallow,hF⟩ := Bevel.Tilt.choose_funds hfund'
    τ.tight (altitude_degree d hh.prime.ne_zero) hL H rfl rfl
  have hξ : ξ=0 := by omega
  subst ξ
  simp only [Nat.mul_zero,Nat.add_zero] at he
  have hq := DoubleCut.span_width (E:=E) htop hu₆ hpair
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  have ho : OrderedD 16 a w z₀ p₀ r₂ := by
    intro t
    have hv := (DoubleCut.view_incrementC hφ (base_ne hh.prime.ne_zero)
      ((base_degree _).le.trans hF.meter.size) ((base_index _).le.trans hF.meter.width)
      ((DoubleCut.base_top H).trans htop) hF.meter.cap ((DoubleCut.base_pair H).trans hpair) hF.meter.joint t).2
    simpa only [base_degree,base_index,hu₆,he₁₆,hq] using hv
  obtain ⟨r,hr,hs⟩ := p.supply ho
  have hr' : ∑ t ∈ range (w+1), DoubleCut.incrementC a w z₀ p₀ r₂ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₂ (toE H)) t*r t ≤ c := by
    rw [hq,he₁₆,hu₆];exact hr
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateSliding hh.toAtom τ.positive htop hpair hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
      (τ.spill_reserve hi hb hm hg hμ hS') hφ hF hr'
  have hoff : (fun i => payAt m e 0 (μ i)) = fun i => m-e*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  obtain ⟨table⟩ := g.table
  exact rejectPairExtra (χ:=χ) hh.full table hh.large hgate hinc hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof hR hq (by rw [hu₆,he₁₆]; exact p.toBasics) (by rw [hu₆,he₁₆];exact hs n hn) τ.tight he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


end Aster71.Swell
end
end

section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel


theorem small_cases (hc : 2≤b) (hr : b≤7) :
    Bevel.Spot.PlanD b 6 2 ∧ Bevel.Spot.PlanD b 6 3 := by
  interval_cases b
  · exact ⟨Bevel.Spot.plan_small6_2_2,Bevel.Spot.plan_small6_2_3⟩
  · exact ⟨Bevel.Spot.plan_small6_3_2,Bevel.Spot.plan_small6_3_3⟩
  · exact ⟨Bevel.Spot.plan_small6_4_2,Bevel.Spot.plan_small6_4_3⟩
  · exact ⟨Bevel.Spot.plan_small6_5_2,Bevel.Spot.plan_small6_5_3⟩
  · exact ⟨Bevel.Spot.plan_small6_6_2,Bevel.Spot.plan_small6_6_3⟩
  · exact ⟨Bevel.Spot.plan_small6_7_2,Bevel.Spot.plan_small6_7_3⟩

theorem Trace.quadratic_center (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) :
    Raw.index H=6 ∧ 8≤H.totalDegree ∧ H.totalDegree≤15 ∧ endWeight H=2 := by
  have hu := (bounds hh.band).2.2.2.1
  obtain ⟨hi,hb,hr,ht⟩ := τ.quadratic_six g hh
  refine ⟨hi,?_,?_,ht⟩
  · by_contra! hsmall
    obtain ⟨h₂,h₃⟩ := small_cases hb (by omega : H.totalDegree≤7)
    rcases topPair_cases hi ht with hv|hv
    · exact τ.spotD g hh hu hi ht hv (by rw [hi];exact h₂)
    exact τ.spotD g hh hu hi ht hv (by rw [hi];exact h₃)
  by_contra! hlarge
  obtain ⟨χ,hm,hinc,hg⟩ := τ.split_labels g hh (Or.inl hi)
  have hq : Banner.width (toE H)=Raw.index H := (top_width ht hi).trans hi.symm
  have he : H.totalDegree=16 := by omega
  have hgate : floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H) := by
    rw [hi,he];decide
  have hχ : χ=30 ∨ χ=31 := by omega
  rcases topPair_cases hi ht with hv|hv
  · exact τ.gapJ16 g hh hu hi hv (Or.inl rfl) ht (Or.inl hi) (by omega) hgate hm hinc hg he (joint16Two χ hχ)
  exact τ.gapJ16 g hh hu hi hv (Or.inr rfl) ht (Or.inl hi) (by omega) hgate hm hinc hg he (joint16 χ hχ)

end Aster71.Swell
end
end
end
