-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary005

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- PivotFee71 -/
section
set_option autoImplicit false
namespace Koala73.Pivot71
theorem bill_exact : bill 3300 6000 = 10971057713470540 := by
  have ht := Fee.total 3300 6000 (by decide)
  have hv := Fee.gross
  unfold Fee.net at hv
  rw [show 3300+1 = (3301 : ℕ) by decide, hv, Fee.initial] at ht
  have close (v : ℕ) (h : v + 7057673542357460 = 1001429276 * (6000*(6000+1)/2)) :
      v = 10971057713470540 := by omega
  exact close _ ht
end Koala73.Pivot71
end

/- PivotTailNumber71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
noncomputable section
namespace Koala73.Pivot71.Tail
open Finset Slab71
open scoped Classical
def pairs (v : ℕ) : Finset Pair := (range v).sigma fun b => range (v-b)
def triples (v : ℕ) : Finset Triple := (range v).sigma fun a => Tail.pairs (v-a)
def fours (v : ℕ) : Finset Four := (range v).sigma fun e => Tail.triples (v-2*e)
def shape (v : ℕ) : Finset Row := (range v).sigma fun s => fours (v-4*s)
theorem mem {v : ℕ} {x : Row} : x ∈ Tail.shape v ↔
    4*x.1 + 2*x.2.1 + x.2.2.1 + x.2.2.2.1 + x.2.2.2.2 < v := by
  simp only [Tail.shape,fours,Tail.triples,Tail.pairs,mem_sigma,mem_range]
  omega
theorem pair_cost (v : ℕ) : 2*(Tail.pairs v).card = v*(v+1) := by
  induction v with
  | zero => decide
  | succ n ih =>
    simp only [Tail.pairs,card_sigma,card_range] at ih ⊢
    have he := step (fun t => t) 1 n (by decide) rfl
    simp only [one_mul] at he
    rw [he]
    nlinarith
theorem triple_cost (v : ℕ) : 6*(Tail.triples v).card = v*(v+1)*(v+2) := by
  induction v with
  | zero => decide
  | succ n ih =>
    simp only [Tail.triples,card_sigma] at ih ⊢
    have he := step (fun t => (Tail.pairs t).card) 1 n (by decide) (by decide)
    simp only [one_mul] at he
    rw [he]
    nlinarith [pair_cost (n+1)]
theorem four_even (v : ℕ) : 3*(fours (2*v)).card = v*(v+1)^2*(v+2) := by
  induction v with
  | zero => decide
  | succ n ih =>
    simp only [fours,card_sigma] at ih ⊢
    rw [Nat.mul_succ,step (fun t => (Tail.triples t).card) 2 (2*n) (by decide) (by decide)]
    nlinarith [triple_cost (2*n+2)]
theorem four_odd (v : ℕ) : 6*(fours (2*v+1)).card = (v+1)*(v+2)*(2*v^2+6*v+3) := by
  induction v with
  | zero => decide
  | succ n ih =>
    simp only [fours,card_sigma] at ih ⊢
    rw [show 2*(n+1)+1=2*n+1+2 by omega,
      step (fun t => (Tail.triples t).card) 2 (2*n+1) (by decide) (by decide)]
    nlinarith [triple_cost (2*n+1+2)]
def f (v : ℕ) :=
  let n := v/2
  if v%2 = 0 then n*(n+1)^2*(n+2)/3 else (n+1)*(n+2)*(2*n^2+6*n+3)/6
theorem four_cost (v : ℕ) : (fours v).card = f v := by
  unfold f
  dsimp only
  split
  · have he := four_even (v/2)
    rw [show 2*(v/2)=v by omega] at he
    omega
  have he := four_odd (v/2)
  rw [show 2*(v/2)+1=v by omega] at he
  omega
theorem total : (Tail.shape 1217).card = 2826840211593 := by
  simp only [Tail.shape,card_sigma,four_cost]
  decide +kernel
end Koala73.Pivot71.Tail
end
end

/- PivotTailKeys71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000
noncomputable section
namespace Koala73.Pivot71.Tail
open Finset
open scoped Classical
variable {B W m n : ℕ}
def degree (x : Row) := x.2.2.2.1+x.2.2.1+x.2.1+x.1
def low (W m B : ℕ) := (keys W m).filter fun x => degree x ≤ B
def spare (W B : ℕ) (p : Row) : Row :=
  let s := p.1
  let d := p.2.1
  let c := p.2.2.1
  let b := W-(2*c+3*d+s)
  ⟨d,c,b,B+1-(b+c+d)+p.2.2.2.1,p.2.2.2.2⟩
theorem spare_inj (hw : 2*n ≤ W) (B : ℕ) :
    Set.InjOn (spare W B) (↑(shape n) : Set Row) := by
  rintro ⟨s,d,c,j,h⟩ hp ⟨s',d',c',j',h'⟩ hq he
  have hp' := mem.mp hp
  have hq' := mem.mp hq
  simp only at hp' hq'
  simp [spare] at he
  simp only [Sigma.mk.injEq,heq_eq_eq]
  omega
theorem spare_ok (hw : 2*n ≤ W) (hb : W ≤ B) (ht : B+1+n ≤ W+m)
    (p : Row) (hp : p ∈ shape n) :
    spare W B p ∈ keys W m ∧ ¬degree (spare W B p) ≤ B := by
  rcases p with ⟨s,d,c,j,h⟩
  have hz := mem.mp hp
  simp only at hz
  dsimp only [spare,degree]
  refine ⟨key (by omega) ?_,by omega⟩
  let b := W-(2*c+3*d+s)
  have hg : gap W b c d ≤ 3*s := by
    simp only [gap,b]
    omega
  unfold count
  unfold b at hg
  omega
theorem bound (hw : 2*n ≤ W) (hb : W ≤ B) (ht : B+1+n ≤ W+m) :
    (low W m B).card + (shape n).card ≤ bill W m := by
  rw [←card_keys,← card_filter_add_card_filter_not (s:=keys W m) (fun x => degree x ≤ B)]
  apply Nat.add_le_add_left
  rw [← card_image_iff.mpr (spare_inj hw B)]
  apply card_le_card
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  exact mem_filter.mpr (spare_ok hw hb ht p hp)
theorem reduced : (low 3300 6000 8082).card ≤ 10968230873258947 := by
  have h := bound (W:=3300) (m:=6000) (B:=8082) (n:=1217) (by decide) (by decide) (by decide)
  rw [bill_exact,total] at h
  exact (show ∀ k : ℕ, k + 2826840211593 ≤ 10971057713470540 → k ≤ 10968230873258947 from by intros; omega) _ h
end Koala73.Pivot71.Tail
end
end

/- PivotTailProject71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000
noncomputable section
namespace Koala73.Pivot71.Tail
open Finset
open scoped Classical
variable {B W m n : ℕ}
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative Module
variable {F : Type*} [Field F]
abbrev Coords (F : Type*) (m : ℕ) := LowContactIndex 3 m → F
def sieve (F : Type*) [Field F] (m B : ℕ) : Coords F m →ₗ[F] Coords F m where
  toFun v i := if deg (outJet i.val) ≤ B then v i else 0
  map_add' v w := by ext i; simp only [Pi.add_apply];split <;> simp
  map_smul' a v := by ext i; simp only [Pi.smul_apply,RingHom.id_apply];split <;> simp
theorem project (e : InExp 3) (x : F) (m B : ℕ) :
    sieve F m B (localConstraintCoordinatesAt m 0 0 (monomial e x)) =
      if totalJetDegree e ≤ B then localConstraintCoordinatesAt m 0 0 (monomial e x) else 0 := by
  ext i
  have hc : localConstraintCoordinatesAt m 0 0 (monomial e x) i =
      (localConstraintAt m 0 0 (monomial e x)).coeff i.val := by
    change (unscaledLocalSubstitution 3 0 0 (monomial e x)).coeff i.val =
      (projectLowContact m (unscaledLocalSubstitution 3 0 0 (monomial e x))).coeff i.val
    simp [coeff_projectLowContact,i.property]
  by_cases he : deg (outJet i.val) = totalJetDegree e
  · simp [sieve,he,ite_apply]
  rw [degree_out] at he
  rw [coeff_localConstraintAt_eq_zero_of_weight_ne 0
      (isWeightedHomogeneous_monomial jetDegreeWeight e x rfl) i.val he] at hc
  simp [sieve,hc,ite_apply]
def input (r : Row) : InExp 3 :=
  expOf ⟨degree r,![r.2.2.2.1,r.2.2.1,r.2.1,r.1],r.2.2.2.2⟩
theorem project_row (r : Row) : sieve F m B (rowValue F m r) =
    if degree r ≤ B then rowValue F m r else 0 := by
  have he : rowValue F m r = localConstraintCoordinatesAt m 0 0 (monomial (input r) 1) := by
    rw [←pull_eq,normalized,one_smul]
    rfl
  have hd : totalJetDegree (input r) = degree r := by
    rw [←degree_in,input,inJet_exp]
    simp [degree,deg,Fin.sum_univ_succ,add_assoc]
  rw [he,project,hd]
end Koala73.Pivot71.Tail
end
end

/- PivotTailRank71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000
noncomputable section
namespace Koala73.Pivot71.Tail
open Finset
open scoped Classical
variable {B W m n : ℕ}
open MvPolynomial PolynomialDifferential ReedSolomon.HiddenDerivative Module
variable {F : Type*} [Field F]
variable {ι κ : Type*} [Fintype κ]
def span (F : Type*) [Field F] (W m B : ℕ) : Submodule F (Coords F m) :=
  Submodule.span F (Set.range (fun i : ↥(low W m B) => rowValue F m i.val))
instance (F : Type*) [Field F] (W m B : ℕ) : Module.Finite F (Tail.span F W m B) :=
  Module.Finite.span_of_finite F (Set.finite_range _)
theorem dim (F : Type*) [Field F] (W m B : ℕ) :
    finrank F (Tail.span F W m B) ≤ (low W m B).card := by
  unfold Tail.span
  rw [←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _
theorem send : hull F W m ≤ (Tail.span F W m B).comap (sieve F m B) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,project_row]
  split
  · next hi =>
      apply Submodule.subset_span
      exact ⟨⟨i.val,mem_filter.mpr ⟨i.property,hi⟩⟩,rfl⟩
  exact Submodule.zero_mem _
theorem small (Q : DifferentialPolynomial F 3)
    (hb : ∀ u ∈ Q.support, totalJetDegree u ≤ B)
    (hw : ∀ u ∈ Q.support, fullDerivativeJetWeight u ≤ W) :
    localConstraintCoordinatesAt m 0 0 Q ∈ Tail.span F W m B := by
  have hp := send (B:=B) (at_zero (m:=m) Q hw)
  rw [Submodule.mem_comap] at hp
  suffices sieve F m B (localConstraintCoordinatesAt m 0 0 Q) =
      localConstraintCoordinatesAt m 0 0 Q by rwa [this] at hp
  rw [as_sum Q,map_sum,map_sum]
  refine sum_congr rfl fun e he => ?_
  rw [project,ite_eq_left (hb _ he)]
theorem local_bound (a y : F) (P : κ → DifferentialPolynomial F 3)
    (hb : ∀ j u, u ∈ (P j).support → totalJetDegree u ≤ B)
    (hw : ∀ j u, u ∈ (P j).support → fullDerivativeJetWeight u ≤ W) :
    Matrix.rank (fun r j => localConstraintCoordinatesAt m a y (P j) r :
      Matrix (LowContactIndex 3 m) κ F) ≤ (low W m B).card := by
  classical
  let M : Matrix (LowContactIndex 3 m) κ F := fun r j => localConstraintCoordinatesAt m a y (P j) r
  change M.rank ≤ _
  rw [Matrix.rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono ?_).trans (Tail.dim F W m B)
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change localConstraintCoordinatesAt m a y (P j) ∈ Tail.span F W m B
  rw [translate]
  apply small
  · exact fun _ h => totalJetDegree_le_of_mem_globalPointTranslation_support a y (hb j) h
  intro u hu
  exact mem_restrictWeightAtMost.mp
    (globalPointTranslation_mem_restrictWeightAtMost (w := jetDerivativeWeight)
      (by simp) (by simp) a y (mem_restrictWeightAtMost.mpr (hw j))) u hu
open Filtration
theorem rank_floor [Fintype ι] (x : ι ↪ F) (y : ι → F)
    (W B L D m : ℕ) :
    srcCost 3 W B L D ≤ Fintype.card ι * (low W m B).card +
      finrank F (layer x y 3 m W B D L) := by
  let V := domain F 3 W B D L
  let f := record x y 3 m
  let b := Module.finBasis F V
  let M : Matrix (ι × LowContactIndex 3 m) (Fin (finrank F V)) F :=
    fun i j => f (b j).val i
  have he : V.map f = Submodule.span F (Set.range M.col) := by
    rw [←LinearMap.range_domRestrict,LinearMap.range_eq_map,←b.span_eq,
        Submodule.map_span,←Set.range_comp]
    rfl
  rw [←domain_dim F,splitting V f,he,←Matrix.rank_eq_finrank_span_cols]
  refine Nat.add_le_add_right ((Matrix.rank_prod_rows_le_sum _).trans ?_) _
  rw [←Finset.card_univ,←smul_eq_mul,←Finset.sum_const]
  apply sum_le_sum
  intro i _
  have hs : ∀ j u, u ∈ (b j).val.support → u ∈ source 3 W B L D :=
    fun j _ h => (mem_restrictSupport_iff F).mp (b j).property h
  exact Tail.local_bound (m:=m) (x i) (y i) (fun j => (b j).val)
    (fun j u h => (source_bounds (hs j u h)).1)
    (fun j u h => (source_bounds (hs j u h)).2.1)
variable {x : ι ↪ F} {y : ι → F} {a : F} {g D : ℕ}
theorem budget [Fintype ι] (ha : ∀ i, x i≠a) {E M : ℕ} (fee : ℕ → ℕ)
    (h : ∀ t ≤ M, ∀ i < E-g*t, finrank F
      ((layer x y 3 m W B D (i+1)).map (face 3 a).toLinearMap) ≤ fee t)
    (hlast : fee M=0 ∨ E ≤ g*M) :
    srcCost 3 W B E D ≤ Fintype.card ι * (low W m B).card +
      g * ∑ j ∈ range M, fee j := by
  refine (Tail.rank_floor x y W B E D m).trans (Nat.add_le_add_left ?_ _)
  apply bill_layers (fun l => finrank F (layer x y 3 m W B D l)) fee g E M
    (layer_zero x y 3 m W B D) _ hlast
  exact fun t ht i hi => (advance ha).trans (Nat.add_le_add_right (h t ht i hi) _)
end Koala73.Pivot71.Tail
end
end

/- PivotTailRange71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Pivot71.Tail
open MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Filtration Module Geometry
open scoped Classical
variable {F : Type} [Field F] {ι : Type} [Fintype ι] {W B m D L g t E A : ℕ}
variable {x : ι ↪ F} {y : ι → F} {a : F}
variable {S : Set (Fin (3+1) → F)} {M : ℕ}
theorem deep_form [Infinite F]
    (ha : ∀ i, x i≠a) (hz : realized x y a D A S) (hd : A≤D+g)
    (hm : Fintype.card ι * (low W m B).card + g*(M*srcCost 3 W B 1 0) <
        srcCost 3 W B (m*A) D) :
    ∃ p : Form F 3, p≠0 ∧ cap W B p ∧ ∀ z ∈ S, p ∈ thick z (M+1) := by
  by_contra! hn
  let fee : ℕ → ℕ := fun t => if t < M then srcCost 3 W B 1 0 else 0
  have he : ∑ j ∈ range M, fee j = M*srcCost 3 W B 1 0 := by
    rw [sum_congr rfl (g:=fun _ => srcCost 3 W B 1 0) (fun j hj => ite_eq_left (mem_range.mp hj)),
      sum_const,card_range,smul_eq_mul]
  apply hm.not_ge
  rw [←he]
  apply Tail.budget (y:=y) ha fee _ (Or.inl (ite_eq_right (lt_irrefl M)))
  intro t ht i hi
  by_cases hv : t<M
  · rw [show fee t=srcCost 3 W B 1 0 from ite_eq_left hv,←domain_dim F]
    refine le_trans (Submodule.finrank_mono
      (t:=(domain F 3 W B 0 1).map (face 3 a).toLinearMap) ?_) (Submodule.finrank_map_le _ _)
    intro p hp
    have hs := projected ha hz hd (by omega : i+1+g*t≤m*A) hp
    exact ⟨_,embed_cap hs.1,face_embed _ _⟩
  have ht' : t=M := by omega
  subst t
  have hbot : (layer x y 3 m W B D (i+1)).map (face 3 a).toLinearMap=⊥ := by
    apply eq_bot_iff.mpr
    intro p hp
    have h := projected ha hz hd (by omega : i+1+g*M≤m*A) hp
    have h₀ : p=0 := by
      by_contra h₀
      obtain ⟨z,hz,hne⟩ := hn p h₀ h.1
      exact hne (h.2 z hz)
    rw [h₀];exact Submodule.zero_mem _
  rw [hbot,finrank_bot]
  exact Nat.zero_le _
attribute [local irreducible] srcCost low
end Koala73.Pivot71.Tail
end
end

/- PivotTailTest71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 35000
noncomputable section
namespace Koala73.Pivot71.Tail
open Filtration Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Module Slab71
open scoped Polynomial Classical
variable {F : Type*} [Field F] [Infinite F] {ι : Type*} [Fintype ι] {d k : ℕ}
variable {x : ι ↪ F} {y : ι → F} {a : F} {S : Set (Fin (3+1) → F)} {h : Form F 3}
attribute [local irreducible] srcCost low layers
theorem test (hn : Fintype.card ι = 262144) (ha : ∀ i, x i ≠ a)
    (hz : realized x y a d 178469 S) (hk : k ≤ 155)
    (hh : Block k S h) {w q M : ℕ}
    (hw : w ≤ weightedTotalDegree Fin.val h) (hq : q ≤ h.totalDegree)
    (ht : M≤1800) (stop : 3300 < (M+1)*w ∨ 8082 < (M+1)*q) :
    51806426399104144416 + 31422923976094753 * (131072-d) ≤
      31422923976094753 * (d-131072) +
      (178469-d)*(k * 6579786808758 + layers U V 3 3300 8082 w q M) := by
  have he : srcCost 3 3300 8082 1070814000 d ≤
      262144 * 10968230873258947 +
      (178469-d)*(k * 6579786808758 + layers U V 3 3300 8082 w q M) := by
    apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ reduced) _)
    rw [←Slab71.mass,←hn,layers_correct valid passes (by decide : 3300<3301),←sum_vol]
    refine Tail.budget (y:=y) ha (fun j => Filtration.volume 3 3300 8082 w q (j+1-k)) ?_ ?_
    · intro j hj L hl
      apply power_rank hh.1 hw (hq.trans (degree_le (Loom.highest _ _)))
      intro p hp
      obtain ⟨hv,hx⟩ := projected ha hz (by omega : 178469≤d+(178469-d))
        (by omega : L+1+(178469-d)*j≤6000*178469) hp
      exact ⟨hv,hh.2 j (by omega) p hv hx⟩
    left
    rw [show k+M+1-k=M+1 by omega]
    simp only [Filtration.volume]; split <;> omega
  rcases le_total d 131072 with hd | hd
  · have hs := Slab71.linear d hd
    omega
  have hs := Slab71.above d hd
  omega
end Koala73.Pivot71.Tail
end
end

/- PivotTailTuned71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 35000
noncomputable section
namespace Koala73.Pivot71.Tail.Tuned
open Finset Fee Slab71 Filtration
def net (h : ℕ) := levels 3300 h * payout 5708 h
def partialSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => partialSum n a + net (a+n)
theorem net_prefix (n a : ℕ) :
    ∑ h ∈ range (a+n), net h = (∑ h ∈ range a, net h) + partialSum n a := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [← Nat.add_assoc, sum_range_succ, ih, partialSum, Nat.add_assoc]
theorem gross : ∑ h ∈ range 3301, net h = 6615361861845660 := by
  change ∑ h ∈ range (0+3301), net h = _
  rw [net_prefix, sum_range_zero, zero_add]
  decide +kernel
theorem full : Pivot71.bill 3300 5708 = 9701412026650476 := by
  have ht := Fee.total 3300 5708 (by decide)
  have hv := gross
  unfold net at hv
  rw [show 3300+1 = (3301 : ℕ) by decide, hv, Fee.initial] at ht
  exact (show ∀ v : ℕ, v + 6615361861845660 = 1001429276*(5708*(5708+1)/2) →
    v = 9701412026650476 by intros;omega) _ ht
theorem extra : (Tail.shape 1358).card = 4882133181464 := by
  simp only [Tail.shape,card_sigma,four_cost]
  decide +kernel
theorem reduced : (low 3300 5708 7649).card ≤ 9696529893469012 := by
  have h := bound (W:=3300) (m:=5708) (B:=7649) (n:=1358) (by decide) (by decide) (by decide)
  rw [full,extra] at h
  exact (show ∀ k : ℕ, k + 4882133181464 ≤ 9701412026650476 →
    k ≤ 9696529893469012 by intros;omega) _ h
theorem mass : srcCost 3 3300 7649 1 0 = 6146167932250 := by
  rw [←scan_correct valid passes (by decide)]
  decide +kernel
theorem size : srcCost 3 3300 7649 1070814000 131072 = 2909803594549770661600 := by
  rw [← fastSource_eq valid (by decide)]
  exact sizeRowAt7650
end Koala73.Pivot71.Tail.Tuned
end
end

/- PivotTailSource71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000
noncomputable section
namespace Koala73.Pivot71.Tail.Tuned
open Finset Filtration Geometry MvPolynomial
variable {d k : ℕ}
theorem entry (hd : 131072 ≤ d) {i : ℕ} (hi : i ≤ 7649) :
    (1070814000-131072*i)*d ≤
      (1018701052-d*i)*131072 + (1-0*i)*(1070814000*d-1018701052*131072) := by
  have ha : 131072*i ≤ 1070814000 := by omega
  have hb : 1018701052*131072 ≤ 1070814000*d := by omega
  have ht := Nat.mul_le_mul_right 131072 (by omega : 1018701052 ≤ (1018701052-d*i)+d*i)
  rw [zero_mul,Nat.sub_zero,one_mul]
  zify [ha,hb] at ht ⊢
  linarith only [ht]
theorem source (d : ℕ) (hd : 131072 ≤ d) :
    2589508664697158888600 ≤ srcCost 3 3300 7649 1018701052 d + 28012077893482825*(d-131072) := by
  have he : srcCost 3 3300 7649 1070814000 131072 * d ≤
      srcCost 3 3300 7649 1018701052 d * 131072 +
      srcCost 3 3300 7649 1 0 * (1070814000*d-1018701052*131072) := by
    unfold srcCost
    rw [sum_mul,sum_mul,sum_mul,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [mul_assoc,mul_assoc,mul_assoc,←mul_add]
    exact Nat.mul_le_mul_left _ (entry hd (Nat.lt_succ_iff.mp (mem_range.mp hi)))
  rw [Tuned.mass,Tuned.size] at he
  omega
def Room (d k : ℕ) : Prop :=
  28012077893482825*(d-131072) + (178469-d)*(k*6146167932250) < 47621532303618206872
attribute [local irreducible] srcCost low
variable {F : Type} [Field F] [Infinite F] {ι : Type} [Fintype ι]
    {x : ι ↪ F} {y : ι → F} {a : F} {S : Set (Fin (3+1) → F)}
end Koala73.Pivot71.Tail.Tuned
end
end

/- ShortJet71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Pivot71.Tail.Short
open Finset Filtration
attribute [local irreducible] bill srcCost
def net (h : ℕ) := Fee.levels 35 h * Fee.payout 65 h
def partialSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => partialSum n a + net (a+n)
theorem net_prefix (n a : ℕ) :
    ∑ h ∈ range (a+n), net h = (∑ h ∈ range a, net h) + partialSum n a := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [← Nat.add_assoc, sum_range_succ, ih, partialSum, Nat.add_assoc]
theorem gross : ∑ h ∈ range 36, net h = 1277057 := by
  change ∑ h ∈ range (0+36), net h = _
  rw [net_prefix, sum_range_zero, zero_add]
  decide +kernel
theorem initial : Fee.levels 35 0 = 1581 := by decide +kernel
private theorem compress (v x t : ℕ) (h : v+x=t*(65*(65+1)/2))
    (hx : x=1277057) (ht : t=1581) : v=2114188 := by omega
theorem small_bill : Pivot71.bill 35 65 = 2114188 :=
  compress _ _ _ (Fee.total 35 65 (by decide)) gross initial
theorem extra : (Tail.shape 12).card = 1008 := by
  simp only [Tail.shape,card_sigma,four_cost]
  decide +kernel
theorem reduced : (low 35 65 87).card ≤ 2113180 := by
  have h := bound (W:=35) (m:=65) (B:=87) (n:=12) (by decide) (by decide) (by decide)
  exact (show ∀ k x y : ℕ, k + x ≤ y → x = 1008 → y = 2114188 → k ≤ 2113180 by intros;omega)
    _ _ _ h extra small_bill
theorem small_source : srcCost 3 35 87 11600485 131072 = 553964972722 := by
  rw [← fastSource_eq Filtration.Third71.valid (by decide)]
  decide +kernel
end Koala73.Pivot71.Tail.Short
end
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a : ℕ}
attribute [local irreducible] Pivot71.bill srcCost
open Pivot71.Tail
end Koala73.Slices.Orbit
end
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000
noncomputable section
namespace Koala73.Pivot71.Tail.Tuned
open Finset Filtration Geometry MvPolynomial
variable {d k : ℕ}
attribute [local irreducible] srcCost low
variable {F : Type} [Field F] [Infinite F] {ι : Type} [Fintype ι]
    {x : ι ↪ F} {y : ι → F} {a : F} {S : Set (Fin (3+1) → F)}
theorem tight_high (ha : ∀ i, x i ≠ a) (hz : realized x y a d 178469 S)
    (hn : Fintype.card ι = 262144) (hd : 131072 ≤ d) (hr : Tuned.Room d k) :
    ∃ p : Form F 3, p ≠ 0 ∧ cap 3300 7649 p ∧ ∀ z ∈ S, p ∈ thick z (k+1) := by
  apply Tail.deep_form ha hz (by omega : 178469 ≤ d+(178469-d)) (m:=5708)
  rw [hn,show 5708*178469=1018701052 by decide,Tuned.mass]
  apply lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ Tuned.reduced) _)
  have hs := Tuned.source d hd
  unfold Tuned.Room at hr
  omega
theorem tight_deep (ha : ∀ i, x i ≠ a) (hz : realized x y a 131072 178469 S)
    (hn : Fintype.card ι = 262144) :
    ∃ p : Form F 3, p≠0 ∧ cap 3300 7649 p ∧ ∀ z ∈ S, p ∈ thick z 164 :=
  tight_high (k:=163) ha hz hn le_rfl (by unfold Room;decide)
end Koala73.Pivot71.Tail.Tuned
end
end

/- WideCost71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 54000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Pivot71.Tail.Wide
open Finset Filtration
attribute [local irreducible] bill srcCost low
def net (W m h : ℕ) := Fee.levels W h * Fee.payout m h
def agg (W m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => agg W m n + net W m n
theorem agg_eq (W m n : ℕ) :
    ∑ h ∈ range n, net W m h = agg W m n := by
  induction n with
  | zero => simp [agg]
  | succ n ih => rw [sum_range_succ, ih, agg]
end Koala73.Pivot71.Tail.Wide
end
end

/- PowerStep71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Power71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a n l b : ℕ}
variable {f h : Forms}
def missed (g : Decoders) (t : Finset K) (h : Forms) :=
  t.filter fun z => eval (strand 3 g z) h ≠ 0
def Maximal (g : Decoders) (t : Finset K) (l : ℕ) (h : Forms) :=
  ∀ v, Prime v → Filtration.common (strand 3 g '' (t:Set K)) 3300 8082 (l+1) v → v ∣ h
end Koala73.Slices.Orbit.Power71
end
end

/- ScaleAssignPins73 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
open UniqueFactorizationMonoid
variable {F : Type*} [Field F] {S T t : Finset F}
variable {U D : F[X]} {P Q : Post F} {z : F} {g : F → F[X]}
variable {m b d M E H w w' A : ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def poles (D : F[X]) := (normalizedFactors D).toFinset
def depth (D : F[X]) (p : F[X]) := (normalizedFactors D).count p
def side (P Q : Post F) (p : F[X]) := if p ∣ P.D then P else Q
theorem poles_sep (hD : D ≠ 0) (hc : IsCoprime D (nodes S)) :
    Separate S id (poles D) id := by
  have hx (p : F[X]) (hp : p ∈ poles D) : p ∈ normalizedFactors D := Multiset.mem_toFinset.mp hp
  refine ⟨Set.injOn_id _,fun p hp => prime_of_normalized_factor _ (hx p hp),?_,?_⟩
  · intro p hp q hq hne
    have hi := (mem_normalizedFactors_iff' hD).mp (hx p hp) |>.1
    have hj := (mem_normalizedFactors_iff' hD).mp (hx q hq) |>.1
    exact hi.coprime_iff_not_dvd.mpr (fun hd => hne
      (mem_normalizedFactors_eq_of_associated (hx p hp) (hx q hq)
        (hi.associated_of_dvd hj hd)))
  intro i hi p hp
  have hz : τ-C i ∣ nodes S := dvd_prod_of_mem (fun j => τ-C j) hi
  exact (hc.symm.of_isCoprime_of_dvd_left hz).of_isCoprime_of_dvd_right
    (dvd_of_mem_normalizedFactors (hx p hp))
theorem packed (hD : D ≠ 0) :
    Associated (∏ p ∈ poles D, p^depth D p) D := by
  rw [poles]
  unfold depth
  rw [← Finset.prod_multiset_count]
  exact prod_normalizedFactors hD
theorem depth_sum (hD : D ≠ 0) :
    ∑ p ∈ poles D, p.natDegree * depth D p = D.natDegree := by
  have h := (packed hD)
  have ht : (∏ p ∈ poles D, p^depth D p).natDegree = D.natDegree :=
    le_antisymm (natDegree_le_of_dvd h.dvd hD)
      (natDegree_le_of_dvd h.symm.dvd (h.ne_zero_iff.mpr hD))
  rw [natDegree_prod _ _ (prod_ne_zero_iff.mp (h.ne_zero_iff.mpr hD))] at ht
  simpa only [natDegree_pow,Nat.mul_comm] using ht
theorem depth_dvd {p : F[X]} (hD : D ≠ 0) (hp : p ∈ poles D) :
    p ^ depth D p ∣ D :=
  dvd_trans (dvd_prod_of_mem (fun j => j ^ depth D j) hp) (packed hD).dvd
theorem side_dvd (hP : P.D ≠ 0) (hQ : Q.D ≠ 0) (h : IsCoprime P.D Q.D)
    {p : F[X]} (hp : p ∈ poles (P.D*Q.D)) :
    p^depth (P.D*Q.D) p ∣ (side P Q p).D := by
  have ht := depth_dvd (mul_ne_zero hP hQ) hp
  have hx : Prime p := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  unfold side
  split
  next hl => exact (h.of_isCoprime_of_dvd_left hl).pow_left.dvd_of_dvd_mul_right ht
  next hr => exact (hx.irreducible.coprime_iff_not_dvd.mpr hr).pow_left.dvd_of_dvd_mul_left ht
end Koala73.Polar.ScaleProfile
end
end

/- ScaleAssignPair73 -/
section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
open Koala73.Square
variable {F : Type*} [Field F] {S T t : Finset F}
variable {U D : F[X]} {P Q : Post F} {z : F} {g : F → F[X]}
variable {m b d M E H w w' A : ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def mass (P Q : Post F) (R : Tri) :=
  contactMass (poles (P.D*Q.D)) id (fun j => (side P Q j).α) (fun j => (side P Q j).β)
    (depth (P.D*Q.D)) R
variable {v : Source F M E (d+2*b) H}
end Koala73.Polar.ScaleProfile
end
end

/- PinRead71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
variable {F : Type*} [Field F] {s : Finset F} {q : ℕ}
local notation "τ" => (Polynomial.X : F[X])
def key (s : Finset F) (z : ℕ) (i : F) := (Lagrange.basis s id i).coeff z
theorem key_apply (hq : q < s.card) (z : ℕ) :
    (τ^q).coeff z = ∑ i ∈ s, i^q * key s z i := by
  have h : (τ^q).degree < s.card := degree_le_natDegree.trans_lt (by
    rw [natDegree_X_pow]
    exact_mod_cast hq)
  have e := congrArg (fun g : Polynomial F => g.coeff z)
    (Lagrange.eq_interpolate (v := id) (Set.injOn_id _) h)
  rw [Lagrange.interpolate_apply,finsetSum_coeff] at e
  simpa only [eval_pow,eval_X,coeff_C_mul,id_eq,key] using e
theorem decode_coeff (D : Polynomial (Polynomial F)) (hd : D.natDegree < s.card) (z : ℕ) :
    D.coeff z = ∑ i ∈ s, eval (C i) D * C (key s z i) := by
  simp_rw [eval_eq_sum_range' hd,sum_mul]
  rw [sum_comm]
  conv_lhs => rw [D.as_sum_range_C_mul_X_pow' hd,finsetSum_coeff]
  refine sum_congr rfl fun j hj => ?_
  rw [coeff_C_mul,coeff_X_pow]
  simp_rw [mul_assoc,← map_pow,← map_mul]
  rw [← mul_sum,← map_sum,← key_apply (mem_range.mp hj),coeff_X_pow]
  split <;> simp
theorem interpolate_dvd {D : Polynomial (Polynomial F)} {p : F[X]}
    (hd : D.natDegree < s.card)
    (h : ∀ b ∈ s, p ∣ eval (C b) D) (z : ℕ) : p ∣ D.coeff z := by
  rw [decode_coeff D hd]
  exact dvd_sum fun j hj => dvd_mul_of_dvd_left (h j hj) _
open ScaleProfile
variable {A B : Polynomial (Polynomial F)} {u : ℕ}
variable {P : Polynomial (Polynomial (Polynomial F))} {z : F} {f π : F[X]}
theorem pin_coeff (hn : π ≠ 0) (hi : IsCoprime π (A.map (evalRingHom z)))
    (hr : π^u ∣ A.map (evalRingHom z)*f-B.map (evalRingHom z))
    (hk : P.natDegree < s.card) (j : ℕ) :
    π^(ord (π.map C) B u (adjust A P)-j*u) ∣ (taylor f (specialize P z)).coeff j := by
  let D := (taylor f (specialize P z)).comp (C (π^u)*Polynomial.X)
  let v := ord (π.map C) B u (adjust A P)
  have hd : D.natDegree < s.card := by
    unfold D
    rw [natDegree_comp,natDegree_taylor,natDegree_C_mul (pow_ne_zero u hn),natDegree_X,mul_one]
    exact natDegree_map_le.trans_lt hk
  have h (c : F) (_ : c ∈ s) : π^v ∣ eval (C c) D := by
    unfold D
    rw [eval_comp,eval_mul,eval_C,eval_X,taylor_eval]
    apply pin_value hi
    rw [mul_add,add_sub_assoc]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hr
  have hh := interpolate_dvd hd h j
  unfold D at hh
  rw [comp_C_mul_X_coeff,← pow_mul,mul_comm u j] at hh
  change π^(v-j*u) ∣ _
  by_cases hj : j*u ≤ v
  · apply (mul_dvd_mul_iff_right (pow_ne_zero (j*u) hn)).mp
    rwa [← pow_add,Nat.sub_add_cancel hj]
  rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
  exact one_dvd _
end Koala73.Polar.Pin71
end
end

/- PinDet71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
variable {A : Type*} [CommRing A] {P Q : A[X]} {π : A} {k v u : ℕ}
def rowStart (k v u : ℕ) (j : Fin (k+k)) : ℕ :=
  j.addCases (fun l : Fin k => v+l.val*u) (fun l : Fin k => v+l.val*u)
def rowLoss (k u : ℕ) (j : Fin (k+k)) : ℕ :=
  j.addCases (fun _ : Fin k => u) (fun _ : Fin k => 0)
def expRow (v u : ℕ) (σ : Equiv.Perm (Fin (k+k))) (j : Fin (k+k)) : ℕ :=
  rowStart k v u j - ((σ j).val*u + rowLoss k u j)
theorem signed_sum (v u : ℕ) (σ : Equiv.Perm (Fin (k+k))) :
    2*k*v-k*(k+1)*u ≤ ∑ j, expRow v u σ j := by
  have hh : ∑ j, rowStart k v u j ≤
      ∑ j, (expRow v u σ j + ((σ j).val*u + rowLoss k u j)) :=
    sum_le_sum fun _ _ => by unfold expRow; omega
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ (fun j => j.val*u),
    Fin.sum_univ_add (fun j : Fin (k+k) => j.val*u),
    Fin.sum_univ_add (rowStart k v u),Fin.sum_univ_add (rowLoss k u)] at hh
  simp only [rowStart,rowLoss,Fin.addCases_left,Fin.addCases_right,Fin.val_natAdd,
    Fin.val_castAdd,Nat.add_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul] at hh
  apply Nat.sub_le_iff_le_add.mpr
  linarith only [hh]
theorem entry_power
    (hp : ∀ i, π^(v-i*u) ∣ P.coeff i)
    (hq : ∀ i, π^(v-u-i*u) ∣ Q.coeff i)
    (σ : Equiv.Perm (Fin (k+k))) (j : Fin (k+k)) :
    π^(expRow v u σ j) ∣ P.sylvester Q k k (σ j) j := by
  induction j using Fin.addCases with
  | left l =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,
      expRow,rowStart,rowLoss]
    split
    next h =>
      refine dvd_trans (pow_dvd_pow π ?_) (hq _)
      have := Nat.mul_le_mul_right u h.1
      rw [Nat.sub_mul]
      omega
    exact dvd_zero _
  | right l =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,
      expRow,rowStart,rowLoss]
    split
    next h =>
      refine dvd_trans (pow_dvd_pow π ?_) (hp _)
      have := Nat.mul_le_mul_right u h.1
      rw [Nat.sub_mul]
      omega
    exact dvd_zero _
theorem weighted_resultant
    (hp : ∀ i, π^(v-i*u) ∣ P.coeff i)
    (hq : ∀ i, π^(v-u-i*u) ∣ Q.coeff i) (k : ℕ) :
    π^(2*k*v-k*(k+1)*u) ∣ resultant P Q k k := by
  rw [resultant,Matrix.det_apply]
  apply dvd_sum
  intro σ _
  have hd : ∏ j, π^(expRow v u σ j) ∣ ∏ j, P.sylvester Q k k (σ j) j :=
    prod_dvd_prod_of_dvd _ _ fun j _ => entry_power hp hq σ j
  rw [prod_pow_eq_pow_sum] at hd
  have hu := (pow_dvd_pow π (signed_sum v u σ)).trans hd
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh | hh <;> simpa [hh] using hu
end Koala73.Polar.Pin71
end
end

/- PinSeed71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard
variable {A : Type*} [CommRing A] {π U l : A[X]} {y : A[X]}
    {q : Polynomial (Polynomial A)} {t m u : ℕ}
theorem translated (q : Polynomial (Polynomial A)) (y : A[X]) :
    byCoeff (speed A) (taylor y q) =
      taylor y (byCoeff (speed A) q) + taylor y (derivative q) * C (speed A y) := by
  let : Differential A[X] := ⟨speed A⟩
  have hc (b : A[X]) : byCoeff (speed A) (C b) = C (speed A b) :=
    Differential.mapCoeffs_C b
  have hx : byCoeff (speed A) Polynomial.X = 0 := Differential.mapCoeffs_X
  have he := rule (e := byCoeff (speed A)) (d := speed A) hc q (Polynomial.X+C y)
  rw [map_add,hx,hc,zero_add] at he
  simp only [taylor_apply]
  simpa only [algebraMap_eq,eval_map,comp] using he
theorem y_contact (hp : ∀ i, π^(t-i*u) ∣ (taylor y q).coeff i) (j : ℕ) :
    π^(t-u-j*u) ∣ (taylor y (derivative q)).coeff j := by
  have he : taylor y (derivative q) = derivative (taylor y q) := by
    rw [taylor_apply,taylor_apply,Polynomial.derivative_comp,derivative_add,derivative_X,
      derivative_C,add_zero,one_mul]
  rw [he,coeff_derivative]
  refine dvd_mul_of_dvd_left ((pow_dvd_pow π ?_).trans (hp (j+1))) _
  rw [Nat.succ_mul]
  omega
theorem x_contact (hu : 0 < u) (hp : ∀ i, π^(t-i*u) ∣ (taylor y q).coeff i) (j : ℕ) :
    π^(t-u-j*u) ∣ (taylor y (byCoeff (speed A) q)).coeff j := by
  rw [eq_sub_iff_add_eq.mpr (translated q y).symm,coeff_sub,byCoeff_at,speed_eq,coeff_mul_C]
  exact dvd_sub ((pow_dvd_pow π (by omega : t-u-j*u ≤ t-j*u-1)).trans
    (pow_sub_one_dvd_derivative_of_pow_dvd (hp j))) (dvd_mul_of_dvd_left (y_contact hp j) _)
theorem restore (hp : ∀ i, π^(t-i*u) ∣ (taylor y q).coeff i) (j : ℕ) :
    π^(t-j*u) ∣ (taylor y (C l*q)).coeff j := by
  rw [taylor_mul,taylor_C,coeff_C_mul]
  exact dvd_mul_of_dvd_right (hp j) _
theorem target (hp : ∀ i, π^(t-i*u) ∣ (taylor y q).coeff i)
    (j : ℕ) : π^(t-j*u) ∣ (taylor y ((Polynomial.X-C U)*q)).coeff j := by
  rw [taylor_mul,map_sub,taylor_X,taylor_C,add_sub_assoc,←map_sub,add_mul,coeff_add]
  apply dvd_add
  · cases j with
    | zero => simp
    | succ j =>
      rw [coeff_X_mul]
      refine (pow_dvd_pow π ?_).trans (hp j)
      rw [Nat.succ_mul]
      omega
  rw [coeff_C_mul]
  exact dvd_mul_of_dvd_right (hp j) _
theorem lifted {B : Type*} [CommRing B] {p : B[X]} {v b : B} (j : ℕ)
    (hp : b^(t-j*u) ∣ (taylor v p).coeff j) :
    (C b)^(t-j*u) ∣ (taylor (C v) (p.map C)).coeff j := by
  rw [← map_taylor,coeff_map,← map_pow]
  exact map_dvd C hp
theorem rows {B : Type*} [CommRing B] {a b c : B[X]} {r v : B}
    (ha : ∀ i, r^(t-i*u) ∣ (taylor v a).coeff i)
    (hb : ∀ i, r^(t-i*u) ∣ (taylor v b).coeff i)
    (hc : ∀ i, r^(t-i*u) ∣ (taylor v c).coeff i) (j : ℕ) :
    (C r)^(t-j*u) ∣ (taylor (C v) (cubic a b c 0)).coeff j := by
  simp only [cubic,Polynomial.map_zero,zero_mul,add_zero,map_add,taylor_mul,taylor_C,
    coeff_add,coeff_mul_C]
  exact dvd_add (dvd_add (lifted j (ha j)) (dvd_mul_of_dvd_left (lifted j (hb j)) _))
    (dvd_mul_of_dvd_left (lifted j (hc j)) _)
theorem local_charge [IsDomain A] (he : q.natDegree = m) (hm : 0 < m) (hu : 0 < u)
    (hp : ∀ i, π^(t-i*u) ∣ (taylor y q).coeff i) :
    C (π^(2*m*t-m*(m+1)*u)) ∣ seed m l U q := by
  have hd := natDegree_derivative_le q
  rw [he] at hd
  have he' := (natDegree_map_eq_of_injective C_injective q).trans he
  have hc : (cubic ((Polynomial.X-C U)*derivative q) (C l*byCoeff (speed A) q)
      (C l*derivative q) 0).natDegree ≤ m := by
    apply cubic_le
    · apply natDegree_mul_le.trans
      rw [natDegree_X_sub_C]
      omega
    · exact (natDegree_C_mul_le ..).trans ((byCoeff_le _ _).trans_eq he)
    · exact (natDegree_C_mul_le ..).trans (hd.trans (Nat.sub_le ..))
    simp
  rw [seed,probe,output,← Tangent.shift he' hc (C y),map_pow]
  exact weighted_resultant (fun j => lifted j (hp j))
    (rows (target (y_contact hp)) (restore (x_contact hu hp)) (restore (y_contact hp))) m
end Koala73.Polar.Pin71
end
end

/- PinWarp71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Polynomial ScaleBoard
open scoped Polynomial Classical
variable {F : Type*} [Field F] {q : Polynomial (Polynomial F)} {c : F}
    {E d s : ℕ} {f π τ : F[X]}
theorem warp_dvd_power (hn : π ≠ 0) (hf : f.natDegree ≤ E) (hh : π^s ∣ f) :
    (warp π.natDegree c π)^s ∣ warp E c f := by
  by_cases hz : f = 0
  · rw [hz, warp_zero]
    exact dvd_zero _
  obtain ⟨g,hg⟩ := hh
  have hgn : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hz)
  rw [hg,natDegree_mul (pow_ne_zero s hn) hgn,natDegree_pow] at hf
  have hx := warp_mul (c:=c) (f:=π^s) (E:=s*π.natDegree)
    (by rw [natDegree_pow]) (show g.natDegree ≤ E-s*π.natDegree by omega)
  rw [Nat.add_sub_of_le (by omega : s*π.natDegree ≤ E),warp_pow le_rfl] at hx
  rw [hg,hx]
  exact dvd_mul_right _ _
theorem warp_contact (hn : π ≠ 0) (hq : Fit q E d) (hf : f.natDegree ≤ d)
    (i : ℕ) (hh : π^s ∣ (taylor f q).coeff i) :
    (warp π.natDegree c π)^s ∣ (taylor (warp d c f) (shift E d c q)).coeff i := by
  rw [shift_taylor hq i hf]
  apply warp_dvd_power hn _ hh
  rw [taylor_coeff]
  exact (fit_hasse hq i).eval_le hf
theorem warp_top (hc : eval c π ≠ 0) :
    (warp π.natDegree c π).natDegree = π.natDegree := by
  refine le_antisymm (warp_deg le_rfl) ?_
  apply le_natDegree_of_ne_zero
  rwa [warp_lead]
theorem warp_origin (hπ : π ≠ 0) (c : F) :
    IsCoprime (warp π.natDegree c π) (Polynomial.X : F[X]) := by
  apply IsCoprime.symm
  apply prime_X.coprime_iff_not_dvd.mpr
  rw [ X_dvd_iff,warp,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero]
  have hn : taylor c π ≠ 0 := fun hz => hπ (taylor_injective c (hz.trans (map_zero _).symm))
  have ha := leadingCoeff_ne_zero.mpr hn
  rwa [leadingCoeff,natDegree_taylor] at ha
theorem warp_sep (hπ : π ≠ 0) (hτ : τ ≠ 0) (hh : IsCoprime π τ) (c : F) :
    IsCoprime (warp π.natDegree c π) (warp τ.natDegree c τ) := by
  obtain ⟨a,b,he⟩ := hh
  let N := max (a*π).natDegree (b*τ).natDegree
  have hn : IsCoprime (warp π.natDegree c π) (warp N c 1) := by
    rw [show warp N c 1 = Polynomial.X ^ N by rw [warp, taylor_one, map_one, reflect_one]]
    exact (warp_origin hπ c).pow_right
  have h₁ : warp π.natDegree c π ∣ warp N c (a*π) := by
    simpa only [pow_one] using warp_dvd_power (s:=1) (c:=c) (E:=N) (f:=a*π) hπ
      (le_max_left _ _) (by rw [pow_one]; exact dvd_mul_left _ _)
  have h₂ : warp τ.natDegree c τ ∣ warp N c (b*τ) := by
    simpa only [pow_one] using warp_dvd_power (s:=1) (c:=c) (E:=N) (f:=b*τ) hτ
      (le_max_right _ _) (by rw [pow_one]; exact dvd_mul_left _ _)
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  rw [← he,warp_add,hu,hv] at hn
  exact hn.of_mul_add_left_right.of_mul_right_left
end Koala73.Polar.Pin71
end
end

/- PinLift71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable {F : Type*} [Field F] {m p d n E e H M A k : ℕ} {s S t : Finset F}
    {q : Polynomial (Polynomial (Polynomial F))} {U : F[X]} {f g : F → F[X]} {c : F}
    {P Q : Post F} {w w' : ℕ}
theorem swap_eval (R : Polynomial (Polynomial F)) (z : F) :
    eval (C z) (Bivariate.swap R) = R.map (evalRingHom z) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,eval_add,hp,hq,Polynomial.map_add]
  | monomial n p =>
    rw [Bivariate.swap_monomial,eval_mul,eval_C,eval_map,map_monomial,coe_evalRingHom]
    simp [eval₂_at_apply,← C_mul_X_pow_eq_monomial]
theorem fixed_polynomial {R : Polynomial (Polynomial F)} {D : F[X]}
    (hh : narrow R H) (hs : H < s.card) (hd : ∀ z ∈ s, D ∣ R.map (evalRingHom z)) :
    D.map C ∣ R := by
  suffices h : Bivariate.swap (D.map C) ∣ Bivariate.swap R by
    obtain ⟨G,hG⟩ := h
    exact ⟨Bivariate.swap.symm G,Bivariate.swap.injective (by rw [map_mul,
      AlgEquiv.apply_symm_apply,hG])⟩
  rw [Bivariate.swap_map_C,C_dvd_iff_dvd_coeff]
  apply interpolate_dvd ((axis_bound.mpr hh).trans_lt hs)
  simpa only [swap_eval] using hd
theorem content_of_specialization {π : F[X]}
    (he : q.natDegree = k) (hk : 0 < k)
    (hh : ∀ i, narrow (q.coeff i) H) (hs : (2*k+1)*H < t.card)
    (hd : ∀ z ∈ t, (specialize q z).natDegree = k →
      C π ∣ seed k (nodes S) U (specialize q z)) :
    π.map C ∣ (board k S U q).content := by
  let s := t.filter fun z => ¬ (q.coeff k).map (evalRingHom z) = 0
  have hkn : q.coeff k ≠ 0 := by
    rw [← he,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr fun h => hk.ne (by rwa [h,natDegree_zero] at he)
  have hcard : 2*k*H < s.card := by
    have hf := (hh k).few hkn t
    have hc := card_filter_add_card_filter_not (s:=t)
      (fun z => (q.coeff k).map (evalRingHom z) = 0)
    rw [add_mul,one_mul] at hs
    unfold s
    omega
  have hz : ∀ i, narrow ((board k S U q).coeff i) (2*k*H) :=
    seed_height (m:=k) (Size.deg F) (constant_height (nodes S)) (constant_height U) hh
  apply dvd_content_iff_C_dvd.mpr
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply fixed_polynomial (hz i) hcard
  intro z hz'
  obtain ⟨ht,hn⟩ := mem_filter.mp hz'
  have hkn' : (specialize q z).natDegree = k := by
    apply le_antisymm (natDegree_map_le.trans_eq he)
    apply le_natDegree_of_ne_zero
    rw [coeff_map]
    exact hn
  have h : C π ∣ specialize (board k S U q) z := by
    rw [read_board,← seed_eq]
    exact hd z ht hkn'
  have hi := (C_dvd_iff_dvd_coeff _ _).mp h i
  rw [specialize,coeff_map] at hi
  exact hi
end Koala73.Polar.Pin71
end
end

/- PinBoard71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable {F : Type*} [Field F] {m p d n E e H M A k : ℕ} {s S t : Finset F}
    {q : Polynomial (Polynomial (Polynomial F))} {U : F[X]} {f g : F → F[X]} {c : F}
    {P Q : Post F} {w w' : ℕ}
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def exponent (P Q : Post F) (q : Tri) (k : ℕ) (j : F[X]) :=
  2*k*ord (j.map C) (side P Q j).β (depth (P.D*Q.D) j) (adjust (side P Q j).α q)
    - k*(k+1)*depth (P.D*Q.D) j
theorem at_pole {S' : Finset F} {U' j : F[X]}
    (hp : Works P w S t g) (hq : Works Q w' S t g) (hc : IsCoprime P.D Q.D)
    (hg : ∀ z ∈ t, (g z).natDegree ≤ d)
    (he : q.natDegree = k) (hk : 0 < k) (ht : k < t.card)
    (hfit : Fit q E d) (hh : ∀ i, narrow ((shift E d (C c) q).coeff i) H)
    (hs : (2*k+1)*H < t.card) (hj : j ∈ poles (P.D*Q.D)) :
    ((warp j.natDegree c j).map C)^(exponent P Q q k j) ∣
      (board k S' U' (shift E d (C c) q)).content := by
  let u := depth (P.D*Q.D) j
  have hu : 0 < u := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hj)
  have hj' := side_dvd hp.nonzero hq.nonzero hc hj
  have hj'' : j ∣ (side P Q j).D := (dvd_pow_self _ hu.ne').trans hj'
  have hjn : j ≠ 0 := ((poles_sep (mul_ne_zero hp.nonzero hq.nonzero)
      (hp.free.mul_left hq.free)).prime j hj).ne_zero
  have hsides : ∃ w, Works (side P Q j) w S t g := by
    unfold side
    split
    · exact ⟨_,hp⟩
    exact ⟨_,hq⟩
  obtain ⟨w,hw⟩ := hsides
  rw [← Polynomial.map_pow]
  apply content_of_specialization (shift_deg.trans he) hk hh hs
  intro z hz hdeg
  apply local_charge (y:=warp d c (g z)) hdeg hk hu
  intro i
  rw [specialize,shift_map,coe_evalRingHom,eval_C]
  apply warp_contact hjn (hfit.mapping (evalRingHom z)) (hg z hz)
  exact pin_coeff hjn ((hw.clean z hz).of_isCoprime_of_dvd_left hj'')
    (hj'.trans (hw.residue z hz)) (he.trans_lt ht) i
end Koala73.Polar.Pin71
end
end

/- PinDegree71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset
open Polynomial ScaleProfile
open scoped Polynomial Classical
variable {F : Type*} [Field F] {S : Finset F} {c : F} {J : Finset F[X]}
  {t : F → ℕ} {p : F[X] → ℕ} {G : Polynomial (Polynomial F)}
local notation "τ" => (Polynomial.X : F[X])
theorem warp_cross {i : F} {j : F[X]} (hi : i ≠ c)
    (h : IsCoprime (τ-C i) j) :
    IsCoprime (τ-C ((i-c)⁻¹)) (warp j.natDegree c j) := by
  apply (prime_X_sub_C _).coprime_iff_not_dvd.mpr
  intro hd
  have hz : eval ((i-c)⁻¹) (warp j.natDegree c j) = 0 := dvd_iff_isRoot.mp hd
  apply (prime_X_sub_C _).coprime_iff_not_dvd.mp h
  apply dvd_iff_isRoot.mpr
  change eval i j = 0
  rw [← warp_at le_rfl hi,hz,zero_mul]
theorem warp_polynomial {g : F[X]} (h : Separate S id J id) (hc : c ∉ S)
    (hv : ∀ j ∈ J, eval c j ≠ 0) (hg : g ≠ 0)
    (hs : ∀ i ∈ S, (τ-C ((i-c)⁻¹))^(t i) ∣ g)
    (hp : ∀ j ∈ J, (warp j.natDegree c j)^(p j) ∣ g) :
    (∑ i ∈ S, t i) + ∑ j ∈ J, j.natDegree * p j ≤ g.natDegree := by
  have hl : IsCoprime (∏ i ∈ S, (τ-C ((i-c)⁻¹))^(t i))
      (∏ j ∈ J, (warp j.natDegree c j)^(p j)) :=
    IsCoprime.prod_left fun i hi => IsCoprime.prod_right fun j hj =>
      (warp_cross (i:=i) (c:=c) (j:=j) (fun e => hc (e ▸ hi)) (h.cross i hi j hj)).pow
  have hx : (∏ i ∈ S, (τ-C ((i-c)⁻¹))^(t i)) ∣ g := by
    refine Finset.prod_dvd_of_coprime ?_ hs
    intro i _ k _ hne
    have hij : (i-c)⁻¹ ≠ (k-c)⁻¹ := fun he =>
      hne (sub_left_injective (inv_injective he))
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
  have hy : (∏ j ∈ J, (warp j.natDegree c j)^(p j)) ∣ g :=
    Finset.prod_dvd_of_coprime (fun i hi j hj hn =>
      (warp_sep (h.prime i hi).ne_zero (h.prime j hj).ne_zero (h.pair i hi j hj hn) c).pow) hp
  have hu := natDegree_le_of_dvd (hl.mul_dvd hx hy) hg
  have hs' (i) (_ : i ∈ S) := pow_ne_zero (t i) (X_sub_C_ne_zero ((i-c)⁻¹))
  have hp' (j) (hj : j ∈ J) : (warp j.natDegree c j)^(p j) ≠ 0 :=
    pow_ne_zero _ (fun he => (h.prime j hj).ne_zero
      (warp_inj _ _ (he.trans (warp_zero c j.natDegree).symm)))
  rw [natDegree_mul (prod_ne_zero_iff.mpr hs') (prod_ne_zero_iff.mpr hp'),
    natDegree_prod _ _ hs',natDegree_prod _ _ hp'] at hu
  refine le_trans ?_ hu
  apply Nat.add_le_add
  · exact sum_le_sum (fun i _ => by rw [natDegree_pow,natDegree_X_sub_C,mul_one])
  exact sum_le_sum (fun j hj => by rw [natDegree_pow,warp_top (hv j hj),mul_comm])
theorem warp_degree (h : Separate S id J id) (hc : c ∉ S)
    (hv : ∀ j ∈ J, eval c j ≠ 0) (hg : G ≠ 0)
    (hs : ∀ i ∈ S, (Polynomial.X-C (C ((i-c)⁻¹)))^(t i) ∣ G)
    (hp : ∀ j ∈ J, ((warp j.natDegree c j).map C)^(p j) ∣ G) :
    (∑ i ∈ S, t i) + ∑ j ∈ J, j.natDegree * p j ≤ G.natDegree := by
  let a := (Bivariate.swap G).natDegree
  have hn : (Bivariate.swap G).coeff a ≠ 0 := by
    rw [show a = _ from rfl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hg)
  have hh : ((Bivariate.swap G).coeff a).natDegree ≤ G.natDegree := by
    apply (axis_bound (q:=Bivariate.swap G)).mp
    exact le_of_eq (congrArg natDegree (Bivariate.swap.symm_apply_apply G))
  apply le_trans _ hh
  refine warp_polynomial h hc hv hn ?_ (fun j hj => lift_column (hp j hj) a)
  intro i hi
  apply lift_column
  rw [Polynomial.map_sub,map_X,map_C]
  exact hs i hi
end Koala73.Polar.Pin71
end
end

/- PinCharge71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable {F : Type*} [Field F] {m p d n E e H M A k : ℕ} {s S t : Finset F}
    {q : Polynomial (Polynomial (Polynomial F))} {U : F[X]} {f g : F → F[X]} {c : F}
    {P Q : Post F} {w w' : ℕ}
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def charge (S : Finset F) (U : F[X]) (P Q : Post F) (q : Tri) (k : ℕ) :=
  (∑ x ∈ S, ScaleBoard.contact q x (U.eval x)^2) +
    ∑ j ∈ poles (P.D*Q.D), j.natDegree * exponent P Q q k j
theorem charge_mass (hp : P.D ≠ 0) (hq : Q.D ≠ 0) (he : Q.D.natDegree = P.D.natDegree) :
    (∑ x ∈ S, ScaleBoard.contact q x (U.eval x)^2) + 2*k*ScaleProfile.mass P Q q ≤
      charge S U P Q q k + 2*P.D.natDegree*k*(k+1) := by
  have hd := depth_sum (mul_ne_zero hp hq)
  rw [natDegree_mul hp hq,he,← two_mul] at hd
  rw [charge, add_assoc,← hd,ScaleProfile.mass,contactMass,mul_sum,sum_mul,sum_mul,← sum_add_distrib]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro j hj
  simp only [id_eq]
  rw [mul_left_comm (2*k),mul_assoc j.natDegree _ k,mul_assoc j.natDegree _ (k+1),← mul_add]
  apply Nat.mul_le_mul_left
  rw [exponent, mul_assoc (depth (P.D * Q.D) j), mul_comm (depth (P.D * Q.D) j)]
  omega
theorem charge_move {S' : Finset F} {U' : F[X]}
    (hp : Works P w S t g) (hq : Works Q w' S t g) (hcop : IsCoprime P.D Q.D)
    (hg : ∀ z ∈ t, (g z).natDegree ≤ d)
    (hh : ∀ i, narrow ((shift E d (C c) q).coeff i) H)
    (hroom : (2*k+1)*H < t.card) (ht : k < t.card)
    (hv : eval c (P.D*Q.D) ≠ 0)
    (hc : c ∉ S) (he : q.natDegree = k) (hm : 0 < k)
    (hx : Fit q E d) (hprim : q.IsPrimitive)
    (hs : ∀ x ∈ S, (x-c)⁻¹ ∈ S') (hu : ∀ x ∈ S, U'.eval ((x-c)⁻¹) = U.eval x / (x-c)^d)
    (hn : board k S' U' (shift E d (C c) q) ≠ 0) :
    charge S U P Q q k ≤ (board k S' U' (shift E d (C c) q)).content.natDegree := by
  have hq' : q ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at he
    exact hm.ne he
  have hgood (j : F[X]) (hj : j ∈ poles (P.D*Q.D)) : eval c j ≠ 0 := by
    obtain ⟨r,hr⟩ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
      (Multiset.mem_toFinset.mp hj)
    rw [hr,eval_mul] at hv
    exact left_ne_zero_of_mul hv
  unfold charge
  apply warp_degree (t:=fun i=>ScaleBoard.contact q i (U.eval i)^2) (p:=exponent P Q q k) (poles_sep (mul_ne_zero hp.nonzero hq.nonzero) (hp.free.mul_left hq.free))
    hc hgood (mt content_eq_zero_iff.mp hn)
  · intro x h
    refine at_site (shift_deg.trans he) hm ?_ (hs x h) (hu x h) ?_
    · simpa only [ScaleBoard.contact,he,mul_one] using
        ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
    intro j
    have hs' := contact_shift (y:=U.eval x) (show x ≠ c by intro h'; exact hc (h' ▸ h)) hx hq'
    apply dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_right hs' j))
    simpa only [ScaleBoard.contact,mul_one] using
      ord_coeff (P:=shift E d (C c) q) (u:=1) (y:=C (C (U.eval x / (x-c)^d)))
        (prime_X_sub_C (C ((x-c)⁻¹))) j
  exact fun j hj => at_pole hp hq hcop hg he hm ht hx hh hroom hj
end Koala73.Polar.Pin71
end
end
