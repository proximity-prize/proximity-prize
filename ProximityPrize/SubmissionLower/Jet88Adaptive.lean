import ProximityPrize.SubmissionLower.Jet88Tests

noncomputable section
namespace Research6969.Jet88
open MvPolynomial
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 1500000

open Research6966 _root_.Research6966.NonlinearMarkRows _root_.Research6966.NonlinearMarkDegrees
open K1_14 (Equation Jet FX atX)
open K1 (K I p node)
open scoped Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 7000

open Finset
def price (n d A:ℕ) : ℚ := (n:ℚ)*(d+1)/A
theorem ratio {n d A l:ℕ} (dp:0<d) (gap:d<A) (ld:l≤d) :
    ((n-l:ℕ):ℚ)*((d-l+1:ℕ):ℚ)≤price n d A*(A-l:ℕ) := by
  have apos : (0:ℚ)<A := by exact_mod_cast dp.trans gap
  dsimp [price]
  rw [div_mul_eq_mul_div,le_div_iff₀ apos]
  suffices h:(n-l)*(d-l+1)*A≤n*(d+1)*(A-l) by exact_mod_cast h
  have scaled : (d-l+1)*A≤(d+1)*(A-l) := by
    rw [show d-l+1=d+1-l by omega,Nat.sub_mul,Nat.mul_sub]
    apply Nat.sub_le_sub_left
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left l (show d+1≤A from gap)
  calc (n-l)*(d-l+1)*A = (n-l)*((d-l+1)*A) := by ring
    _ ≤ n*((d+1)*(A-l)) := Nat.mul_le_mul (Nat.sub_le ..) scaled
    _ = _ := by ring

abbrev Coordinates (r u:ℕ) := pts 1 r u → FX

/-- Common-node counting for a bounded-degree readout in any one fixed embedding. -/
theorem supplies_from_nodes {σ:Type*} {d agreement:ℕ} (dp:0<d) (gap:d<agreement)
    (W:Finset (σ→FX)) (words:(σ→FX)→Polynomial K) (received:I→K)
    (distinct:Set.InjOn words (W:Set _)) (degree:∀ x∈W,(words x).natDegree≤d)
    (enough:∀ x∈W,agreement≤(univ.filter (fun i=>(words x).eval (K1.node i)=received i)).card)
    (make:∀ (sites:Finset I) (t:ℕ), d≤sites.card+t → t≤d → ∀ i:I,
      ∃ cut:MvPolynomial σ FX, cut.totalDegree≤t+1 ∧
        ∀ x∈W,(∀ k∈sites,(words x).eval (K1.node k)=received k) →
        (aeval x cut=0 ↔ (words x).eval (K1.node i)=received i)) :
    AdaptiveIncidence.Tests (ι:=I) W (price (Fintype.card I) d agreement) := by
  classical
  intro T sub large
  let sites:Finset I:=univ.filter (fun i=>∀ x∈T,(words x).eval (K1.node i)=received i)
  have common {x} (hx:x∈T) (i) (hi:i∈sites) : (words x).eval (K1.node i)=received i :=
    (mem_filter.mp hi).2 x hx
  obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp large
  have diff : words x ≠ words y := fun eq=>ne (distinct (sub hx) (sub hy) eq)
  have ld : sites.card≤d :=
    KnownGraphShortening.common_card_le sites ProximityPrize.Benchmark.IRSProfile.domain.injective diff
      (fun i hi=>(common hx i hi).trans (common hy i hi).symm) (degree y (sub hy)) (degree x (sub hx))
  let t:=d-sites.card
  have short : d≤sites.card+t := by dsimp [t];omega
  choose cut bound detect using fun i=>make sites t short (Nat.sub_le ..) i
  have actual {x} (hx:x∈T) (i:I) : aeval x (cut i)=0 ↔ (words x).eval (K1.node i)=received i :=
    detect i x (sub hx) (common hx)
  refine ⟨sitesᶜ,agreement-sites.card,t+1,cut,by omega,?_,?_,?_⟩
  · rw [card_compl]
    exact ratio dp gap ld
  · intro i hi
    have no:=mem_compl.mp hi
    have ex : ∃ x∈T,(words x).eval (K1.node i)≠received i := by
      by_contra! same
      exact no (mem_filter.mpr ⟨mem_univ i,same⟩)
    obtain ⟨x,hx,miss⟩:=ex
    exact ⟨bound i,x,hx,fun zero=>miss ((actual hx i).mp zero)⟩
  · intro x hx
    let hits:Finset I:=univ.filter (fun i=>(words x).eval (K1.node i)=received i)
    have required : agreement≤hits.card:=enough x (sub hx)
    have h : hits.card≤(hits \ sites).card+sites.card:=card_le_card_sdiff_add_card
    have left : agreement-sites.card≤(hits \ sites).card:=Nat.sub_le_of_le_add (required.trans h)
    apply left.trans
    apply card_le_card
    intro i hi
    obtain ⟨yes,no⟩:=mem_sdiff.mp hi
    apply (@Finset.mem_filter I (fun j=>aeval x (cut j)=0)
      (fun _=>Classical.propDecidable _) sitesᶜ i).mpr
    exact ⟨mem_compl.mpr no,(actual hx i).mpr (mem_filter.mp yes).2⟩

/-- Every finite subset of genuine regular marked words supplies the proper
cuts needed by the dimension induction, with price n*(d+1)/agreement. -/
theorem supplies_tests {r u d agreement:ℕ} (rp:1≤r) (dp:0<d) (gap:d<agreement) (tame:d<p)
    (A B:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:cap (fun _=>1) u A) (bz:cap (fun _=>1) u B)
    (W:Finset (Coordinates r u)) (words:Coordinates r u→Polynomial K)
    (params:Coordinates r u→Fin 2→FX) (received:I→K)
    (original:∀ x∈W,x=monomialPoint (pts 1 r u)
      (node88 (params x) (atX (words x))))
    (distinct:Set.InjOn words (W:Set _)) (degree:∀ x∈W,(words x).natDegree≤d)
    (fixed:∀ x∈W,∀ j,Differential.deriv (params x j)=0)
    (law:∀ x∈W,evaluate (params x) (atX (words x)) A * atX (words x).derivative =
      evaluate (params x) (atX (words x)) B)
    (regular:∀ x∈W,evaluate (params x) (atX (words x)) A≠0)
    (enough:∀ x∈W,agreement≤(univ.filter (fun i=> (words x).eval (K1.node i)=received i)).card) :
    AdaptiveIncidence.Tests (ι:=I) W (price (Fintype.card I) d agreement) := by
  apply supplies_from_nodes dp gap W words received distinct degree enough
  intro sites t short td i
  obtain ⟨cut,bound,detect⟩:=exists_test sites received d t short
    (td.trans_lt tame) rp A B ay byDeg az bz i
  refine ⟨cut,bound,?_⟩
  intro x hx common
  have eq:=detect (params x) (words x) (fixed x hx) (degree x hx) common (law x hx) (regular x hx)
  rwa [← original x hx] at eq

end Research6969.Jet88
