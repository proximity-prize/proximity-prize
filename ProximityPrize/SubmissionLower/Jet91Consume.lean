import ProximityPrize.SubmissionLower.Jet91Tariff
import ProximityPrize.SubmissionLower.Jet91Support

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Proof07.Retained
noncomputable section
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.Subcase2b
open Part41 (bank chart)
open Part19 (Messages6979)
open K1 (K)
open Finset
open scoped Classical
open Solve12.Tight (price bound blend blend_mono)
open Solve12 (chart_mono chart_valid)
open Jet91 (priceZ caps delta)
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable (D:Retained hm)

def Budget91 : Prop := ∀ g p q:Shape, g.j ≤ g.b → 3*g.t+3 ≤ g.j → 2 ≤ g.t →
    p.j ≤ 2*p.b+p.t → 3*p.t ≤ p.j → q.j ≤ q.b → 3*q.t ≤ q.j →
    1920*PolyCycle91.mixedDegree (Jet91.forms (delta g) 1 (caps g p q)) ⊥ Finset.univ ≤
    ((priceZ (delta g) (caps g p q)).toNat : ℚ)

theorem mixed91 (hbudget:Budget91) (S:Finset Surface) (hS:S⊆D.T)
    (c:Shape) (hc:Part41.CommonChart D.data S c)
    (f q:GenJets) (hf:f≠0) (hq:q≠0) (hrel:IsRelPrime f q)
    (hbo:InBox (shape4 q) bank) :
    1920 * (∑ i∈S,D.data.v i f * D.data.v i q * D.data.w i) ≤ price c (shape4 f):=by
  unfold price
  split
  · rw [← Proof08.naturalCost_eq]
    exact D.mixed89 S hS c hc f q hf hq hrel bank hbo (by decide) (by decide)
  rename_i h
  obtain ⟨hb,ht,hj,g,hg,hgt,hgp,hbox,hh⟩:=hc
  have hmem («Z» :Site) (hZ: «Z» ∈ S.image D.over):g ∈ «Z».comap genToGeo:=by
    obtain ⟨P,hP,rfl⟩:=mem_image.mp hZ
    rw [D.back P (hS hP)]
    exact hh P hP
  have hgood («Z» :Site) (hZ: «Z» ∈ S.image D.over) :
      Nonempty (GoodSurface79 hm «Z» (D.bin («Z».comap genToGeo))):=by
    obtain ⟨P,hP,rfl⟩:=mem_image.mp hZ
    rw [D.back P (hS hP)]
    exact ⟨D.good P (hS hP)⟩

  have he:=bent_mixed_weighted_raw91 hm (S.image D.over) (fun «Z» => D.bin («Z».comap genToGeo))
    (fun «Z» hZ => Classical.choice (hgood «Z» hZ))
    c g hg hgt hgp hmem hbox hb (by omega) hj f q hf hq hrel (shape4 f) bank ⟨le_rfl,le_rfl,le_rfl⟩ hbo
    _ (hbudget _ _ _ hb hj (by omega) (index_range f).1 (index_range f).2
      (by decide) (by decide)) Jet91.exists_support
  rw [sum_image (D.over_inj.mono hS)] at he
  refine le_trans ?_ he
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum fun P hP => by rw [D.back P (hS hP)]; exact le_rfl

theorem window91 (hbudget:Budget91) {S:Finset Surface} (hS:S⊆D.T)
    {r x:Shape} (hx:Eligible r x) (hc:Part41.CommonChart D.data S (coverChart r x))
    {f q:GenJets} (hf:f≠0) (hq:q≠0) (hrel:IsRelPrime f q)
    (hbo:InBox (shape4 q) bank) :
    2*(1920 * (∑ i∈S,D.data.v i f * D.data.v i q * D.data.w i)) ≤
      Solve12.Tight.item r x (shape4 f):=by
  refine le_csInf ⟨_,x.b,x.j,le_rfl,le_rfl,rfl⟩ ?_
  rintro _ ⟨b,j,hb,hj,rfl⟩
  let z := if x.t = 0 then ⟨b+1,j+1,1⟩ else (⟨b,j,min r.t (j/3)⟩:Shape)
  have he : InBox (coverBox r x) z := by
    unfold z coverBox
    split
    · exact ⟨Nat.succ_le_succ hb,Nat.succ_le_succ hj,le_rfl⟩
    · exact ⟨hb,hj,min_le_min le_rfl (Nat.div_le_div_right hj)⟩
  have hh : Part41.CommonChart D.data S (chart z) := by
    obtain ⟨_,ht,_,g,hg,hgt,hgp,hbox,hh⟩:=hc
    have hu := chart_mono he
    have hz := chart_valid (s:=z) (ht.trans he.2.2)
    exact ⟨hz.1,hz.2.1,hz.2.2,g,hg,hgt,hgp,⟨hbox.1.trans hu.1,
      hbox.2.1.trans hu.2.1,hbox.2.2.trans hu.2.2⟩,hh⟩

  have he' := D.mixed91 hbudget S hS (chart z) hh f q hf hq hrel hbo
  rw [Solve12.Tight.price_eq] at he'
  refine ((Nat.mul_le_mul_left 2 he').trans (Solve12.Tight.signed_le (index_range f) _)).trans ?_
  apply blend_mono
  have hh' (a : Shape) : (Solve12.Tight.signed (chart z) a).toNat ≤ bound r b j a := by
    rw [← Solve12.Tight.price_eq]
    unfold z bound
    simp only [Solve12.Tight.fast_eq]
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact ⟨hh' _,hh' _,hh' _⟩

theorem price91 (hbudget:Budget91) {r v:Shape} (pack:Solve12.Tight.Packing r v)
    (A:Finset GenJets) (part:GenJets → Finset Surface)
    (fit:FitsRoot A shape4 r)
    (hcover:D.T = A.biUnion part) (hdis: (A:Set GenJets).PairwiseDisjoint part)
    (hc:∀ z ∈ A,Part41.CommonChart D.data (part z) (coverChart r (shape4 z)))
    {f q:GenJets} (hf:f ≠ 0) (hq:q ≠ 0) (hrel:IsRelPrime f q)
    {u:ℕ} (hbo:InBox (shape4 q) Part41.bank) (hr:Part41.OnAll D.data u q) :
    1920*u*Part41.mass D.data D.T f ≤ dot v (shape4 f):=by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2)
  refine le_trans ?_ (Solve12.Tight.pair_sum A _ fit (pack (index_range f)))
  unfold Part41.mass
  rw [hcover,Finset.sum_biUnion hdis,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  have hsub:part z ⊆ D.T:=by
    rw [hcover]
    exact fun _ hi => Finset.mem_biUnion.mpr ⟨z,hz,hi⟩
  refine le_trans ?_ (D.window91 hbudget hsub (fit.valid z hz) (hc z hz) hf hq hrel hbo)
  apply Nat.mul_le_mul_left
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← mul_assoc,mul_comm u]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (D.data.order i (hsub hi) u q hq (hr i (hsub hi))))

end
end Koala6979.Proof07.Retained
