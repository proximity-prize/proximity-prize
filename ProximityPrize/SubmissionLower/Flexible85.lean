import ProximityPrize.SubmissionLower.Proof07Companion
import ProximityPrize.SubmissionLower.LowFactors6979

/-! A retained prime forces a surviving quotient in each layer whose
preceding rank sum is too small. The common equation is chosen from
that quotient, before the tariff is evaluated. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
namespace Koala6979.Solve12
noncomputable section
open Finset Join03
open P1 (K)
open K1_13 (Shape InBox Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Part19 (Messages6979)
open scoped Classical BigOperators

local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p

variable {w:Word} {Γ:Finset K} {s:Messages} {hm:Messages6979 w Γ s}

def ord85 (n:ℕ):ℕ:=if n=0 then 439 else n+8
def box85 (z:Shape) (n:ℕ):Shape:=
  Part41.residual ⟨z.b,z.j,1⟩ (if n=0 then 439 else n+1)
def root85 (z:Shape) (n:ℕ):Shape:=
  let r:=Part41.blockBox (box85 z n) ((2*K1.p+ord85 n-1)/ord85 n)
  ⟨r.b,r.j,min r.t (r.j/3)⟩

private theorem eq85 {H:Head w} (D:Proof07.Retained hm)
    (branches:∀ P ∈ D.T, Branch w P) (avoid:∀ P ∈ D.T,H.product ∉ P)
    (ne:D.T.Nonempty) (ht:1 ≤ (shape4 H.product).t) (n:ℕ)
    (short:n=0 ∨ Part27.prefixBound (shape4 H.product).b (shape4 H.product).j n < Part27.mass ∨ n ≤ 482) :
    ∃ W:Jets,W≠0 ∧ InBox (shape4 W) (box85 (shape4 H.product) n) ∧
      Part41.OnAll D.data (ord85 n) W:=by
  by_cases hn:n=0
  · subst n
    have hh:InBox ⟨1,3,1⟩ (shape4 H.product):=by
      have:=Proof07.index_range H.product
      refine ⟨?_,?_,ht⟩ <;> dsimp only <;> omega
    obtain ⟨W,_,hw,hb,ho,_⟩:=divided_blocks (fun P => (D.bin P).card) branches H hh avoid
    refine ⟨W,hw,⟨hb.1,hb.2.1,hb.2.2.trans ?_⟩,ho⟩
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left 439 ht) 4320
  have sh2:=short.resolve_left hn
  obtain ⟨P,hP⟩:=ne
  have hs:=shape_eq H.product
  rw [hs.2.2] at ht
  let L:=prefixLayers H.early H.ne ht branches avoid
  have hex : ∃ Q ∈ L.residual n, Q ≠ 0 ∧
      Part27.Fits (Part27.totalCap - (n + 1) * Part27.wd Part27.grade H.product)
        (Part27.indexCap - (n + 1) * Part27.wd Part27.idx H.product)
        (Part27.lastCap - (n + 1) * Part27.lastDebit (Part27.wd Part27.grade H.product) (Part27.wd Part27.idx H.product)) Q := by
    rcases sh2 with sh | hle
    · rw [hs.1,hs.2.1] at sh
      obtain ⟨Q,hQ,hne,_,hf,_⟩:=L.extract_prefix hP (D.free _ hP) sh
      exact ⟨Q,hQ,hne,hf⟩
    · obtain ⟨Q,hQ,hne,_,hf,_⟩:=L.extract_prefix_strong (M := 948759480748693077) (n := n)
        ⟨92299, full_shifted_mass w⟩ (by unfold Part27.sourceSize; omega)
      exact ⟨Q,hQ,hne,hf⟩
  obtain ⟨Q,hQ,hne,hf⟩:=hex
  refine ⟨Q,hne,?_,?_⟩
  · obtain ⟨hb,hj,hl⟩:=Part27.fits_iff.mp hf
    have hv:(n+1)*1 ≤ (n+1)*Part27.lastDebit
        (Part27.wd Part27.grade H.product) (Part27.wd Part27.idx H.product):=
      Nat.mul_le_mul_left _ (le_max_left _ _)
    unfold InBox box85 Part41.residual
    rw [ite_eq_right hn,hs.1,hs.2.1,(shape_eq Q).1,(shape_eq Q).2.1,(shape_eq Q).2.2]
    exact ⟨hb,hj,hl.trans (Nat.sub_le_sub_left hv _)⟩
  · rw [ord85,ite_eq_right hn]
    intro P hP
    letI:P.IsPrime:=D.prime P hP
    exact (Koala6977.HigherDetect.sym_iff (P:=P) (f:=Q) (r:=n+8)).mpr
      (L.residual_local P hP n Q hQ)

theorem flex85 {H:Head w} (D:Proof07.Retained hm)
    (branches:∀ P ∈ D.T, Branch w P) (avoid:∀ P ∈ D.T,H.product ∉ P)
    (ne:D.T.Nonempty) (ht:1 ≤ (shape4 H.product).t) (n:ℕ)
    (short:n=0 ∨ Part27.prefixBound (shape4 H.product).b (shape4 H.product).j n < Part27.mass ∨ n ≤ 482) :
    ∃ W G:Jets,W≠0 ∧ InBox (shape4 W) (box85 (shape4 H.product) n) ∧
      Part41.OnAll D.data (ord85 n) W ∧ G≠0 ∧ InBox (shape4 G) (root85 (shape4 H.product) n) ∧
      ∀ P∈D.T,G∈P:=by
  obtain ⟨W,hw,hb,ho⟩:=eq85 D branches avoid ne ht n short
  have hp:0 < ord85 n:=by unfold ord85; split <;> omega
  have ha:2*K1.p ≤ ord85 n*((2*K1.p+ord85 n-1)/ord85 n):=by
    have:=Nat.div_add_mod (2*K1.p+ord85 n-1) (ord85 n)
    have:=Nat.mod_lt (2*K1.p+ord85 n-1) hp
    omega
  obtain ⟨G,hg,hc,hm⟩:=Part41.common_block D.data D.height ha hw ho hb
  refine ⟨W,G,hw,hb,ho,hg,⟨hc.1,hc.2.1,le_min hc.2.2 ?_⟩,hm⟩
  exact (Nat.le_div_iff_mul_le (by decide:0 < 3)).mpr
    ((Nat.mul_comm _ _).le.trans ((Proof07.index_range G).2.trans hc.2.1))

end
end Koala6979.Solve12
