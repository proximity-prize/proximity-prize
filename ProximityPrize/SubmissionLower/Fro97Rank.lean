import ProximityPrize.SubmissionLower.Fro97Bins
/-! Transverse Taylor coefficients of sufficiently high residue degree
are jointly injective unless one of the common charts is available. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace Fro97
open Koala6979.Part41 Koala6979.Part41.Pivot87 Koala6977.HigherDetect
noncomputable section
open Finset MvPolynomial Fro95 Koala6977.Shadow
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.AlgGeo
open scoped Pointwise
variable {F ι:Type*} [Field F] {D:Surfaces F ι} {J:Columns}

def sharp (m:ℕ) (w:ℕ→ℕ) (k:ℕ):ℕ:=
  if K1.p ≤ k*m then charge w (k*m) / (m^4) else supportSize

theorem sharp_nochart [Infinite F] [CharP F K1.p] (hs:Smooth D)
    (hsRight:∀ i ∈ D.T,∃ f g:Jets F,f∈D.P i ∧ g∈D.P i ∧
      pderiv 2 f*pderiv 3 g - pderiv 3 f*pderiv 2 g ∉ D.P i)
    (hb:BankColumns J) (hc:J.card=supportSize)
    {r:Shape} {m:ℕ} (hm:0<m) (fit:Fits m r) (hno:¬Chart85 D r) (k:ℕ):
    ranks D J k≤sharp m (table (generous m)) k:=by
  classical
  have _:Fact (Nat.Prime K1.p):=⟨k1_p_prime⟩
  unfold sharp
  split
  next hp=>
    let a : Fin 4 → F := ![0,0,1,0]
    let b : Fin 4 → F := ![0,0,0,1]
    have det (i : ι) (hi : i ∈ D.T) : DetectFirst (D.P i) a b := by
      obtain ⟨f,g,hf,hg,hne⟩ := hsRight i hi
      have hd : dir a f*dir b g-dir a g*dir b f ∉ D.P i := by
        simpa only [a,b,dir2_99,dir3_99,mul_comm (pderiv 2 g) (pderiv 3 f)] using hne
      intro y hy ha hb l
      have _ := D.prime i hi
      exact derivative_of_square (D.P i) (pderiv l) hy
        (mem_square_of_directions (D.P i) (hs i hi).1 a b hf hg hd y hy ha hb)
    obtain ⟨V,hV,sub0,ons,rank⟩:=amplify D hb k m hm fit
    have sub:=sub0.trans fit.room
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    let L : V →ₗ[F] (↥(bins (generous m) (k*m)) → F):={
      toFun f z:=f.val.coeff (locate97 z.val)
      map_add' f g:=by ext z;simp
      map_smul' c f:=by ext z;simp}
    have inj:Function.Injective L:=by
      apply (injective_iff_map_eq_zero _).mpr
      intro f he
      apply Subtype.ext
      by_contra hn
      apply hno
      apply extract (sub f.property) hn
      intro x hx
      have _:=D.prime x hx
      apply frob_of_hasse K1.p 1 (P:=D.P x) (h:=2) (by decide)
        (by simpa using (hs x hx).1.le) (hs x hx).2.1
      intro α hα
      have h:∀e∈f.val.support,grade e<k*m:=by
        intro e hmem
        by_contra! hge
        have hbox : InBox (shape4 f.val) (generous m) := mem_box4Submodule_iff.mp (sub0 f.property)
        obtain ⟨wb',wj',wt'⟩:=held hmem hbox
        have hm' := slot_mem (generous m) (k*m) e wb' wj' wt' hge
        have hl:f.val.coeff (locate97 (slot e))=0:=congrFun he ⟨slot e,hm'⟩
        rw [locate_slot] at hl
        exact mem_support_iff.mp hmem hl
      exact (covered a b (ons f.val f.property) (thin f.val h) x hx).hasse
        (det x hx) α (p:=K1.p) (by simpa using hα)
    have hh:=LinearMap.finrank_le_finrank_of_injective inj
    simp only [Module.finrank_pi,Fintype.card_coe] at hh
    exact rank.trans (hh.trans (bins_card _ _))
  next _=>
    rw [←hc,←ranks_zero D J]
    exact ranks_anti D J (Nat.zero_le _)
end
end Fro97


