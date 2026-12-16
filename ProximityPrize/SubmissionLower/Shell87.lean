import ProximityPrize.SubmissionLower.Gain87
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Koala6979.Part41.Pivot87
noncomputable section
open Finset MvPolynomial
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Koala6978.Jet4.AlgGeo
open scoped Pointwise
variable {F ι:Type*} [Field F] {D:Surfaces F ι} {J:Columns}

variable {V:Submodule F (Jets F)} {x r:Shape} {k:ℕ}

def minus (c x:Shape):Shape:=⟨c.b-x.b,c.j-x.j,c.t-x.t⟩
def within (V:Submodule F (Jets F)) (x c:Shape):Submodule F (Jets F):=
  let y:=minus c x
  V ⊓ Box4Submodule F y.b y.j y.t

structure Frame (D:Surfaces F ι) (k:ℕ) (x:Shape) (V:Submodule F (Jets F)) where
  mul:Jets F
  div:Jets F
  ne:mul≠0
  nz:div≠0
  push:∀ Q∈V,Q≠0 → ∃ W:Jets F,mul*Q=div*W ∧ OnAll D k W ∧
    (shape4 W).b≤(shape4 Q).b+x.b ∧ (shape4 W).j≤(shape4 Q).j+x.j ∧
      (shape4 W).t≤(shape4 Q).t+x.t

theorem band_box (x c:Shape) (Q:Jets F) (h:Q∈within V x c):InBox (shape4 Q) (minus c x):=
  mem_box4Submodule_iff.mp h.2

instance in_finite [Module.Finite F V] (x c:Shape):Module.Finite F (within V x c):=
  Submodule.finiteDimensional_of_le (show within V x c≤V from inf_le_left)

def Frame.atBox (g:Frame D k x V) {c:Shape} (hx:InBox x c):Supply D k c (within V x c) where
  mul:=g.mul
  div:=g.div
  ne:=g.ne
  nz:=g.nz
  ready:=by
    intro Q hQ hn
    obtain ⟨W,hw,ho,hb,hj,ht⟩:=g.push Q hQ.1 hn
    have hu:=band_box x c Q hQ
    refine ⟨W,hw,?_,ho⟩
    simp only [InBox,minus] at hx hu ⊢
    omega

theorem in_trans {x y z:Shape} (hx:InBox x y) (hy:InBox y z):InBox x z:=
  ⟨hx.1.trans hy.1,hx.2.1.trans hy.2.1,hx.2.2.trans hy.2.2⟩

variable [CharP F K1.p]
theorem Frame.core (g:Frame D k x V) (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    (hs:0<k) (ht:k≤766) (hx:InBox x (cut r k 0 0)) :
    Module.finrank F (within V x (cut r k 0 0))=0:=by
  suffices hh:within V x (cut r k 0 0)=⊥ by rw [hh,finrank_bot]
  apply eq_bot_iff.mpr
  intro Q hQ
  rw [Submodule.mem_bot]
  by_contra hn
  obtain ⟨W,hw,hb,ho⟩:=(g.atBox hx).ready Q hQ hn
  have hw':W≠0:=by
    intro hz
    rw [hz,mul_zero] at hw
    exact mul_ne_zero g.ne hn hw
  rw [cut_zero] at hb
  exact no (common_block D hht (mult_ok hs ht).2 hw' ho hb |> fun hh=> by
    obtain ⟨G,hG,hg,hp⟩:=hh
    exact ⟨G,hG,in_trans hg (box_ok86 r k).2,hp⟩)

theorem Frame.jstep [Module.Finite F V] (g:Frame D k x V)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    {j l:ℕ} (hx:InBox x (cut r k 0 j)) {p:Plan}
    (valid:p.Valid 0 k (cut r k 0 j) r) :
    Module.finrank F (within V x (cut r k 0 j)) ≤
      Module.finrank F (within V x (cut r k 0 l))+
      (jband (minus (cut r k 0 j) x) ((cut r k 0 l).j-x.j)).score p:=by
  have v:=jband_ok _ ((cut r k 0 l).j-x.j) (band_box (V:=V) x (cut r k 0 j))
  refine Count.le ?_ (v.budget hht no (g.atBox hx) valid)
  intro Q hQ h
  have u:=band_box x _ Q hQ
  refine ⟨hQ.1,mem_box4Submodule_iff.mpr ?_⟩
  simp only [InBox,minus,cut] at u h ⊢
  exact ⟨u.1,h,u.2.2⟩

theorem Frame.bstep [Module.Finite F V] (g:Frame D k x V)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    (hx:InBox x (cut r k 2 5)) {p:Plan}
    (valid:p.Valid 1 k (cut r k 2 5) r) :
    Module.finrank F (within V x (cut r k 2 5)) ≤
      Module.finrank F (within V x (cut r k 0 5))+
      (bband (minus (cut r k 2 5) x) ((cut r k 0 5).b-x.b)).score p:=by
  have v:=bband_ok _ ((cut r k 0 5).b-x.b) (band_box (V:=V) x (cut r k 2 5))
  refine Count.le ?_ (v.budget hht no (g.atBox hx) valid)
  intro Q hQ h
  have u:=band_box x _ Q hQ
  refine ⟨hQ.1,mem_box4Submodule_iff.mpr ?_⟩
  simp only [InBox,minus,cut,shape4_b_eq] at u h ⊢
  exact ⟨h,u.2.1,u.2.2⟩

def bill (r:Shape) (k:ℕ) (x:Shape):ℕ:=
  let z:=cut r k 0 0
  let c:=cut r k 0 3
  let s:=cut r k 0 5
  let t:=cut r k 2 5
  oneBill (mult86 k) (jband (minus c x) (z.j-x.j)) +
  twoBill (mult86 k) (jband (minus s x) (c.j-x.j)) +
  twoBill (mult86 k) (bband (minus t x) (s.b-x.b))

theorem Frame.shell [Module.Finite F V] (g:Frame D k x V)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (no:¬Chart85 D r)
    (hs:0<k) (ht:k≤766) (hx:InBox x (cut r k 0 0)) :
    Module.finrank F (within V x (cut r k 2 5))≤bill r k x:=by
  have h0:=g.core hht no hs ht hx
  have h3:=g.jstep hht no (l:=0) (in_trans hx (cut_le (by decide:0≤0) (by decide:0≤3))) (solo_ok _ hs ht)
  let a:=jband (minus (cut r k 0 5) x) ((cut r k 0 3).j-x.j)
  have h5:=g.jstep hht no (l:=3) (in_trans hx (cut_le (by decide:0≤0) (by decide:0≤5)))
    (pair_ok _ _ a hs ht (by decide))
  let b:=bband (minus (cut r k 2 5) x) ((cut r k 0 5).b-x.b)
  have h2:=g.bstep hht no (in_trans hx (cut_le (by decide:0≤2) (by decide:0≤5)))
    (pair_ok _ _ b hs ht (by decide))
  rw [h0,zero_add,solo_score] at h3
  rw [pair_score] at h5 h2
  exact h2.trans (Nat.add_le_add_right (h5.trans (Nat.add_le_add_right h3 _)) _)

end
end Koala6979.Part41.Pivot87
