import ProximityPrize.SubmissionLower.Bound87
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Koala6979.Part41
noncomputable section
open Finset MvPolynomial Pivot87
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Proof07.Prefix (rectFast simplexFast)
private theorem shape_pow88 {F:Type*} [Field F] {f:Jets F} (hf:f ≠ 0) (d:ℕ) :
    (shape4 (f ^ d)).b = d * (shape4 f).b ∧
    (shape4 (f ^ d)).j = d * (shape4 f).j ∧
    (shape4 (f ^ d)).t = d * (shape4 f).t:=by
  induction d with
  | zero => simp [shape4,weightedTotalDegree,support_one]
  | succ d ih =>
    rw [pow_succ]
    obtain ⟨hb,hj,ht⟩:=shape4_mul_eq (pow_ne_zero d hf) hf
    rw [hb,hj,ht,ih.1,ih.2.1,ih.2.2]
    simp [Nat.succ_mul]

/-- Count a layer after dividing by its two distinct forced factors. -/
def cost88 (u v:ℕ) (r:Shape) (b j lo hi b' j' lo' hi' k:ℕ) : ℕ :=
  let c:=box86 r k
  if 32160 ≤ c.b ∧ 13920 ≤ c.j ∧ 4320 ≤ c.t then 0 else
    let d:=k+1-u
    let e:=k+1-v
    let a:Shape:=⟨d*b+e*b',d*j+e*j',d*lo+e*lo'⟩
    let z:Shape:=⟨a.b,a.j,d*hi+e*hi'⟩
    min (simplexFast (32160-a.b)) (if k≤766 ∧ z.b≤c.b ∧ z.j≤c.j ∧ z.t≤c.t then
       outer85 a 1 - inner85 z 1 (cut r k 3 5) + bill r k z
     else outer85 a 1)
variable {F ι:Type*} [Field F] (D:Surfaces F ι) {J:Columns}
theorem chartByTest88 [CharP F K1.p]
    (hd:Down J) (hb:BankColumns J) (hcard:J.card=supportSize)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (hl:Losses (ranks D J) 435)
    (hs:∃ t, SM86 - 3*supportSize ≤ prefixMass (ranks D J) t)
    {u v:ℕ} {r:Shape} {f g:Jets F} {b j lo hi b' j' lo' hi':ℕ}
    (hf:Irreducible f) (hp:f.totalDegree<K1.p)
    (hcommon:∀ W∈layer D J u,f∣W)
    (hg:Irreducible g) (gp:g.totalDegree<K1.p)
    (gcommon:∀ W∈layer D J v,g∣W) (hne:¬f∣g)
    (hb':b≤(shape4 f).b) (hj:j=(shape4 f).j)
    (hlow:lo≤(shape4 f).t) (hhigh:(shape4 f).t≤hi)
    (gb':b'≤(shape4 g).b) (gj:j'=(shape4 g).j)
    (glow:lo'≤(shape4 g).t) (ghigh:(shape4 g).t≤hi')
    {k s z:ℕ} (h:test86 (cost88 u v r b j lo hi b' j' lo' hi') k s z = true) : Chart85 D r:=by
  by_contra hno
  have pair:=hf.isRelPrime_iff_not_dvd.mpr hne
  have hforce:=forced_power D hd hb hf hp hcommon
  have gforce:=forced_power D hd hb hg gp gcommon
  refine test_bad86 (ranks_anti D J) ((ranks_zero D J).trans hcard) hl hs ?_ h
  intro i hi0
  have ha:2*K1.p ≤ i * mult86 i:=(Nat.lt_mul_div_succ _ hi0).le
  obtain ⟨cb,hc⟩:=box_ok86 r i
  have hnone:=none85 D (J:=J) hht i _ ha _ r hc hno
  unfold cost88
  dsimp only
  split
  · rename_i h
    have hz:layer D J i = ⊥:=by
      apply eq_bot_iff.mpr
      intro W hW
      have hbox:=mem_box4Submodule_iff.mp (layer_box D hb i hW)
      exact hnone W hW ⟨hbox.1.trans h.1,hbox.2.1.trans h.2.1,hbox.2.2.trans h.2.2⟩
    rw [ranks,hz,finrank_bot]
  let d:=i+1-u
  let e:=i+1-v
  let p:=f^d * g^e
  have nz:p≠0:=mul_ne_zero (pow_ne_zero d hf.ne_zero) (pow_ne_zero e hg.ne_zero)
  have both:∀ W∈layer D J i,p^1∣W:=by
    intro W hW
    rw [pow_one]
    exact pair.pow.mul_dvd (hforce i W hW) (gforce i W hW)
  have sh:=shape4_mul_eq (pow_ne_zero d hf.ne_zero) (pow_ne_zero e hg.ne_zero)
  have st:=shape_pow88 hf.ne_zero d
  have sk:=shape_pow88 hg.ne_zero e
  have sb:d*b+e*b'≤(shape4 p).b:=by
    unfold p
    rw [sh.1,st.1,sk.1]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hb') (Nat.mul_le_mul_left _ gb')
  have sj:d*j+e*j'=(shape4 p).j:=by
    unfold p
    rw [sh.2.1,st.2.1,sk.2.1,hj,gj]
  have sl:d*lo+e*lo'≤(shape4 p).t:=by
    unfold p
    rw [sh.2.2,st.2.2,sk.2.2]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hlow) (Nat.mul_le_mul_left _ glow)
  have su:(shape4 p).t≤d*hi+e*hi':=by
    unfold p
    rw [sh.2.2,st.2.2,sk.2.2]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hhigh) (Nat.mul_le_mul_left _ ghigh)
  refine le_min ?_ ?_
  · simpa only [one_mul] using simplexRelax85 D hb i 1 p nz both _ sb
  split
  · rename_i hfit
    have hc':InBox ⟨1*(d*b+e*b'),1*(d*j+e*j'),1*(d*hi+e*hi')⟩ (cut r i 0 0):=by
      rw [cut_zero,one_mul,one_mul,one_mul]
      exact hfit.2
    simpa only [one_mul] using occupancy87 D hht hb i 1 hi0 hfit.1 r hno p nz both _ _ _ _ sb sj sl su hc'
  · exact multiples86 (cut:=⟨32160,13920,4320⟩) (x:=⟨d*b+e*b',d*j+e*j',d*lo+e*lo'⟩)
       (layer_box D hb i) nz ⟨sb,sj.le,sl⟩ both
end
end Koala6979.Part41

