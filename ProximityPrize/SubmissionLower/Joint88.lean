import ProximityPrize.SubmissionLower.Trim88
import ProximityPrize.SubmissionLower.Chord88
import ProximityPrize.SubmissionLower.Bound88
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Koala6979.Part41
noncomputable section
open Finset MvPolynomial Pivot87
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Proof07.Prefix (rectFast simplexFast)

variable {F ι:Type*} [Field F] (D:Surfaces F ι) {J:Columns}
theorem chartByNorm88 [CharP F K1.p]
    (hd:Down J) (hb:BankColumns J) (hcard:J.card=supportSize)
    (hht:∀ i ∈ D.T,(D.P i).height=2) (hl:Losses (ranks D J) 765)
    (hs:∃ t, SM86 - 3*supportSize ≤ prefixMass (ranks D J) t)
    {u v:ℕ} {r:Shape} {f g:Jets F} {b j lo hi b' j' lo' hi':ℕ}
    (hf:Irreducible f) (hp:f.totalDegree<K1.p)
    (hcommon:∀ W∈layer D J u,f∣W)
    (hg:Irreducible g) (gp:g.totalDegree<K1.p)
    (gcommon:∀ W∈layer D J v,g∣W) (hne:¬f∣g)
    (hb':b≤(shape4 f).b) (hj:j=(shape4 f).j)
    (hlow:lo≤(shape4 f).t) (hhigh:(shape4 f).t≤hi)
    (trim:Trims88 g b' j' lo' hi')
    {k s z:ℕ} (h:testCurve 430 3 (cost88 u v r b j lo hi b' j' lo' hi') k s z = true) : Chart85 D r:=by
  by_contra hno
  have pair:=hf.isRelPrime_iff_not_dvd.mpr hne
  have hforce:=forced_power D hd hb hf hp hcommon
  have gforce:=forced_power D hd hb hg gp gcommon
  refine test_badCurve (ranks_anti D J) ((ranks_zero D J).trans hcard) hl hs ?_ h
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
  have tx:Trims88 p (d*b+e*b') (d*j+e*j') (d*lo+e*lo') (d*hi+e*hi'):=
    trim_both88 hf.ne_zero hg.ne_zero (trim_exact88 hb' hj hlow hhigh) trim d e
  have box:InBox ⟨d*b+e*b',d*j+e*j',d*lo+e*lo'⟩ (shape4 p):=by
    obtain ⟨R,n,x,y,z,t⟩:=tx
    simp only [InBox]
    omega
  refine le_min ?_ ?_
  · simpa only [one_mul] using simplexRelax85 D hb i 1 p nz both _ box.1
  split
  · rename_i hfit
    have hc':InBox ⟨1*(d*b+e*b'),1*(d*j+e*j'),1*(d*hi+e*hi')⟩ (cut r i 0 0):=by
      rw [cut_zero,one_mul,one_mul,one_mul]
      exact hfit.2
    simpa only [one_mul] using trimmed88 D hht hb i 1 hi0 hfit.1 r hno p nz both _ _ _ _ tx hc'
  · exact multiples86 (cut:=⟨32160,13920,4320⟩) (x:=⟨d*b+e*b',d*j+e*j',d*lo+e*lo'⟩)
       (layer_box D hb i) nz box both
end
end Koala6979.Part41


