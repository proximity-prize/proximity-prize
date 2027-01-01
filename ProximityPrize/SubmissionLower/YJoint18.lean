import ProximityPrize.SubmissionLower.YFast18
import ProximityPrize.SubmissionLower.Reach18
import ProximityPrize.SubmissionLower.Prime18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.YClip18
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
variable{trim:ℕ}
theorem forbid
  (τ:JetTrace18 ρ fam D S)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets)(hR:ShortEq k (toE H))
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (hn:mid_slice H.totalDegree (Raw.index H) H.totalDegree (Raw.index H)<(I₀.card:ℚ))
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hfix:Lane18.Stable g.d jets I₀ ((lifted E).comp ρ))
  (fit:Guide φ (toE H) g.d jets I₀ row loss)(ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:(loss:ℚ)+1000000*((p:ℚ)+4)<I₀.card)
  (hp:o.test18 row H.totalDegree (Raw.index H) a w l e p loss=true)
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hf₀:Funding H.totalDegree (Raw.index H) (excess H) trim (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):False:=by
 choose μ hμ using fun i=>precision_exists hA (grid ρ i) (word ρ fam i)
 have h₁:(toE H).totalDegree≤a:=(base_degree _).le.trans hf₀.bounds.1
 have h₂:idx (toE H)≤w:=(base_index _).le.trans hf₀.bounds.2
 have h₄ (t:ℕ):=(view_increment hφ h.prime.ne_zero h₁ h₂ t).2
 simp_rw [base_degree,base_index] at h₄
 have hsav:=Tiers.bound18 hp ((width_bound (toE H)).trans h.index.le) fit.width
  (Plane.partial_width h.derivative) h₄
 obtain⟨t,ht',y,hy,hy',hny⟩:=YClip18.interpolate hA τ.positive S
  hμ IRSProfile.card_index hφ hf₀ (bdr:=o.rowFee w (Raw.index H) (width (toE H))) hsav
 refine hny (fit.reject h g ok hfix hφ hf he hn ht₀ ht hR hp hcost hy' ht' τ.tight ?_)
 intro z hz i' j' h1 h2
 have hg:z∈visible (toE H) (toE (1:Form k)) jets (hits fam jets H):=by
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs hz,he z hz⟩,by simp⟩
 have hx:altitude (131071+D.natDegree) (1:Form k)=0:=by
  simp[Raw.altitude,weightedTotalDegree,support_one,Finsupp.weight_apply]
 have hdeg:=fit.degree
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdeg
 exact τ.naK2 hdeg hμ (fun i=>naL1 _ _) hφ
  (by rw[hx,add_zero];exact ha) (by rw[hx,add_zero])
  (by simp only[add_zero];exact le_rfl) hy hg h1 h2
structure Window where
 a:ℕ
 w:ℕ
 l:ℕ
 trim:ℕ
 block:Swell.Block
 tier:Swell.Tiers
def Window.passes(b u g p loss i:ℕ)(row:Lane18)(z:Window):Bool:=
 decide (z.a≤z.l) && YClip18.passes b u g z.trim z.a z.w z.l z.tier.cap i z.block &&
  z.tier.test18 row b u z.a z.w z.l z.block.scale p loss
def ready(b u g p loss j:ℕ)(row:Lane18):ℕ→ List Window→Bool
 | i,[]=>decide (j< i)
 | i,z::zs=>z.passes b u g p loss i row && ready b u g p loss j row (z.block.top+1) zs
structure Fund(b u g p loss i j:ℕ) (row:Lane18):Prop where
 get:∀L h,953≤h→h≤1074→i≤L→ L≤j→(131071+h)*b≤L →
  ∃(a w l trim m e δ:ℕ) (o:Tiers),o.test18 row b u a w l e p loss=true ∧
   Biv.allowed (131071+h) L m e∧Funding b u g trim L h l a w m e δ o.cap
theorem ready_sound{zs:List Window}(h:ready b u γ p loss j row i zs=true):
  Fund b u γ p loss i j row:=by
 induction zs generalizing i with
 | nil=>
  rw[ready,decide_eq_true_eq] at h
  exact⟨fun L _ _ _ hi hj=>by omega⟩
 | cons z zs ih=>
  simp only[ready,Window.passes,Bool.and_eq_true,decide_eq_true_eq] at h
  refine⟨fun L h₀ hf hg hi hj hd=> ?_⟩
  by_cases he:L≤z.block.top
  · obtain⟨ha,hm⟩:=YClip18.coupon18 h.1.1.1 h.1.1.2 hf hg hi he hd
    exact⟨_,_,_,_,_,_,_,_,h.1.2,ha,hm⟩
  exact(ih h.2).get L h₀ hf hg (Nat.lt_of_not_ge he) hj hd
structure Supply(b u g n L:ℕ) (row:Lane18) (loss:ℕ):Prop where
 ok:Lane18.Allowed b u row
 proof:∃p,Grant18 b u n p loss∧Fund b u g p loss (132024*b) L row
theorem Supply.plain(hp:Swell.Supply18 b u n j row loss):
  Supply b u γ n j row loss:=by
 obtain⟨p,hc,hr⟩:=hp.proof
 refine⟨hp.ok,p,hc,⟨fun L h hf hg hi hj hd=> ?_⟩⟩
 obtain⟨a,w,l,m,e,δ,o,ht,ha,hm⟩:=hr.get L h hf hg hi hj hd
 exact⟨a,w,l,0,m,e,δ,o,ht,ha,hm⟩
/-- Index the lists by the actual excess. A missing list cannot certify a
nonempty interval. Partial certificates can instead use ready_sound. -/
def allReady(b u p loss j:ℕ)(row:Lane18)(xs:List (List Window)):Bool:=
 Tests.check (fun g=>ready b u g p loss j row (132024*b) (xs[g]?.getD [])) (u+1)
local notation "activeSites" => clearSet (toE H) jets (hits fam jets H)
theorem solo[IsAlgClosed k]
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hfix:∀z∈fam.labels,Koala73.Slices.Orbit.turn (fam.g z)=fam.g z)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (fit:Guide φ (toE H) g.d jets activeSites row loss)
  (hp:Supply H.totalDegree (Raw.index H) (excess H) n j row loss)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 obtain⟨p,hc,hr⟩:=hp.proof
 have hv:=hc.regular hh.full g.toMidSetup hh.large
 have ht:=hc.large.trans_lt hv
 have hs:activeSites⊆hits fam jets H:=filter_subset ..
 have h':=hh.full.restrict hs (card_pos.mp (lt_trans (by decide) ht))
 have hR:ShortEq k (toE H):=
  (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
 have he:∀z∈activeSites,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp hz).2
 have hn:mid_slice H.totalDegree (Raw.index H) H.totalDegree (Raw.index H) <
   ((activeSites).card:ℚ):=(nes6 hp.ok.maximum hh.full.low hc.limit).trans_lt
    (by exact_mod_cast ht)
 have hd:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 have hd₀:=Nat.mul_le_mul_right H.totalDegree (show 132024≤131071+D.natDegree by
  have:=τ.floor;omega)
 obtain⟨a,w,l,trim,m,e,δ,o,htest,ha,hpay⟩:=hr.get _ _ τ.floor τ.tight (hd₀.trans hd) hh₁ hd
 obtain⟨σ,hσ,hj₀,hz⟩:=nc7v ρ g.properties.deriv hfix
 have hstable:Lane18.Stable g.d jets activeSites ((lifted E).comp ρ):=
  ⟨σ,hσ,fun z hz=>hj₀ z (h'.inside hz),hz⟩
 exact YClip18.forbid τ hh.toAtom h' g hR hφ hf hs he hn ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt hv) hstable fit hp.ok (by exact_mod_cast hv) htest ha hpay
end Aster71.Swell.YClip18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.YClip18
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18 Plane Deck
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
local notation "activeSites" => clearSet (toE H) jets (hits fam jets H)
theorem supply_clear(hp:Supply H.totalDegree (Raw.index H) (excess H) n j row loss)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets):
  Full fam jets (toE H) H.totalDegree (Raw.index H) activeSites:=by
 obtain⟨_,hc,_⟩:=hp.proof
 have ht:=hc.large.trans_lt (hc.regular hh.full g.toMidSetup hh.large)
 exact hh.full.restrict (filter_subset ..) (card_pos.mp (lt_trans (by decide) ht))
/-- Only the cubic branch consumes the positive loss. For u≤8 it is
impossible by the index bound, so the old double schedules can use loss=0. -/
def Strong(b u γ n L:ℕ):Prop:=
 ∃(row:Lane18) (loss:ℕ),Supply b u γ n L row loss ∧
  row.q=u∧row.mult=2∧row.hazard=2∧2*(b-1)≤row.s∧2*(u-3)+1≤row.t∧(0<loss∨u≤8)
def Linear(b u γ n L:ℕ)(q d:ℕ):Prop:=
 ∃row:Lane18,Supply b u γ n L row 0 ∧
  row.q=q∧row.mult=d∧row.hazard=1∧b-1≤row.s∧u-3+1≤row.t
def Simple(b u γ n L:ℕ):Prop:=
 ∃row:Lane18,Supply b u γ n L row 0 ∧
  row.q=u∧row.mult=1∧row.hazard=2∧2*(b-1)≤row.s∧2*(u-3)+1≤row.t
variable{J:K→ Coord→E}{P₀:MvPolynomial Coord E}
theorem Strong.plain(hs:Reach18.Strong b u n j):Strong b u γ n j:=by
 obtain⟨r,L,hp,hq,hm,hz,h₁,h₂,hpos⟩:=hs
 exact⟨r,L,Supply.plain hp,hq,hm,hz,h₁,h₂,.inl hpos⟩
theorem Simple.plain(hs:Reach18.Simple b u n j):Simple b u γ n j:=by
 obtain⟨r,hp,ht⟩:=hs
 exact⟨r,Supply.plain hp,ht⟩
theorem Linear.plain(hs:Reach18.Linear b u n j q d):Linear b u γ n j q d:=by
 obtain⟨r,hp,ht⟩:=hs
 exact⟨r,Supply.plain hp,ht⟩
theorem Strong.run(hs:Strong b u γ n j)(h:Full fam J P₀ b u I₀)
  (g:MidConcrete k fam J)(hφ:principal φ P₀)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 P₀)≠0)
  (hu:u≤17)(hdg:3≤P₀.degreeOf 3∨ ∃δ,Follows φ P₀ g.d δ∧Plane.Multiplicity φ δ 2):
  ∃row loss,Guide φ P₀ g.d J I₀ row loss∧Supply b u γ n j row loss:=by
 obtain⟨r,l,hp,hq,hm,hz,h₁,h₂,hpos⟩:=hs
 have hw:WeightCap Fin.val u P₀:=Finset.sup_le_iff.mp h.index.le
 have hl:Law P₀ 3 b u:=⟨h.degree.le,hw,fun i _=>by omega⟩
 have hc:Lane18.Covered φ P₀ g.d r l:=by
  rcases hdg with hdg|⟨δ,hd,hδ⟩
  · rcases hpos with hpos|ht
    · obtain⟨δ,hd⟩:=has_shift hφ hf g.d
      exact⟨δ,hd,.inr ⟨hpos,hm,hdg⟩⟩
    have hsmall:P₀.degreeOf 3≤2:=by
     refine degreeOf_le_iff.mpr fun x hx=> ?_
     have ho:Contact.ord x≤u:=hw x hx
     rw[Contact.ord_eq] at ho
     omega
    omega
  exact⟨δ,hd,.inl (by rw[hm];exact hδ)⟩
 refine⟨r,l,⟨hc,?_,.inr ⟨hz,Reach18.small_degrees h hu⟩,?_⟩,hp⟩
 · rw[hq];exact(width_bound _).trans h.index.le
 exact Runs18.ordinary (g.jets_at h.inside) h.vanishes he hl (hp.ok.positive.trans hp.ok.spacing) h₁ h₂
theorem Simple.run(hs:Simple b u γ n j)(h:Full fam J P₀ b u I₀)
  (g:MidConcrete k fam J)(hφ:principal φ P₀)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 P₀)≠0)
  (hu:u≤17):
  ∃row loss,Guide φ P₀ g.d J I₀ row loss∧Supply b u γ n j row loss:=by
 obtain⟨r,hp,hq,hm,hz,h₁,h₂⟩:=hs
 have hw:WeightCap Fin.val u P₀:=Finset.sup_le_iff.mp h.index.le
 have hl:Law P₀ 3 b u:=⟨h.degree.le,hw,fun i _=>by omega⟩
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 refine⟨r,0,⟨⟨δ,hd,.inl (by rw[hm];exact Plane.single φ δ)⟩,?_,.inr ⟨hz,Reach18.small_degrees h hu⟩,?_⟩,hp⟩
 · rw[hq];exact(width_bound _).trans h.index.le
 exact Runs18.ordinary (g.jets_at h.inside) h.vanishes he hl (hp.ok.positive.trans hp.ok.spacing) h₁ h₂
theorem rigid[IsAlgClosed k]
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hfix:∀z∈fam.labels,Koala73.Slices.Orbit.turn (fam.g z)=fam.g z)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:Reach18.High H.totalDegree (Raw.index H) n j)
  (hu:Raw.index H≤17)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:Strong H.totalDegree (Raw.index H) (excess H) n j):
  (toE H).degreeOf 3<3∧ ∀δ,Follows φ (toE H) g.d δ→ ¬ Plane.Multiplicity φ δ 2:=by
 suffices hs':¬(3≤(toE H).degreeOf 3∨ ∃δ,Follows φ (toE H) g.d δ ∧
   Plane.Multiplicity φ δ 2) from
  ⟨lt_of_not_ge (fun h=>hs' (.inl h)),fun δ hd hm=>hs' (.inr ⟨δ,hd,hm⟩)⟩
 intro hdg
 have hc:=YClip18.supply_clear (E:=E) (ρ:=ρ) (H:=H) (Classical.choose_spec (Classical.choose_spec hs)).1 hh g
 obtain⟨r,l,hg,hp⟩:=hs.run hc g hφ hf
  (fun z hz=>(mem_filter.mp hz).2) hu hdg
 exact YClip18.solo τ hh g hfix hφ hf hg hp hl.bound (hl.low hh g hH τ)
theorem single[IsAlgClosed k]
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hfix:∀z∈fam.labels,Koala73.Slices.Orbit.turn (fam.g z)=fam.g z)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:Reach18.High H.totalDegree (Raw.index H) n j)
  (hu:Raw.index H≤17)
  (hs:Simple H.totalDegree (Raw.index H) (excess H) n j):False:=by
 obtain⟨L,hL,hEL,φ,hφ,hf⟩:=field (E:=E) hh.full.prime
 have hc:=YClip18.supply_clear (E:=E) (ρ:=ρ) (H:=H) (Classical.choose_spec hs).1 hh g
 obtain⟨r,l,hg,hp⟩:=hs.run hc g hφ hf (fun z hz=>(mem_filter.mp hz).2) hu
 exact YClip18.solo τ hh g hfix hφ hf hg hp hl.bound (hl.low hh g hH τ)
end Aster71.Swell.YClip18
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.YClip18
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18 Plane Deck
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
local notation "activeSites" => clearSet (toE H) jets (hits fam jets H)
/-- Once the double schedule rules out multiplicity two, the only possible
linear case has width at most six. Its usual q=6 ticket is enough. -/
theorem joint[IsAlgClosed k]
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hfix:∀z∈fam.labels,Koala73.Slices.Orbit.turn (fam.g z)=fam.g z)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:Reach18.High H.totalDegree (Raw.index H) n j)
  (hu:Raw.index H≤17)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:Strong H.totalDegree (Raw.index H) (excess H) n j)
  (h₀:Linear H.totalDegree (Raw.index H) (excess H) n j 6 1):
  (toE H).degreeOf 3=2∧ ∀δ,Follows φ (toE H) g.d δ→ ¬ Plane.Multiplicity φ δ 2:=by
 obtain⟨hd,hm⟩:=rigid τ hh g hfix hH hl hu hφ hf hs
 refine⟨?_,hm⟩
 by_contra hn
 have h₁:(toE H).degreeOf 3≤1:=by omega
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨δ,hδ⟩:=has_shift hφ hf g.d
 obtain⟨r,hp,hq,hmul,hz,hs,ht⟩:=h₀
 have h:=YClip18.supply_clear (E:=E) (ρ:=ρ) (H:=H) hp hh g
 have he:∀z∈activeSites,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun z hz=>(mem_filter.mp hz).2
 have hsep:φ (pderiv 3 (toE H))≠0:=fun he=>
  partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hw:=width_of_not_multiplicity hφ hsep hδ (hm δ hδ)
 have h₃:pderiv 3 (pderiv 3 (toE H))=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 3 (toE H);omega)
 have law:Law (toE H) 3 H.totalDegree (Raw.index H):=
  ⟨h.degree.le,Finset.sup_le_iff.mp h.index.le,fun i _=>by omega⟩
 have guide:Guide φ (toE H) g.d jets activeSites r 0:=
  ⟨⟨δ,hδ,.inl (by rw[hmul];exact Plane.single φ δ)⟩,by omega,.inl ⟨hz,h₁⟩,
   Runs18.linear (g.jets_at h.inside) h.vanishes he law
    (hp.ok.positive.trans hp.ok.spacing) hs ht h₃⟩
 exact YClip18.solo τ hh g hfix hφ hf guide hp hl.bound (hl.low hh g hH τ)
end Aster71.Swell.YClip18
end
end
