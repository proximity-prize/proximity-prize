import ProximityPrize.SubmissionLower.FluxGuard18
import ProximityPrize.SubmissionLower.Reach18
import ProximityPrize.SubmissionLower.YJoint18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
/-! A bounded guard is sufficient for the Strong plan at ordinary speed. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
open Plane
open Plane.Gate18
namespace Lane18
variable{row:Lane18}{loss:ℕ}{ρ:K →+* k₀}
structure SafeGuide(φ:MvPolynomial Coord E →ₐ[E] Φ) (H:MvPolynomial Coord E)
  (d:Derivation ℤ E E)(J:K→ Coord→E)(I₀:Finset K)(row:Lane18):Prop where
 covered:∃δ,Follows φ H d δ∧Plane.Flux18.Safe φ δ (Banner.width H)
 width:Banner.width H≤row.q
 mult:row.mult=2
 degree:row.hazard=2∧H.degreeOf 3≤5
 runs:Runs18 H d J I₀ row.s row.t
theorem SafeGuide.select
  (hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (fit:SafeGuide φ H g.d J I₀ row)(ok:Allowed b u₁ row)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:ShortEq k₀ H)
  (h₀:h≠0)(hr:h∈Banner.roof φ l a w (n+1))(hal:a≤l)(hl:l<4000000)
  (hw:Banner.width H*n<6*row.mult*(k+1))
  (hμ:0<μ)(hk₀:0<k)(hk':(k:ℚ)<τ)(hτ:τ≤l)
  (hslant:∀z∈I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  (I₀.card:ℚ)≤(loss:ℚ)+auctionCost l k μ τ (pairPrice row b u₁ a w)
   (pairPrice row b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨e,m,c,hc⟩:=ok.ticket
 obtain⟨B,v,hB,hSet⟩:=nb1o hh g hφ hf ok.positive ok.spacing he ht₀ ht hR
  ok.maximum ok.speed fit.runs hc
 obtain⟨δ,hd,hg⟩:=fit.covered
 rw[fit.mult] at hw
 have hguard:=hg (hal.trans hl.le) hw h₀ hr
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.siftedJet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside he))
  le_rfl (show u₁-3+1≤u₁-2 by have:=hh.low;omega) h₀ hr (hl.trans (by decide)) hμ hk₀ hk' hτ
  (one_ne_zero:(1:Polynomial E)≠0)
  (fun z hz _ f hf he hk hn=>
   (hSet.points z hz).no_gain (isAlgebraic_algebraMap _) hμ (good h₀ hf).1.ne_zero hn
    (hguard f hf he hk)) hslant
 rw[ticket_pair row hB,ticket_pair row hB] at hsum
 exact hsum.trans (add_le_add (Nat.cast_le.mpr (by simp:(1:Polynomial E).natDegree≤loss)) le_rfl)
theorem SafeGuide.reject{o:Tiers}
  (hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (fit:SafeGuide φ H g.d J I₀ row)(ok:Allowed b u₁ row)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (ht₀:1<I₀.card)(ht:2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
  (hR:ShortEq k₀ H)
  (hal:a≤l)(hp:o.test18 row b u₁ a w l e p loss=true)
  (hcost:(loss:ℚ)+1000000*((p:ℚ)+4)<I₀.card)
  (hr:h∈Banner.roof φ l a w (n+1))(hn':n≤w)
  (hd:d≤1074)
  (hsl:∀z∈I₀,∀i' j':ℕ,47224*j'+d*i'≤o.rowFee w u₁ (Banner.width H) n →
   row.hazard*j'≤e→h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i' (j'+1)):
  h=0:=by
 by_contra h₀
 obtain⟨he',ha,_,_,_,hs,hl,_⟩:=Tiers.base18 hp
 obtain⟨k,hw,hk,hnode⟩:=Tiers.node18 hp
  ((Banner.width_bound H).trans hh.index.le) fit.width (Plane.partial_width hh.derivative) hn'
 obtain⟨μ,τ,κ,hμ,hk₀,hk',hτ,hκ,hx,hb,hc,htoll⟩:=node_sound hnode he' hl ok
 refine hcost.not_ge (le_trans
  (fit.select (ρ:=ρ) hh g ok hφ hf he ht₀ ht hR h₀ hr hal hl hw hμ hk₀ hk' hτ ?_)
  (add_le_add le_rfl htoll))
 intro z hz i' j' hij
 have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
 have h₂:(d:ℚ)≤κ*μ:=by rw[hx];exact_mod_cast hd
 have h₃:κ*(μ*τ)<o.rowFee w u₁ (Banner.width H) n+1:=hb.trans_lt (by linarith)
 obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47224:ℕ)≤κ)
  h₂ hμ.le h₃ hc hij
 exact hsl z hz i' j' h₅ h₆
end Lane18
end Aster71.Swell
end
end
section
/-! Ordinary interpolation rules out the bounded guard. -/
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
theorem safe_forbid
  (τ:JetTrace18 ρ fam D S)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets)(hR:ShortEq k (toE H))
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (fit:SafeGuide φ (toE H) g.d jets I₀ row)(ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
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
 have hal:a≤l:=by unfold Funding at hf₀;split at hf₀<;>exact hf₀.labels
 refine hny (fit.reject (ρ:=ρ) h g ok hφ hf he ht₀ ht hR hal hp hcost hy' ht' τ.tight ?_)
 intro z hz i' j' h1 h2
 have hg:z∈visible (toE H) (toE (1:Form k)) jets (hits fam jets H):=by
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs hz,he z hz⟩,by simp⟩
 have hx:altitude (131071+D.natDegree) (1:Form k)=0:=by
  simp[Raw.altitude,weightedTotalDegree,support_one,Finsupp.weight_apply]
 have hdeg:=fit.degree
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdeg
 exact τ.naK2 (.inr hdeg) hμ (fun i=>naL1 _ _) hφ
  (by rw[hx,add_zero];exact ha) (by rw[hx,add_zero])
  (by simp only[add_zero];exact le_rfl) hy hg h1 h2
local notation "activeSites" => clearSet (toE H) jets (hits fam jets H)
theorem safe_solo
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (fit:SafeGuide φ (toE H) g.d jets activeSites row)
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
 have hd:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 have hd₀:=Nat.mul_le_mul_right H.totalDegree (show 132024≤131071+D.natDegree by
  have:=τ.floor;omega)
 obtain⟨a,w,l,trim,m,e,δ,o,htest,ha,hpay⟩:=hr.get _ _ τ.floor τ.tight (hd₀.trans hd) hh₁ hd
 exact safe_forbid τ hh.toAtom h' g hR hφ hf hs he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt hv) fit hp.ok (by exact_mod_cast hv) htest ha hpay
open Deck
theorem safe_impossible{δ₀:Derivation ℤ Φ Φ}
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:Reach18.High H.totalDegree (Raw.index H) n j)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:YClip18.Strong H.totalDegree (Raw.index H) (excess H) n j)
  (hd:Follows φ (toE H) g.d δ₀)(hdg:(toE H).degreeOf 3=2)
  (hg:Plane.Flux18.Safe φ δ₀ (width (toE H))):False:=by
 obtain⟨r,l,hp,hq,hm,hz,h₁,h₂,_⟩:=hs
 have hc:=YClip18.supply_clear (E:=E) (ρ:=ρ) (H:=H) hp hh g
 have hw:WeightCap Fin.val (Raw.index H) (toE H):=Finset.sup_le_iff.mp hc.index.le
 have hlaw:Law (toE H) 3 H.totalDegree (Raw.index H):=
  ⟨hc.degree.le,hw,fun i _=>by omega⟩
 have hr:SafeGuide φ (toE H) g.d jets activeSites r:=
  ⟨⟨δ₀,hd,hg⟩,(width_bound _).trans (hc.index.le.trans hq.ge),hm,.intro hz (by omega),
   Runs18.ordinary (g.jets_at hc.inside) hc.vanishes (fun _ h=>(mem_filter.mp h).2)
    hlaw (hp.ok.positive.trans hp.ok.spacing) h₁ h₂⟩
 exact safe_solo τ hh g hφ hf hr hp hl.bound (hl.low hh g hH τ)
end Aster71.Swell.YClip18
end
end
