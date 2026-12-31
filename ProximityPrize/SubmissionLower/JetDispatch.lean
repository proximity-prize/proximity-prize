import ProximityPrize.SubmissionLower.EntrySelect
import ProximityPrize.SubmissionLower.JetSelect
import ProximityPrize.SubmissionLower.JetAffine
import ProximityPrize.SubmissionLower.SimpleGuard107
import ProximityPrize.SubmissionLower.Guard107
import ProximityPrize.SubmissionLower.JetInlet
import ProximityPrize.SubmissionLower.JetBand
import ProximityPrize.SubmissionLower.JetGrant1091
import ProximityPrize.SubmissionLower.Linear107
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Swell
section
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
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{χ:ℕ}
open Aster71.Step14
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
def JetAffine.MixedPair(χ b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),t<k+1∧y<r+1 ∧
  (JetAffine.Offer (Affine.lane χ) b u a w l e k y∨JetAffine.OfferF (Affine.lane χ) b u a w l e k y)

def JetAffine.SimpleOffer(χ b u a l e q t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),q*t<6*radius (simpleIndex χ b u)*(k+1)∧y<r+1 ∧
  (JetAffine.Offer (Affine.lane χ) b u a 0 l e k y∨JetAffine.OfferF (Affine.lane χ) b u a 0 l e k y)

theorem JetAffine.simpleOffer{u:ℕ}{xs:List Node}(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:JetAffine.lineChain χ b u a w l e 0 i xs=true):
  JetAffine.SimpleOffer χ b u a l e q t (bdr (simpleIndex χ b u) q 0 i xs t):=by
 have hd:q*t/(6*radius (simpleIndex χ b u))≤u*w/(6*radius u):=by
  refine le_trans (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) ?_
  unfold simpleIndex radius
  split_ifs<;>omega
 obtain⟨s,z,hs,hz,hh⟩:=JetAffine.line_march he hd h
 have hr:0<6*radius (simpleIndex χ b u):=by unfold radius;split_ifs<;>decide
 refine⟨s,z,?_,hz,hh⟩
 rw[Nat.mul_comm (6*radius (simpleIndex χ b u))]
 exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)

theorem rejectMJet(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)(hW:Banner.widthLin H=3)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roofLin φ l a w (n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:JetAffine.MixedLin χ b u₁ z₀ 0 l e n r)
  (hd:d≤2118)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · rw[←hW] at hu
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (mid_selectMExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · rw[←hW] at hu
   obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (mid_auctionSelectMFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


theorem rejectPairJet(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:LinearPermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:pderiv 2 (pderiv 3 H)≠0)(hW:DoubleCut.spanIndex 2 H=4)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w w w 2 (2*n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:JetAffine.MixedPair χ b u₁ z₀ 0 l e n r)
  (hd:d≤2118)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (mid_selectPairExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hW hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (mid_auctionSelectPairFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hW hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


theorem rejectSJet(hh:Full family J H b u₁ I₀)(g:MidConcrete k₀ family J)
  (hn:mid_cost (income b u₁)<I₀.card)(hgate:floorCash u₁≤cash b u₁)
  (hinc:mid_cost (Affine.budget (Affine.lane χ) b u₁)<I₀.card)(hp:core b u₁)(hr:ShortEq k₀ H)
  {z₀:ℕ}(permit:simplePermit b u₁ a w z₀)
  (htop:Clipped.endWeight H≤1)(hm:simpleIndex χ b u₁=5→pderiv 2 (pderiv 3 H)≠0)
  (hi:(u₁=5∧b=15)∨(u₁=7∧14≤b∧b≤17))
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (page:Affine.Basics (Affine.lane χ) b u₁ a w l e)
  (hs:JetAffine.SimpleOffer χ b u₁ z₀ l e (Banner.width H) n r)
  (hd:d≤2118)(he:e≤m)
  (ht:∀z∈clearSet H J I₀,∀i j:ℕ,47234*j+d*i≤r→hazard u₁*j≤m →
   h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)):
  False:=by
 obtain⟨k,y,hu,hy,ho|ho⟩:=hs
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   refine(hcost.toll hp page.bound hμ hk).not_gt
    (mid_selectSExtra hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆
 · obtain⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩:=ho.slope page.positive
   have hk₀:0<k:=by exact_mod_cast ho.step
   refine(hcost.toll hp page.bound hμ hk₀ hk).not_gt
    (mid_auctionSelectSFExtra hh g hn hgate hinc page.floor hp hr permit htop hm hi hφ hf ρ h₀ hroof page.small page.bound
     hμ hk₀ hk hτ hu ?_)
   intro z hz i j hij
   have h₁:0<κ:=lt_of_lt_of_le (by norm_num) hκ
   have h₂:(d:ℚ)≤κ*μ:=by rw[←ha];exact_mod_cast hd
   have h₃:κ*(μ*τ)<r+1:=hb.trans_lt hy
   have h₄:hazard u₁*(μ*τ)≤m:=hc.trans (Nat.cast_le.mpr he)
   obtain⟨h₅,h₆⟩:=Gauge.slant_index h₁ (by exact_mod_cast hκ:(47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
   exact ht z hz i j h₅ h₆


end
section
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
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
section
theorem n0ay(g:JetInlet ρ fam R E)(hh:MidPrimeCase fam jets R H)
  (hu:Raw.index H=7)(hb:14≤H.totalDegree)(ht:H.totalDegree≤15)
  (hsize:mid_cost 250219999999999998<(hits fam jets H).card)
  (he:Clipped.endWeight H≤1)(hd:pderiv 2 (pderiv 3 (toE H))=0):False:=by
 obtain⟨table⟩:=g.table
 have he':Clipped.endWeight (toE H)≤1:=(Clipped.base_top _).le.trans he
 have hf:=hh.full.mid_graph_countC_five table (hh.short)
  (show Raw.index H=5+2 from hu) (show H.totalDegree-1≤17 by omega)
  (by decide) (by decide) he' hd (by omega) (by omega)
  (show firstCost (↑(H.totalDegree-1:ℕ)) 5≤firstCost (↑(H.totalDegree-1:ℕ)) 5 from le_rfl)
 rw[hu] at hf
 apply hsize.not_ge
 exact(Nat.cast_le (α:=ℚ)).mp (hf.trans (by simpa only[Nat.cast_ofNat] using mid_priceSpare14 hb ht))

theorem JetTrace.plain14{gap p:ℕ}(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hcase:(Raw.index H=5∧H.totalDegree=15)∨(Raw.index H=7∧14≤H.totalDegree∧H.totalDegree≤17))
  (ht:Clipped.endWeight H≤1)
  (hw:3≤Banner.width (toE H)∧Banner.width (toE H)≤6)
  (hs:topSlope H=H.totalDegree+j)
  (hm:MidMeans ρ fam E H (data14 H r 0 gap p))
  (hp₀:p=0∨3≤p)
  (hcre:3≤p→ ∃y∈H.support,Finsupp.weight slope y=topSlope H∧y.degree=p)
  (hc:sheet.jetCheck (data14 H r 0 gap p) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 obtain⟨htest,hcut,_,hwin⟩:=Aster71.Step14.Sheet.jetTerms hc
 let f:=data14 H r 0 gap p
 change sheet.jetSimple f j=true at htest
 rw[Aster71.Step14.Sheet.jetSimple,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨hf,hb,ha,hlt,he,hw₁,hw₂,hb₁,hu,hz,hp,hpermit⟩,hchain⟩,hrest⟩:=htest
 have page:Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=
  ⟨hf,hb,ha,hlt,he,hw₁,hw₂⟩
 have hq:Banner.width (toE H)≤Raw.index H:=(Banner.width_bound _).trans hh.full.index.le
 have hwin':x.tallBasic (f.tallFund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
   (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true:=hwin
 rw[Aster71.Step14.Sheet.tip,Aster71.Step14.Sheet.edge,if_pos hz,if_pos hz] at hwin'
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.tallBasic_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant (f:=f) (j:=j) (μ:=μ) g hh hm hd rfl rfl hs (by intro h;cases h) (by intro h;cases h) (by intro h;cases h) (by intro h;cases h)
  (fun _=>hcre) (by intro h;change p=1 at h;clear * - hp₀ h;omega) (by intro h;change p=2 at h;clear * - hp₀ h;omega) hμ
 obtain⟨f₁,f₂,hFit⟩:=Jet.exists_fits τ.clean
 have hqD:D.natDegree<2130706433:=τ.tight.trans_lt (by decide)
 have htime:D.natDegree+D.roots.toFinset.card≤2118:=τ.toll
 have hpay:=Bevel.Window.tallLicensed hguard hr hdue
 obtain⟨table⟩:=g.table
 have ht':Clipped.endWeight (toE H)≤1:=by rw[Clipped.base_top];exact ht
 have hmix:simpleIndex f.lane H.totalDegree (Raw.index H)=5 →
   pderiv 2 (pderiv 3 (toE H))≠0:=by
  intro heq
  by_cases hi:Raw.index H=5
  · exact hh.mixed hi
  unfold simpleIndex at heq
  split at heq
  next hχ=>
   have hc:mid_cost 250219999999999998<(hits fam jets H).card:=by
    have h:mid_cost (Affine.budget (Affine.lane f.lane) H.totalDegree (Raw.index H))<(hits fam jets H).card:=hm.money
    rw[hχ.1] at h
    exact h
   intro hz
   have hr:=hcase.resolve_left (fun h=>hi h.1)
   exact n0ay g hh hr.1 hr.2.1 hχ.2 hc ht hz
  exact(hi heq).elim
 by_cases hcut5:f.u=5∧0<sheet.cut
 · rw[if_pos hcut5,Bool.and_eq_true,decide_eq_true_eq] at hrest
   obtain⟨⟨hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩:=hrest
   have hi:Raw.index H=5:=hcut5.1
   have hwidth:Banner.width (toE H)=5:=
    le_antisymm (hq.trans hi.le) (Plane.mixed_width (hh.mixed hi))
   have hZ:Clipped.endWeight (toE H)≤5:=
    (Clipped.base_top _).le.trans ((Bevel.index_caps H).1.trans hi.le)
   have hP:Bevel.topPair (toE H)≤5:=
    (SlopeTrim.base_pair _).le.trans ((Bevel.index_caps H).2.trans hi.le)
   have hS:Bevel.topSlope (toE H)=H.totalDegree+j:=(SlopeTrim.base_slope _).trans hs
   have hI:idx (toE H)=5:=(base_index _).trans hi
   let A:SlopeTrim.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-sheet.cut⟩
   have hA:A.allows (toE H):=by
    unfold SlopeTrim.FrameBounds.allows A
    dsimp only
    rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hs]
    exact⟨plan.meter.size,plan.meter.width,(Bevel.index_caps H).1.trans plan.meter.cap,
     (Bevel.index_caps H).2.trans plan.meter.joint,
     plan.meter.sloped.trans (Nat.sub_le_sub_left hcut _)⟩
   unfold A at hA
   rw[hz,hp] at hA
   have hw5:5≤ sheet.w:=hi.ge.trans hu
   have hw5':sheet.w-5≤ sheet.a-H.totalDegree:=by
    change sheet.w-Raw.index H≤ sheet.a-H.totalDegree at hw₂
    rwa[hi] at hw₂
   have hand:=SlopeTrim.FiveOrder.direct hw₁ hy₂ hY₂ hw5' hy₃ hY₃ hw5 hb₁ hg
    hφ (base_ne hh.prime.ne_zero) hA (base_degree _) hI hZ hP hS hwidth
   have charge:=Nodes.bound hand (by decide:0<5) hnodes
   have charge': ∑t∈range (sheet.w+1),SlopeTrim.increment A (A.residual (toE H))
     Banner.scale (Banner.width (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree
      (Raw.index H)) (Banner.width (toE H)) t≤ sheet.c:=by
    unfold A
    rw[hz,hp,hwidth]
    exact charge
   obtain⟨K₀,V₀,N₀,hK₀,hK,hJ,hN,hV,n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.jet_weighted_vault hh.toAtom τ.positive τ.splits hqD S 0 f₁ f₂ (z:=sheet.z) (q₀:=sheet.p) (w:=sheet.w)
    (Bevel.index_caps H).1 (Or.inr (by rw[hz])) (Bevel.index_caps H).2 (Or.inr (by rw[hp])) hs
    (Nat.sub_le_sub_left hcut _) SlopeTrim.plain_ord
    (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H)))
    hμ IRSProfile.card_index hpay hφ plan charge'
   simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hV
   have hwide:y∈Banner.roof φ sheet.l sheet.a sheet.w (n+1):=
    SlopeTrim.widen_plain (φ:=φ) (l:=sheet.l) (A:=A) (t:=n+1) hroof
   exact rejectSJet (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band (hh.short)
    hpermit ht' hmix hcase hφ hff ρ h₀ hwide page (JetAffine.simpleOffer he hq hn hchain)
    htime hstep (fun z hz i j h₁ h₂=>τ.jet_further_rad hh.toPrimeCase (by clear * - hcase;omega) hμ hφ hallow hN hK₀ hK hJ hFit hV hy hz h₁ h₂)
 rw[if_neg hcut5] at hrest
 simp only[Bool.and_eq_true] at hrest
 obtain⟨⟨⟨h3,h4⟩,h5⟩,h6⟩:=hrest
 have charge: ∑t∈range (sheet.w+1),Banner.increment sheet.a sheet.w H.totalDegree
   (Raw.index H) (Banner.width (toE H)) t*sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H)) t≤ sheet.c:=by
  have hw':Banner.width (toE H)=3∨Banner.width (toE H)=4 ∨
    Banner.width (toE H)=5∨Banner.width (toE H)=6:=by
   clear * - hw
   omega
  have ha':∃c d:ℕ,2*c+3*d=Banner.width (toE H)∧c+d≤H.totalDegree:=by
   have hbmin:3≤H.totalDegree:=by
    clear * - hcase
    omega
   clear * - hw' hbmin
   rcases hw' with h|h|h|h
   · exact⟨0,1,by omega,by omega⟩
   · exact⟨2,0,by omega,by omega⟩
   · exact⟨1,1,by omega,by omega⟩
   exact⟨0,2,by omega,by omega⟩
  have hplan:=ordinaryPlan_sound hw₁ hw₂ hb₁ hu hq ha'
  have hpos:0<Banner.width (toE H):=by clear * - hw;omega
  refine Nodes.bound hplan hpos ?_
  rcases hw' with hw'|hw'|hw'|hw'
  · rw[hw']
    exact h3
  · rw[hw']
    exact h4
  · rw[hw']
    exact h5
  have hu7:f.u=7:=by
   change Raw.index H=7
   clear * - hcase hq hw'
   omega
  rw[hw']
  rw[if_pos hu7] at h6
  exact h6
 obtain⟨K₀,V₀,N₀,hK₀,hK,hJ,hN,hV,n,hn,y,hy,hroof,h₀⟩:=Bevel.jet_full_vault hh.toAtom τ.positive τ.splits hqD S 0 f₁ f₂ (z:=sheet.z) (q₀:=sheet.p) (w:=sheet.w)
  (Bevel.index_caps H).1 (by rw[hz]) (Bevel.index_caps H).2 (by rw[hp]) hs.le (Or.inl hs)
  (bdr:=sheet.fast.cost (simpleIndex f.lane H.totalDegree (Raw.index H)) (Banner.width (toE H)))
  hμ IRSProfile.card_index hpay hφ plan charge
 simp only[payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hV
 exact rejectSJet (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band (hh.short)
  hpermit ht' hmix hcase hφ hff ρ h₀ hroof page (JetAffine.simpleOffer he hq hn hchain)
  htime hstep (fun z hz i j h₁ h₂=>τ.jet_further_rad hh.toPrimeCase (by clear * - hcase;omega) hμ hφ hallow hN hK₀ hK hJ hFit hV hy hz h₁ h₂)
end
section
theorem JetTrace.lin14{gap parity:ℕ}(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hpair:Bevel.topPair H=r)(hs:topSlope H=H.totalDegree+j)
  (hm:MidMeans ρ fam E H (data14 H r 1 gap parity))
  (hE:parity=1→H.totalDegree≤13∧summit H%2=0)
  (hO:parity=2→H.totalDegree≤13∧summit H%2=1)
  (hc:sheet.jetCheck (data14 H r 1 gap parity) j x=true)
  (hl:x.lower≤altitude (131071+D.natDegree) H)
  (hr:altitude (131071+D.natDegree) H≤x.upper):False:=by
 let f:=data14 H r 1 gap parity
 have htop:Clipped.endWeight (toE H)≤1:=(Clipped.base_top _).le.trans ht
 have hz:Clipped.endWeight (toE H)=1:=le_antisymm htop (mixedIndex14 hmix).1
 have hz':Clipped.endWeight H=1:=(Clipped.base_top (E:=E) _).symm.trans hz
 obtain⟨htest,hcut,hpad,hwin⟩:=Aster71.Step14.Sheet.jetTerms hc
 change sheet.jetLine f j=true at htest
 rw[Aster71.Step14.Sheet.jetLine,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨⟨_,hb₁,hw₁,hj⟩,hpage⟩,hrest⟩:=htest
 obtain⟨page,permit,hchain⟩:=JetAffine.linearPage_basic hpage
 have hwin':x.tallBasic (f.tallFund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
   (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true:=hwin
 obtain⟨hguard,hstep,hallow,plan⟩:=Bevel.Window.tallBasic_sound hwin' (by omega) τ.tight hl hr
  (altitude_degree _ hh.prime.ne_zero)
 have hq:Banner.widthLin (toE H)≤3:=by
  refine Koala73.Loom.cap_equiv.mpr fun x hx=> ?_
  have h₁:Contact.ord x≤6:=(Koala73.Loom.highest Fin.val (toE H) _ hx).trans
   (hh.full.index.le.trans hu.le)
  have h₂:Finsupp.weight Clipped.tag x≤1:=(Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
  rw[Clipped.tag_eq] at h₂
  rw[Contact.ord_eq] at h₁
  change Banner.tailLin x≤3
  rw[Banner.tail_eqLin]
  omega
 have hw:=le_antisymm hq (Plane.mixed_widthLin hmix)
 obtain⟨L,hL',hAL,φ,hφ,hff⟩:=field hh.full.prime
 choose μ hμ using fun i=>precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
 have hdue:=τ.grant (f:=f) (j:=j) (μ:=μ) g hh hm hd rfl rfl hs (by intro h;cases h) (by intro h;cases h) (fun _=>hpair) (fun _=>⟨hu,ht⟩) (by intro h;cases h) hE hO hμ
 obtain⟨f₁,f₂,hFit⟩:=Jet.exists_fits τ.clean
 have hqD:D.natDegree<2130706433:=τ.tight.trans_lt (by decide)
 have htime:D.natDegree+D.roots.toFinset.card≤2118:=τ.toll
 have hpay:=Bevel.Window.tallLicensed hguard hr hdue
 have ht₀:Clipped.endWeight H≤sheet.tip f ∧
   (Clipped.endWeight H=sheet.tip f∨sheet.w-Raw.index H≤sheet.z-sheet.tip f) ∧
   Bevel.topPair H≤sheet.edge f ∧
   (Bevel.topPair H=sheet.edge f∨sheet.w-Raw.index H≤sheet.p-sheet.edge f):=by
  unfold Aster71.Step14.Sheet.tip Aster71.Step14.Sheet.edge
  by_cases he:sheet.z=sheet.w
  · rw[if_pos he,if_pos he,he,hpad he]
    exact⟨(Bevel.index_caps H).1,Or.inr le_rfl,(Bevel.index_caps H).2,Or.inr le_rfl⟩
  rw[if_neg he,if_neg he]
  exact⟨ht,Or.inl hz',hpair.le,Or.inl hpair⟩
 obtain⟨ht₀,hz₀,hp₀,hp₁⟩:=ht₀
 have allowed (d:ℕ) (hd:d≤x.trim):
   SlopeTrim.FrameBounds.allows ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-d⟩ (toE H):=by
  unfold SlopeTrim.FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hs]
  exact⟨plan.meter.size,plan.meter.width,ht₀.trans plan.meter.cap,hp₀.trans plan.meter.joint,
   plan.meter.sloped.trans (Nat.sub_le_sub_left hd _)⟩
 have hp':Bevel.topPair (toE H)=r:=(SlopeTrim.base_pair _).trans hpair
 have hs':Bevel.topSlope (toE H)=H.totalDegree+j:=(SlopeTrim.base_slope _).trans hs
 have hi':idx (toE H)=6:=(base_index _).trans hu
 have hoff:(fun i=>payAt x.level x.stride 0 (μ i))=fun i=>x.level-x.stride*μ i:=by
  funext i
  simp[payAt,Sprig.supplement]
 obtain⟨table⟩:=g.table
 have hpage':Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d:=
  hu.symm ▸ page
 have hpermit:LinearPermit H.totalDegree (Raw.index H) sheet.a sheet.w sheet.alt:=hu.symm ▸ permit
 by_cases hzero:sheet.cut=0
 · rw[if_pos hzero] at hrest
   rw[Aster71.Step14.Sheet.bare,Bool.and_eq_true,decide_eq_true_eq] at hrest
   have hA:SlopeTrim.FrameBounds.allows ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w⟩ (toE H):=
    allowed 0 (Nat.zero_le _)
   have hand:=SlopeTrim.Bare.direct hrest.1.1 hrest.1.2 hw₁ hb₁ hj hφ
    (base_ne hh.prime.ne_zero) hA (base_degree _) hi' hz hp' hs' hw
   have charge:=Nodes.double_bound hand (by decide:0<9) hrest.2
   obtain⟨K₀,V₀,N₀,hK₀,hK,hJ,hN,hV,n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.jet_weighted_vault hh.toAtom τ.positive τ.splits hqD S 0 f₁ f₂ ht₀ hz₀ hp₀ hp₁ hs
    (Nat.sub_le _ _) SlopeTrim.linear_ord (bdr:=sheet.fast.cost 5 9)
    hμ IRSProfile.card_index hpay hφ plan charge
   rw[hoff] at hV
   have ho:JetAffine.MixedLin f.lane H.totalDegree (Raw.index H) sheet.alt 0 sheet.l sheet.d n
     (sheet.fast.cost 5 9 n):=by
    rw[hu]
    have hk:3*n/4≤6*sheet.w/(6*radius 6):=by rw[show 6*radius 6=6 by decide];omega
    obtain⟨s,y,hs,hy,hO⟩:=JetAffine.line_march page.positive hk hchain
    rw[Nodes.cost,bdr,show 6*radius 5=12 by decide,show 9*n/12=3*n/4 by omega]
    exact⟨s,y,by omega,hy,hO⟩
   exact rejectMJet (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band (hh.short)
    hpermit htop hmix hw hφ hff ρ h₀ (SlopeTrim.widen_linear hroof) hpage' ho
    htime hstep (fun z hz i j h₁ h₂=>τ.jet_further_rad hh.toPrimeCase (by clear * - hu;omega) hμ hφ hallow hN hK₀ hK hJ hFit hV hy hz h₁ h₂)
 rw[if_neg hzero] at hrest
 simp only[Aster71.Step14.Sheet.paired,Bool.and_eq_true,decide_eq_true_eq] at hrest
 obtain⟨⟨hr₂,hz₂,hp₂,hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩:=hrest
 have hA:=allowed sheet.cut hcut
 rw[hz₂,hp₂] at hA
 have hp₂':Bevel.topPair (toE H)=2:=hp'.trans hr₂
 have hand:=SlopeTrim.PairOrder.direct page.large hy₂ hY₂ page.residual hy₃ hY₃ hw₁ hb₁ hg
  hφ (base_ne hh.prime.ne_zero) hA (base_degree _) hi' hz hp₂' hs'
 have charge:=Nodes.bound hand (by decide:0<6) hnodes
 let A:SlopeTrim.FrameBounds:=⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-sheet.cut⟩
 have charge': ∑t∈range (sheet.w+1),SlopeTrim.increment A (A.residual (toE H)) DoubleCut.tag
   (Bevel.topPair (toE H)) t*sheet.fast.cost 6 6 t≤ sheet.c:=by
  unfold A
  rw[hz₂,hp₂]
  exact charge
 obtain⟨K₀,V₀,N₀,hK₀,hK,hJ,hN,hV,n,hn,y,hy,hroof,h₀⟩:=SlopeTrim.jet_weighted_vault hh.toAtom τ.positive τ.splits hqD S 0 f₁ f₂ ht₀ hz₀ hp₀ hp₁ hs
  (Nat.sub_le_sub_left hcut _) SlopeTrim.tag_ord (bdr:=sheet.fast.cost 6 6)
  hμ IRSProfile.card_index hpay hφ plan charge'
 rw[hoff] at hV
 rw[hz₂,hp₂] at hroof
 have ho:JetAffine.MixedPair f.lane H.totalDegree (Raw.index H) sheet.alt 0 sheet.l sheet.d n
   (sheet.fast.cost 6 6 n):=by
  rw[hu]
  have hk:6*n/(6*radius 6)≤6*sheet.w/(6*radius 6):=
   Nat.div_le_div_right (Nat.mul_le_mul_left 6 hn)
  obtain⟨s,y,hs,hy,hO⟩:=JetAffine.line_march page.positive hk hchain
  rw[show 6*radius 6=6 by decide] at hs
  exact⟨s,y,by omega,hy,hO⟩
 have hW:DoubleCut.spanIndex 2 (toE H)=4:=(SlopeTrim.span_two _).trans (by rw[hp₂'])
 exact rejectPairJet (χ:=f.lane) hh.full table hh.raised hgate hm.money hh.band (hh.short)
  hpermit htop hmix hW hφ hff ρ h₀ (SlopeTrim.widen_tag hroof) hpage' ho
  htime hstep (fun z hz i j h₁ h₂=>τ.jet_further_rad hh.toPrimeCase (by clear * - hu;omega) hμ hφ hallow hN hK₀ hK hJ hFit hV hy hz h₁ h₂)
end
end
end Aster71.Swell
end
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000

noncomputable section
namespace Aster71.Swell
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
open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable{f:Info}{x:Bevel.Window}{sheet:Aster71.Step14.Sheet}
inductive JetReady14(b u r t g i j:ℕ):Prop where
 | fixed (h:Aster71.Step14.JetCovered ⟨b,u,r,t,0,0⟩ g i j)
 | pair (h₁:Aster71.Step14.JetCovered ⟨b,u,r,t,1,0⟩ g i j) (h₂:Aster71.Step14.JetCovered ⟨b,u,r,t,2,0⟩ g i j)
 | both (ht:t=1) (hb:b≤13) (h₁:Aster71.Step14.JetCovered ⟨b,u,r,t,1,1⟩ g i j) (h₂:Aster71.Step14.JetCovered ⟨b,u,r,t,1,2⟩ g i j)
  (h₃:Aster71.Step14.JetCovered ⟨b,u,r,t,2,1⟩ g i j)(h₄:Aster71.Step14.JetCovered ⟨b,u,r,t,2,2⟩ g i j)

theorem JetReady14.get(g:JetInlet ρ fam R E)(hh:MidPrimeCase fam jets R H)
  (h:JetReady14 H.totalDegree (Raw.index H) r t v i j):
  ∃gap parity:ℕ,MidMeans ρ fam E H (data14 H r t gap parity) ∧
   (parity=1→H.totalDegree≤13∧summit H%2=0) ∧
   (parity=2→H.totalDegree≤13∧summit H%2=1) ∧
   (t=2→parity=0) ∧
   Aster71.Step14.JetCovered (data14 H r t gap parity) v i j:=by
 have hsplit:∃gap:ℕ,(gap=1∨gap=2)∧ ∀p,MidMeans ρ fam E H (data14 H r t gap p):=by
  by_cases hg:twoSpare14 ρ fam E H
  · exact⟨1,Or.inl rfl,fun _=>⟨by simpa[data14,Info.lane,Affine.lane,Affine.budget] using hh.raised,fun _=>hg⟩⟩
  have hv:mid_cost 250219999999999998<(hits fam jets H).card:=by
   have hs:=card_filter_add_card_filter_not (s:=fam.labels)
    (fun z=>eval (jets z) (toE H)=0)
   have htot:=g.count
   unfold twoSpare14 at hg
   unfold hits locus
   clear * - hg hs htot
   unfold mid_cost
   omega
  exact⟨2,Or.inr rfl,fun _=>⟨by simpa[data14,Info.lane,Affine.lane,Affine.budget] using hv,fun h=>by cases h⟩⟩
 obtain⟨gap,hg,hm⟩:=hsplit
 cases h with
 | fixed h=>exact⟨0,0,MidMeans.standard hh rfl,by omega,by omega,by omega,h⟩
 | pair h₁ h₂=>
  refine⟨gap,0,hm 0,by omega,by omega,by omega,?_⟩
  rcases hg with rfl|rfl
  · exact h₁
  exact h₂
 | both ht hb h₁ h₂ h₃ h₄=>
  by_cases he:summit H%2=0
  · refine⟨gap,1,hm 1,fun _=>⟨hb,he⟩,by omega,by omega,?_⟩
    rcases hg with rfl|rfl
    · exact h₁
    exact h₃
  refine⟨gap,2,hm 2,by omega,fun _=>⟨hb,by omega⟩,by omega,?_⟩
  rcases hg with rfl|rfl
  · exact h₂
  exact h₄

theorem JetTrace.routeLin14(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hu:Raw.index H=6)(ht:Clipped.endWeight H≤1)
  (hmix:pderiv 2 (pderiv 3 (toE H))≠0)
  (hs:topSlope H=H.totalDegree+v)
  (hl:i≤ altitude (131071+D.natDegree) H)(hr:altitude (131071+D.natDegree) H<j)
  (hc:JetReady14 H.totalDegree (Raw.index H) (Bevel.topPair H) 1 v i j):False:=by
 obtain⟨gap,p,hm,hE,hO,_,hc⟩:=hc.get g hh
 obtain⟨sheet,x,h₁,h₂,hc⟩:=hc _ hl hr
 exact τ.lin14 g hh hd hgate hu ht hmix rfl hs hm hE hO hc h₁ h₂

inductive PlainJetReady14(b u g i j:ℕ):Prop where
 | fixed (h:Aster71.Step14.JetCovered ⟨b,u,3,0,0,0⟩ g i j)
 | pair (h₁:Aster71.Step14.JetCovered ⟨b,u,3,0,1,0⟩ g i j)
   (h₂:Aster71.Step14.JetCovered ⟨b,u,3,0,2,0⟩ g i j)
 | crest (h:∀d,b+g≤d+u→d≤b→ Aster71.Step14.JetCovered ⟨b,u,3,0,0,d⟩ g i j)

theorem JetTrace.routePlain14(τ:JetTrace ρ fam D S)(g:JetInlet ρ fam R E)
  (hh:MidPrimeCase fam jets R H)(hd:980<D.natDegree)
  (hgate:floorCash (Raw.index H)≤cash H.totalDegree (Raw.index H))
  (hcase:(Raw.index H=5∧H.totalDegree=15)∨(Raw.index H=7∧14≤H.totalDegree∧H.totalDegree≤17))
  (ht:Clipped.endWeight H≤1)
  (hw:3≤Banner.width (toE H)∧Banner.width (toE H)≤6)
  (hs:topSlope H=H.totalDegree+v)
  (hl:i≤ altitude (131071+D.natDegree) H)(hr:altitude (131071+D.natDegree) H<j)
  (hc:PlainJetReady14 H.totalDegree (Raw.index H) v i j):False:=by
 have finish (gap p:ℕ) (hm:MidMeans ρ fam E H (data14 H 3 0 gap p))
   (hp:p=0∨3≤p)
   (hcre:3≤p→ ∃y∈H.support,Finsupp.weight slope y=topSlope H∧y.degree=p)
   (cv:Aster71.Step14.JetCovered (data14 H 3 0 gap p) v i j):False:=by
  obtain⟨sheet,x,h₁,h₂,hc⟩:=cv _ hl hr
  exact τ.plain14 g hh hd hgate hcase ht hw hs hm hp hcre hc h₁ h₂
 cases hc with
 | fixed cv=>exact finish 0 0 (MidMeans.standard hh rfl) (Or.inl rfl) (by omega) cv
 | pair h₁ h₂=>
  by_cases hg:twoSpare14 ρ fam E H
  · refine finish 1 0 ⟨?_,fun _=>hg⟩ (Or.inl rfl) (by omega) h₁
    simpa[data14,Info.lane,Affine.lane,Affine.budget] using hh.raised
  have hv:mid_cost 250219999999999998<(hits fam jets H).card:=by
   have hs:=card_filter_add_card_filter_not (s:=fam.labels)
    (fun z=>eval (jets z) (toE H)=0)
   have htot:=g.count
   unfold twoSpare14 at hg
   unfold hits locus
   clear * - hg hs htot
   unfold mid_cost
   omega
  refine finish 2 0 ⟨?_,fun h=>by cases h⟩ (Or.inl rfl) (by omega) h₂
  simpa[data14,Info.lane,Affine.lane,Affine.budget] using hv
 | crest cv=>
  obtain⟨y,hy,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hh.prime.ne_zero)
   (fun z=>Finsupp.weight slope z)
  have ht':Finsupp.weight slope y=topSlope H:=he.symm
  have hd':y.degree≤H.totalDegree:=le_totalDegree hy
  have hw':Contact.ord y≤Raw.index H:=Finset.le_sup (f:=fun z:Shape=>Contact.ord z) hy
  have hmin:H.totalDegree+v≤y.degree+Raw.index H:=by
   clear * - ht' hw' hs
   rw[slope_eq] at ht'
   rw[Contact.ord_eq] at hw'
   omega
  have hn:3≤y.degree:=by clear * - hmin hcase;omega
  exact finish 0 y.degree (MidMeans.standard hh rfl) (Or.inr hn) (fun _=>⟨y,hy,ht',rfl⟩)
   (cv y.degree hmin hd')
end Aster71.Swell
end
