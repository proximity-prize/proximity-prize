import ProximityPrize.SubmissionLower.YBAngle18
import ProximityPrize.SubmissionLower.YBJoin18
import ProximityPrize.SubmissionLower.QuickTier18
import ProximityPrize.SubmissionLower.FieldPairs18
import ProximityPrize.SubmissionLower.MicroPairs18
import ProximityPrize.SubmissionLower.EightJoin18
import ProximityPrize.SubmissionLower.SmallRuns18
import ProximityPrize.SubmissionLower.DirectMore18
import ProximityPrize.SubmissionLower.River18
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane Plane.BM18 Pool Gauge Deck
variable{x:Fin 4→E}{d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
theorem degreeBoundSmall[Infinite E][CharP Φ 2130706433]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Deck.Follows φ H d₀ δ)
  (hg:H.degreeOf 3=2)(hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hb:3≤H.totalDegree)(hb':H.totalDegree≤39)(hu:0< idx H)
  (ha:w≤a)(hba:H.totalDegree≤a)(huw:idx H≤w)
  (hk:0<k)(hl:l<4000000)(ht:12*H.totalDegree*a<2130706433)
  (hv:V≤roof φ l a w (w+1))
  (hbad:∀P∈V,P≠0→ ¬Gauge.Guarded E δ P k):
  finrank E V≤(l-k)*degreeCut H.totalDegree (idx H) a w (k+1):=by
 letI:Module.Finite E V:=Submodule.finiteDimensional_of_le hv
 have hl' (P) (hP:P∈V):natDegree P≤l:=(mem_palette.mp (hv hP)).1
 by_cases hv':∃P∈V,P≠0
 · obtain⟨P,hP,hz,hdiv⟩:=common hk (show l<2130706433 by omega) hl' hv'
   have hu':=hbad P hP hz
   unfold Guarded at hu'
   push Not at hu'
   obtain⟨f,hf',he,hm,i,hi⟩:=hu'
   obtain⟨hir,hm',_⟩:=good hz hf'
   letI:Fact (Irreducible f):=⟨hir⟩
   have hd':δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
   have ht':Transcendental (base φ 2) (f.coeff i):=fun ha'=>
    hi (constant_of_fixed hp hf hn hd (by omega:H.totalDegree<2130706433)
     (ribbon_total hf hz hf' (hv hP) i) (copies_pos hf') (by nlinarith) ha' hd')
   have ht₂:k<(f^(k+1)).natDegree:=by
    rw[natDegree_pow]
    have h₀:0<f.natDegree:=Irreducible.natDegree_pos hir
    nlinarith
   refine(leader_narrow (Q:=face φ a w) ht₂ hl' (hdiv f hf' hm)
    (fun P hP=>(mem_palette.mp (hv hP)).2)).trans (Nat.mul_le_mul_left _ ?_)
   exact stationaryDegree hp hf hn hd hg hx hs hu hm' he ht'
 push Not at hv'
 have hz:V=⊥ := eq_bot_iff.mpr fun P h=>by rw[hv' P h];exact Submodule.zero_mem _
 subst V
 simp
end Aster71.Banner.Brunn18
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.BMSmall18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
 {o:Tiers}{row:Lane18}
variable{q trim:ℕ}
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][Infinite E][CharP Φ 2130706433]
 {R H:Form k}{D:Polynomial k}{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
 {π:Labels k →ₗ[k] Labels k}{δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem interpolateSmall{x:Fin 4→E}(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (S:Axis k)(hlarge:w≤a)(hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:(toE H).degreeOf 3=2)(hx:eval x (toE H)=0)(hse:eval x (pderiv 3 (toE H))≠0)
  (hb:3≤H.totalDegree)(hb':H.totalDegree≤39)(hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)(hcheck:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (hM:YClip18.Funding H.totalDegree (Raw.index H) (YClip18.excess H) trim (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):
  ∃i y,Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈towerSpace φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) y,
   h∈roof φ l a w (w+1)∧h≠0∧Guarded E δ₀ h i:=by
 have h₁:=YClip18.ledger_forbid hh hD S hf hc hφ hM
 have hne:(toE H)≠0:=base_ne hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(base_degree _).le.trans hM.bounds.1
 have h₃:idx (toE H)≤w:=(base_index _).le.trans hM.bounds.2
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[base_degree,base_index];exact hsmall
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl⟩,hcheck⟩:=hcheck
 have hsm:12*(toE H).totalDegree*a<2130706433:=by rwa[base_degree]
 have htest:Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p
   (Angular18.last 6 row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[Ledger18.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<Angular18.last 6 row.q (Raw.index H) w:=by
  simp only[Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact htest.1.1.1
 refine Flux18.trimmed (P:=fun i h=>Guarded E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · rw[roof,palette_dim,Angle18.rank_main hφ hne h₂ h₃ hlarge h₄,base_degree,base_index]
   exact le_rfl
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    simp only[Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at hnode
    exact hnode.1.1.1
   have hh':=Brunn18.degreeBoundSmall hφ hr hn hd hg hx hse
    (by rwa[base_degree]) (by rwa[base_degree]) (by rwa[base_index])
    hlarge h₂ h₃ hi hl hsm hs hbad
   rwa[base_degree,base_index] at hh'
 intro h h₀ hz
 by_contra hbad
 have hfit:=Angular18.Fits.short (φ:=φ) (δ₀:=δ₀) hg hQ (le_rfl:Angle18.width (toE H)≤_)
 have hh:=Angular18.detect hφ hr hn hd hv hfit hpos hsm hl h₀ hz hbad
 rw[base_index] at hh
 exact Angular18.endpoint hφ hr hn hQ h₀ hz hh
end Aster71.Swell.BMSmall18
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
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
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
namespace BMSmall18
open Deck
variable{δ₀:Derivation ℤ Φ Φ}
theorem forbidSmall{trim:ℕ}
  (τ:JetTrace18 ρ fam D S)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
  (g:MidConcrete k fam jets)(hR:ShortEq k (toE H))
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:I₀⊆hits fam jets H)
  (he:∀z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
  (ht₀:1<I₀.card)
  (ht:2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
  (hd:Follows φ (toE H) g.d δ₀)
  (hrun:Runs18 (toE H) g.d jets I₀ row.s row.t)
  (hdg:(toE H).degreeOf 3=2)(hhz:row.hazard=2)
  (hbl:3≤H.totalDegree)(hbh:H.totalDegree≤39)(hu:0<Raw.index H)
  (hQ:width (toE H)≤row.q)
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test o row H.totalDegree (Raw.index H) a w l e p=true)
  (ha:Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
  (hlarge:w≤a)(hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf₀:YClip18.Funding H.totalDegree (Raw.index H) (YClip18.excess H) trim (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 choose μ hμ using fun i=>precision_exists hA (grid ρ i) (word ρ fam i)
 have hsep:φ (pderiv 3 (toE H))≠0:=fun h₀=>
  partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
 have hb:(toE H).totalDegree<2130706433:=
  h.degree.le.trans_lt (h.small.trans_lt (by decide))
 obtain⟨z,hz⟩:=h.nonempty
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=interpolateSmall hA τ.positive S hlarge hsmall
  hμ IRSProfile.card_index hφ hf hsep hd hb hdg (h.vanishes _ hz) (he _ hz) hbl hbh hu hQ hp hf₀
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hp
 refine Direct18.reject (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2 hnode τ.tight ?_
 intro z hz i' j' h1 h2
 have hvis:z∈visible (toE H) (toE (1:Form k)) jets (hits fam jets H):=by
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs hz,he z hz⟩,by simp⟩
 have hx:altitude (131071+D.natDegree) (1:Form k)=0:=by
  simp[Raw.altitude,weightedTotalDegree,support_one,Finsupp.weight_apply]
 have heq:(toE H).degreeOf 3=H.degreeOf 3:=by
  rw[degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
 rw[heq] at hdg
 exact τ.naK2 (.inr ⟨hhz,by omega⟩) hμ (fun i=>naL1 _ _) hφ
  (by rw[hx,add_zero];exact ha) (by rw[hx,add_zero])
  (by simp only[add_zero];exact le_rfl) hP hvis h1 h2
variable{G:MvPolynomial Coord E}
local notation "screen" => visible (toE H) G jets (hits fam jets H)
def ScreenedShort(b u g n j:ℕ):Prop:=
 ∃(m p:ℕ) (row:Lane18),720*m+Angular18.screenRate b u≤720*n ∧
  Lane18.Allowed b u row∧Grant18 b u m p 0∧Fund b u g p (132024*b) j row ∧
  row.hazard=2∧row.q=u∧row.s=2*b-4∧row.t=2*u-8-(if u=6 then 1 else 2)
theorem visibleSmall
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hbl:3≤H.totalDegree)(hbh:H.totalDegree≤39)(hu:0<Raw.index H)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6))(hno:¬ (toE H)∣G)
  (hrun:Runs18 (toE H) g.d jets screen (2*H.totalDegree-4) (2*Raw.index H-8-(if Raw.index H=6 then 1 else 2)))
  (hplans:ScreenedShort H.totalDegree (Raw.index H) (YClip18.excess H) n j)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨m₀,p,row,hcost,hok,hc,hr,hz,hq,hs',ht'⟩:=hplans
 have hQ:width (toE H)≤row.q:=hq.symm ▸ (width_bound _).trans hh.full.index.le
 rw[←hs',←ht'] at hrun
 have hv:=Angular18.regular hc hh.full g.toMidSetup hh.large hcost hG hno
 have ht:=hc.large.trans_lt hv
 have hs:screen⊆hits fam jets H:=(filter_subset _ _).trans (filter_subset _ _)
 have h':=hh.full.restrict hs (card_pos.mp (lt_trans (by decide) ht))
 have hR:ShortEq k (toE H):=
  (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
 have he:∀z∈screen,eval (jets z) (pderiv 3 (toE H))≠0:=
  fun _ hz=>(mem_filter.mp (mem_filter.mp hz).1).2
 have hdeg:=altitude_degree (131071+D.natDegree) hh.prime.ne_zero
 have hd₀:=Nat.mul_le_mul_right H.totalDegree (show 132024≤131071+D.natDegree by
  have:=τ.floor;omega)
 obtain⟨a,w,l,trim,m,e,δ,o,hlarge,hsmall,htest,ha,hpay⟩:=hr.get _ _ τ.floor τ.tight (hd₀.trans hdeg) hh₁ hdeg
 rw[zero_add] at hv
 exact forbidSmall τ hh.toAtom h' g hR hφ hf hs he ((by decide:1<10000000000000000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hz hbl hbh hu hQ hok (by exact_mod_cast hv)
  htest ha hlarge hsmall hpay
theorem screenShort
  (hl:Reach18.High b u (unit18*q) j)
  (hs:Reach18.Strong b u (unit18*q) j)
  (h₀:LineResult18 b u q)
  (hbl:3≤b)(hbh:b≤39)(hu:6≤u)(hu':u≤17)
  (hplan:∀γ≤u,ScreenedShort b u γ (unit18*q) j):Bound18 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g p r hb hi
 have hlow:=h₀ p r hb hi
 subst b u
 obtain⟨_,_,_,_,_,c,h₁,h₂⟩:=p.chord
 obtain⟨_,_,hτ⟩:=nau9 ρ c h₁ h₂
 obtain⟨L,hL,hEL,φ,hφ,hf⟩:=field (E:=E) r.full.prime
 have hx:=p.widebox r.toAtom
 obtain⟨δ₀,hd⟩:=has_shift hφ hf g.d
 have hstrong:=YClip18.Strong.plain (γ:=YClip18.excess H) hs
 obtain⟨hdg,hm⟩:=YClip18.rigid hτ r g c.fixed hx hl hu' hφ hf hstrong
 have hdeg:(MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3=2:=by omega
 obtain⟨hG,hno⟩:=Flux18.screening r.full hdeg
 rcases ShortRows18.run_or_guard r.full g hφ hf hd hdeg le_rfl hbl hbh le_rfl hu
   (v:=if Raw.index H=6 then 1 else 2) (by split<;>omega) with hrun|h
 · exact visibleSmall hτ r g hφ hf hd hdeg hbl hbh (by omega) hG hno hrun
    (hplan _ (YClip18.excess_le H)) hl.bound (hl.low r g hx hτ)
 exact YClip18.safe_impossible hτ r g hx hl hφ hf hstrong hd hdeg h
end BMSmall18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 60000
noncomputable section
namespace Aster71.Swell.Reach18
open Contact
theorem high19_6:High 19 6 54600000000000000 2866333:=by
 refine⟨by decide,by decide+kernel,[⟨4597,2721,4650,76,2877983,28599728814897⟩,⟨4757,2831,4833,79,2902613,33443484347357⟩,⟨5254,3169,5381,88,2963995,51968247468547⟩,⟨3877,2400,3978,63,3074885,16690598298328⟩,⟨1348,857,1412,22,3412223,269120560741⟩,⟨4741,3287,5034,71,3764274,55058112590536⟩,⟨5202,3758,5721,76,4457375,96823491390238⟩],?_⟩
 decide+kernel
private def nAQ0:List Window18:=[⟨713953,353678,2632158,⟨702717,11992,2597925,10549704462581749690301⟩,⟨7084983943178452961800909,212627341,(Aster71.Swell.pairs18 25 13099 98045069 590852 13098 0 3 1504656 0x3dc1ad14f5b7679ad4a9fdb7066c430673f27c95127afd67e5da03c57ef87d72f366d944559fabcded3851b019cce11f618ca63ff25ada9658e8526dafbac052)⟩⟩,⟨980665,497892,3205258,⟨977371,16726,2687394,40429167910753652091924⟩,⟨27070544138333313357296992,295081686,(Aster71.Swell.mesh18 82982 3 2 130706384 9224247 [5336261,3997746,2850993,2000926,1412270,1015778])⟩⟩,⟨1215975,662803,3755494,⟨1230640,20613,2866333,115943826457161027234106⟩,⟨77845705580936973060873115,388233412,(Aster71.Swell.mesh18 294579 8 2 162936454 13119420 [7336714,5321448,3679320,2520257,1745378,1237793])⟩⟩]
private theorem nsN1:
  ready18 19 6 54533596437 6000000000000 2866333 ⟨6,36,7,2,2,88335⟩ (132024*19) nAQ0=true:=by rw[← Aster71.Swell.readyQ18_eq];decide +kernel
theorem nh3H:Strong 19 6 54600000000000000 2866333:=by
 refine⟨⟨6,36,7,2,2,88335⟩,6000000000000,⟨?_,54533596437,?_,naa2 nsN1⟩,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,488,8261589,114800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
end Aster71.Swell.Reach18
end
namespace Aster71.Swell.BMSmall18
private def nfL2:List YClip18.Window:=[
 ⟨275807,139079,1534830,0,⟨272867,4674,2628104,245772717452761873546⟩,⟨204205816011392184875996,152728313,(Aster71.Swell.mesh18 49671 5 1 29572175 5162337 [2168180,1226757,696844,413977,261934,174199,121098,88422,349916,11010,1915])⟩⟩,
 ⟨912383,479126,3983391,0,⟨907561,15149,2741129,32947003988362111688765⟩,⟨28917063769366931076083995,523788837,(Aster71.Swell.mesh18 136893 2 1 109880501 58055750 [8939017,3047005,1798936,1650766])⟩⟩,
 ⟨1128290,632697,3872511,0,⟨1130502,18429,2866333,91277787901662196830827⟩,⟨91435885246198302785664047,689165421,[(158174,193049953),(316348,351841887),(474522,519314400)]⟩⟩]
private theorem nsK0:ready 19 6 0 54528021520 2866333 ⟨6,34,3,1,2,88726⟩ 2550001 nfL2=true:=by
 rw [←BMSmall18.readyRush18_eq]
 decide+kernel
private theorem nm9V:nfL2.all (fun z=>decide (z.trim=0))=true:=by
 decide+kernel
private theorem na2a(γ:ℕ):Fund 19 6 γ 54528021520 2550001 2866333 ⟨6,34,3,1,2,88726⟩:=
 ready_sound (ready_zero nsK0 nm9V)
private def nCM3:List YClip18.Window:=[
 ⟨751179,374775,3859657,140421,⟨736701,12669,2550000,12935511338700447518613⟩,⟨12905387456748710155520857,410900915,[(93693,123120982),(187387,213286708),(281081,310311332)]⟩⟩]
private theorem nsJ3:ready 19 6 0 54528021520 2550000 ⟨6,34,3,1,2,88726⟩ 2508456 nCM3=true:=by
 rw [←BMSmall18.readyRush18_eq]
 decide+kernel
private theorem nnt0:Fund 19 6 0 54528021520 2508456 2550000 ⟨6,34,3,1,2,88726⟩:=
 ready_sound nsJ3
private def nCM4:List YClip18.Window:=[
 ⟨730802,363644,3863668,136364,⟨716290,12296,2550000,11528608050485182710579⟩,⟨11496576125127187653245811,398957773,[(90911,120102980),(181822,207316113),(272733,301358362)]⟩⟩]
private theorem nsJ4:ready 19 6 1 54528021520 2550000 ⟨6,34,3,1,2,88726⟩ 2508456 nCM4=true:=by
 rw [←BMSmall18.readyRush18_eq]
 decide+kernel
private theorem nnt1:Fund 19 6 1 54528021520 2508456 2550000 ⟨6,34,3,1,2,88726⟩:=
 ready_sound nsJ4
private def nCM5:List YClip18.Window:=[
 ⟨730949,362131,3966811,137186,⟨715888,12261,2550000,11436293954635892275373⟩,⟨10811758750415557776913851,397552090,(Aster71.Swell.mesh18 72426 1 1 105246231 65551547 [7385987,3126655])⟩⟩]
private theorem nsJ5:ready 19 6 2 54528021520 2550000 ⟨6,34,3,1,2,88726⟩ 2508456 nCM5=true:=by
 rw [←BMSmall18.readyRush18_eq]
 decide+kernel
private theorem nnt2:Fund 19 6 2 54528021520 2508456 2550000 ⟨6,34,3,1,2,88726⟩:=
 ready_sound nsJ5
private def nCM6:List YClip18.Window:=[
 ⟨714465,356775,3924944,135777,⟨700057,12006,2550000,10620293835916925169698⟩,⟨9555952610350020684156534,391756847,(Aster71.Swell.mesh18 305807 6 1 89036429 40771224 [7762538,2839998,1279747,2026286])⟩⟩]
private theorem nsJ6:ready 19 6 3 54528021520 2550000 ⟨6,34,3,1,2,88726⟩ 2508456 nCM6=true:=by
 rw [←BMSmall18.readyRush18_eq]
 decide+kernel
private theorem nnt3:Fund 19 6 3 54528021520 2508456 2550000 ⟨6,34,3,1,2,88726⟩:=
 ready_sound nsJ6
private def nCM7:List YClip18.Window:=[
 ⟨717940,352969,3921729,139967,⟨702094,11969,2550000,10480964204422440188458⟩,⟨8999292516594310983088253,387607759,(Aster71.Swell.mesh18 156875 4 1 81731134 27509963 [7371819,3134005,1506852,820793,1068587,695670])⟩⟩]
private theorem nsJ7:ready 19 6 4 54528021520 2550000 ⟨6,34,3,1,2,88726⟩ 2508456 nCM7=true:=by
 rw [←BMSmall18.readyRush18_eq]
 decide+kernel
private theorem nnt4:Fund 19 6 4 54528021520 2508456 2550000 ⟨6,34,3,1,2,88726⟩:=
 ready_sound nsJ7
private def nCM8:List YClip18.Window:=[
 ⟨575842,286873,3145521,137405,⟨563654,9603,2550000,4470036205920199160840⟩,⟨3877438997593965868958326,315015844,(Aster71.Swell.mesh18 127499 4 1 66076121 22450873 [5963743,2524184,1210970,659325,944619,470347])⟩⟩]
private theorem nsJ8:ready 19 6 5 54528021520 2550000 ⟨6,34,3,1,2,88726⟩ 2508456 nCM8=true:=by
 rw [←BMSmall18.readyRush18_eq]
 decide+kernel
private theorem nnt5:Fund 19 6 5 54528021520 2508456 2550000 ⟨6,34,3,1,2,88726⟩:=
 ready_sound nsJ8
private def nCM9:List YClip18.Window:=[
 ⟨546241,266681,3008076,133330,⟨535318,9022,2550000,3500538757513187226306⟩,⟨3048686227404264191779280,292970134,(Aster71.Swell.mesh18 152389 4 1 67119486 30291756 [5879507,2167805,978312,1523316])⟩⟩]
private theorem nsJ9:ready 19 6 6 54528021520 2550000 ⟨6,34,3,1,2,88726⟩ 2508456 nCM9=true:=by
 rw [←BMSmall18.readyRush18_eq]
 decide+kernel
private theorem nnt6:Fund 19 6 6 54528021520 2508456 2550000 ⟨6,34,3,1,2,88726⟩:=
 ready_sound nsJ9
theorem nB1n(γ:ℕ)(hγ:γ≤6):ScreenedShort 19 6 γ 54600000000000000 2866333:=by
 refine⟨54588425082952047,54528021520,⟨6,34,3,1,2,88726⟩,by decide+kernel,?_,?_,?_,rfl,rfl,rfl,rfl⟩
 · refine⟨by decide,by decide,by decide,by decide,1076,18206095,49200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · interval_cases γ
   · exact Fund.join nnt0 (na2a _)
   · exact Fund.join nnt1 (na2a _)
   · exact Fund.join nnt2 (na2a _)
   · exact Fund.join nnt3 (na2a _)
   · exact Fund.join nnt4 (na2a _)
   · exact Fund.join nnt5 (na2a _)
   · exact Fund.join nnt6 (na2a _)
end Aster71.Swell.BMSmall18
namespace Aster71.Swell.Flux18
open Contact Reach18
theorem nc7E:Bound18 19 6 54600:=
 BMSmall18.screenShort high19_6 nh3H DirectDone18.npB6
  (by decide) (by decide) (by decide) (by decide) BMSmall18.nB1n
end Aster71.Swell.Flux18
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
namespace Aster71.Swell.DuoSettled18
open Contact
def prices:List (ℕ×ℕ×ℕ):=[(3,7,54950),(19,6,54600)]
theorem settled:Settled18 prices:=naa1 Flux18.nc7H (naa1 Flux18.nc7E nae2)
end Aster71.Swell.DuoSettled18
end
