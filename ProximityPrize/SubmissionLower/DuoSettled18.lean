import ProximityPrize.SubmissionLower.QuickTier18
import ProximityPrize.SubmissionLower.FieldPairs18
import ProximityPrize.SubmissionLower.MicroPairs18
import ProximityPrize.SubmissionLower.EightJoin18
import ProximityPrize.SubmissionLower.SmallRuns18
import ProximityPrize.SubmissionLower.DirectMore18
import ProximityPrize.SubmissionLower.DirectTiny18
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
 exact forbidSmall τ hh.toAtom h' g hR hφ hf hs he ((by decide:1<0x2386f26fc10000).trans ht)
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
theorem high19_6:High 19 6 0xc1fa6924bc8000 2866333:=by
 refine⟨by decide,by decide+kernel,[⟨4597,2721,4650,76,2877983,28599728814897⟩,⟨4757,2831,4833,79,2902613,33443484347357⟩,⟨5254,3169,5381,88,2963995,51968247468547⟩,⟨3877,2400,3978,63,3074885,0xf2e152ec2d8⟩,⟨1348,857,1412,22,3412223,269120560741⟩,⟨4741,3287,5034,71,3764274,55058112590536⟩,⟨5202,3758,5721,76,4457375,96823491390238⟩],?_⟩
 decide+kernel
private def nAQ0:List Window18:=[⟨713953,353678,2632158,⟨702717,11992,2597925,0x23be68f59fd0272afbd⟩,⟨0x5dc4dbfc903127d1332cd,212627341,(Aster71.Swell.pairs18 25 13099 98045069 590852 13098 0 3 1504656 0x3dc1ad14f5b7679ad4a9fdb7066c430673f27c95127afd67e5da03c57ef87d72f366d944559fabcded3851b019cce11f618ca63ff25ada9658e8526dafbac052)⟩⟩,⟨980665,497892,3205258,⟨977371,16726,2687394,0x88fab69dbeb24faac14⟩,⟨0x1664692364d458f283b560,295081686,(Aster71.Swell.mesh18 82982 3 2 130706384 9224247 [5336261,3997746,2850993,2000926,1412270,1015778])⟩⟩,⟨1215975,662803,3755494,⟨1230640,20613,2866333,0x188d53d23a115c57293a⟩,⟨0x40647827cd457299b31b9b,388233412,(Aster71.Swell.mesh18 294579 8 2 162936454 13119420 [7336714,5321448,3679320,2520257,1745378,1237793])⟩⟩]
private theorem nsN1:
  ready18 19 6 54533596437 6000000000000 2866333 ⟨6,36,7,2,2,88335⟩ (132024*19) nAQ0=true:=by rw[← Aster71.Swell.readyQ18_eq];decide +kernel
theorem nh3H:Strong 19 6 0xc1fa6924bc8000 2866333:=by
 refine⟨⟨6,36,7,2,2,88335⟩,6000000000000,⟨?_,54533596437,?_,naa2 nsN1⟩,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,488,8261589,114800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
end Aster71.Swell.Reach18
end
namespace Aster71.Swell.BMSmall18
private def nfL2:List YClip18.Window:=[
 ⟨275807,139079,1534830,0,⟨272867,4674,2628104,0xd52c8185d1651bc8a⟩,⟨0x2b3e04fbd5941e6dfbdc,152728313,(Aster71.Swell.mesh18 49671 5 1 29572175 5162337 [2168180,1226757,696844,413977,261934,174199,121098,88422,349916,11010,1915])⟩⟩,
 ⟨912383,479126,3983391,0,⟨907561,15149,2741129,0x6fa0f87beb4f5d3203d⟩,⟨0x17eb6d2b042d200574f11b,523788837,(Aster71.Swell.mesh18 136893 2 1 109880501 58055750 [8939017,3047005,1798936,1650766])⟩⟩,
 ⟨1128290,632697,3872511,0,⟨1130502,18429,2866333,0x13542dc5a61d6742926b⟩,⟨0x4ba24d457766d07f6bf42f,689165421,[(158174,193049953),(316348,351841887),(474522,519314400)]⟩⟩]
private theorem nsK0:ready 19 6 0 54528021520 2866333 ⟨6,34,3,1,2,88726⟩ 2550001 nfL2=true:=by
 decide+kernel
private theorem nm9V:nfL2.all (fun z=>decide (z.trim=0))=true:=by
 decide+kernel
private theorem na2a(γ:ℕ):Fund 19 6 γ 54528021520 2550001 2866333 ⟨6,34,3,1,2,88726⟩:=
 ready_sound (ready_zero nsK0 nm9V)
private def nCM3:List YClip18.Window:=[
 ⟨751179,374775,3859657,140421,⟨736701,12669,2550000,0x2bd3c4813458dd18f95⟩,⟨0xaacd274b3cfc1c83c0b59,410900915,[(93693,123120982),(187387,213286708),(281081,310311332)]⟩⟩]
private theorem nsJ3:ready 19 6 0 54528021520 2550000 ⟨6,34,3,1,2,88726⟩ 2508456 nCM3=true:=by
 decide+kernel
private theorem nnt0:Fund 19 6 0 54528021520 2508456 2550000 ⟨6,34,3,1,2,88726⟩:=
 ready_sound nsJ3
private def nCM4:List YClip18.Window:=[
 ⟨730802,363644,3863668,136364,⟨716290,12296,2550000,0x270f79384bba5f1c333⟩,⟨0x9827ea3fb1c5185d0bb73,398957773,[(90911,120102980),(181822,207316113),(272733,301358362)]⟩⟩]
private theorem nsJ4:ready 19 6 1 54528021520 2550000 ⟨6,34,3,1,2,88726⟩ 2508456 nCM4=true:=by
 decide+kernel
private theorem nnt1:Fund 19 6 1 54528021520 2508456 2550000 ⟨6,34,3,1,2,88726⟩:=
 ready_sound nsJ4
private def nCM5:List YClip18.Window:=[
 ⟨730949,362131,3966811,137186,⟨715888,12261,2550000,0x26bf675f7a8bba038ad⟩,⟨0x8f17a9dc47e0b843035bb,397552090,(Aster71.Swell.mesh18 72426 1 1 105246231 65551547 [7385987,3126655])⟩⟩]
private theorem nsJ5:ready 19 6 2 54528021520 2550000 ⟨6,34,3,1,2,88726⟩ 2508456 nCM5=true:=by
 decide+kernel
private theorem nnt2:Fund 19 6 2 54528021520 2508456 2550000 ⟨6,34,3,1,2,88726⟩:=
 ready_sound nsJ5
private def nCM6:List YClip18.Window:=[
 ⟨714465,356775,3924944,135777,⟨700057,12006,2550000,0x23fba2f2f09c3037022⟩,⟨0x7e78d3aa0c286f5480e76,391756847,(Aster71.Swell.mesh18 305807 6 1 89036429 40771224 [7762538,2839998,1279747,2026286])⟩⟩]
private theorem nsJ6:ready 19 6 3 54528021520 2550000 ⟨6,34,3,1,2,88726⟩ 2508456 nCM6=true:=by
 decide+kernel
private theorem nnt3:Fund 19 6 3 54528021520 2508456 2550000 ⟨6,34,3,1,2,88726⟩:=
 ready_sound nsJ6
private def nCM7:List YClip18.Window:=[
 ⟨717940,352969,3921729,139967,⟨702094,11969,2550000,0x2382c98e564d8287a2a⟩,⟨0x771ac9ff73b49a792787d,387607759,(Aster71.Swell.mesh18 156875 4 1 81731134 27509963 [7371819,3134005,1506852,820793,1068587,695670])⟩⟩]
private theorem nsJ7:ready 19 6 4 54528021520 2550000 ⟨6,34,3,1,2,88726⟩ 2508456 nCM7=true:=by
 decide+kernel
private theorem nnt4:Fund 19 6 4 54528021520 2508456 2550000 ⟨6,34,3,1,2,88726⟩:=
 ready_sound nsJ7
private def nCM8:List YClip18.Window:=[
 ⟨575842,286873,3145521,137405,⟨563654,9603,2550000,0xf25236c6048054b408⟩,⟨0x3351463a577721fe94276,315015844,(Aster71.Swell.mesh18 127499 4 1 66076121 22450873 [5963743,2524184,1210970,659325,944619,470347])⟩⟩]
private theorem nsJ8:ready 19 6 5 54528021520 2550000 ⟨6,34,3,1,2,88726⟩ 2508456 nCM8=true:=by
 decide+kernel
private theorem nnt5:Fund 19 6 5 54528021520 2508456 2550000 ⟨6,34,3,1,2,88726⟩:=
 ready_sound nsJ8
private def nCM9:List YClip18.Window:=[
 ⟨546241,266681,3008076,133330,⟨535318,9022,2550000,0xbdc3bbed4f1cc8f2c2⟩,⟨0x285959c8e7846628761d0,292970134,(Aster71.Swell.mesh18 152389 4 1 67119486 30291756 [5879507,2167805,978312,1523316])⟩⟩]
private theorem nsJ9:ready 19 6 6 54528021520 2550000 ⟨6,34,3,1,2,88726⟩ 2508456 nCM9=true:=by
 decide+kernel
private theorem nnt6:Fund 19 6 6 54528021520 2508456 2550000 ⟨6,34,3,1,2,88726⟩:=
 ready_sound nsJ9
theorem nB1n(γ:ℕ)(hγ:γ≤6):ScreenedShort 19 6 γ 0xc1fa6924bc8000 2866333:=by
 refine⟨0xc1efe225ead96f,54528021520,⟨6,34,3,1,2,88726⟩,by decide+kernel,?_,?_,?_,rfl,rfl,rfl,rfl⟩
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
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 60000
noncomputable section
namespace Aster71.Swell.Reach18
open Contact
theorem high3_7:High 3 7 0xc338bbde686000 1756818:=by
 refine⟨by decide,by decide+kernel,[⟨9108,3992,6752,0,1782950,0xadbc04aaf085⟩],?_⟩
 decide+kernel
private def nA0g:List Window18:=[⟨1026931,355553,3913702,⟨829548,17000,736258,0x330cca8e9c9bef0608c⟩,⟨0x6c992b827c274cd312288,237964781,(Aster71.Swell.mesh18 148147 5 2 90767103 15026054 [6462909,3727495,2145493,1288948])⟩⟩,⟨1031630,360515,3978761,⟨839157,16598,821305,0x3605d1638b3d35fdb0e⟩,⟨0x71675b068482c1f869864,241217441,(Aster71.Swell.mesh18 360515 6 1 91847338 15263798 [6552427,3774783,2169151,1303811])⟩⟩,⟨1136449,399557,3991939,⟨929364,18399,863829,0x515ab4ac0d2471ecf73⟩,⟨0xa5e8407c4874116dc2eaa,265697106,(Aster71.Swell.mesh18 166482 5 2 97239767 17627148 [7246317,4035969,2268240,1342747])⟩⟩,⟨1133459,399628,3980741,⟨928733,17871,906352,0x51d03c326b4e6e6058b⟩,⟨0xa547d34712412ac643b64,265667604,(Aster71.Swell.mesh18 99907 3 2 97038349 17665755 [7246173,4029146,2260926,1339988])⟩⟩,⟨935141,333102,3684021,⟨770612,14898,948876,0x270bb3bb8d378d25af0⟩,⟨0x508c3ecf035a6df73d5e3,222701403,(Aster71.Swell.mesh18 55517 2 2 84390191 14174830 [6053142,3474328,1989614,1195306])⟩⟩,⟨936261,333362,3793260,⟨775123,14921,991399,0x27a6d96d223b2c9fe70⟩,⟨0x5161c0986990805a8dfc6,223273439,(Aster71.Swell.mesh18 166681 6 2 85537408 14023037 [6059130,3508616,2023461,1219989])⟩⟩,⟨923033,331551,3950602,⟨768496,14845,1033922,0x267d7db03fd75094991⟩,⟨0x4a6970a0e4f3e6cc51f28,222618351,(Aster71.Swell.pairs18 47 7895 81978290 228093 7894 0 3 665427 0x1ebed5b1283acd8330e1376535854a40a06a6eb607de2f98f4079e4df0afec1e75bc27659a6aa68863dbff5c1116c44facbca3cce002788a00b6515161ccd2ce7e902f2369c053e59c9c6619b1e58542c0db8d7fd0b7fd2cfecc0684652771ff02895ea49367575f9ab4607cd6d2404869a)⟩⟩,⟨1114867,403244,3996640,⟨927723,17505,1055184,0x53678067218c7f67c62⟩,⟨0xa5493aada1f3e2ba5e791,267702511,(Aster71.Swell.mesh18 100811 3 2 96868220 17997100 [7303342,4028791,2249704,1327546])⟩⟩,⟨1260824,457041,3982924,⟨1051831,19843,1076445,0x89bcf4659e16ebe8c9b⟩,⟨0x108af77318da6765117968,301373995,(Aster71.Swell.mesh18 152347 4 2 103800319 21430267 [8202498,4336940,2353837,1368524])⟩⟩,⟨1127287,409620,3980698,⟨942851,17789,1097707,0x58e58494181ed839cfa⟩,⟨0xae247b387b9a4d25e5d99,271592718,(Aster71.Swell.mesh18 34135 1 2 97413615 18445660 [7409687,4057634,2253225,1326138])⟩⟩,⟨1201002,441496,3994798,⟨1008149,19164,1118969,0x75a1c059ec01b68fb2f⟩,⟨0xe3ded79e8f3ce37c5687d,291509540,(Aster71.Swell.mesh18 110374 3 2 101425780 20494809 [7942815,4235678,2313037,1348711])⟩⟩,⟨877645,321143,3403412,⟨738039,13952,1140231,0x2172f4ef4edae68e4bc⟩,⟨0x426a65a229824d465a75d,213897205,(Aster71.Swell.mesh18 321143 6 1 79125062 14012157 [5829697,3277766,1852407,1101979])⟩⟩,⟨865506,318838,3386049,⟨730095,13851,1161492,0x203536d927fa4878a11⟩,⟨0x3ff70d3ab2c0b6a1f4925,212323785,(Aster71.Swell.mesh18 318839 6 1 78451847 13928305 [5787388,3250773,1835929,1091730])⟩⟩,⟨717682,265374,2864653,⟨607084,11531,1182754,0xf6afcc813a60a19774⟩,⟨0x1ea6acc9e13ab9421ce83,176858794,(Aster71.Swell.mesh18 44229 2 2 65683057 11531872 [4818223,2719397,1539074,918415])⟩⟩,⟨698831,257844,2854289,⟨592364,11212,1204016,0xde1f8099ff810e8b73⟩,⟨0x1b8e423b6bad1ed5a3441,172113592,(Aster71.Swell.mesh18 21487 1 2 64575849 11086439 [4684793,2665850,1518990,908269])⟩⟩,⟨722014,267492,3002483,⟨611122,11265,1225278,0x10065aa6226b2e05cc3⟩,⟨0x1e8b38fb5f8791bcbf3fd,178669019,(Aster71.Swell.mesh18 22291 2 2 64271614 3038310 [1912727,1553417,1201285,908106,679153,512382,387873,300329,232933,186281,147847])⟩⟩,⟨1191712,444966,3947564,⟨1011907,18733,1246539,0x79514f57aa794a2fb4b⟩,⟨0xe5400a3e8ad07e616e4d4,293341808,(Aster71.Swell.mesh18 74161 2 2 100850623 20901215 [7981670,4214763,2284847,1327681])⟩⟩,⟨1027252,386990,3789923,⟨875199,16285,1267801,0x4477f25bdde72afb59d⟩,⟨0x84429f00244fde96a0d48,256315117,(Aster71.Swell.mesh18 193495 6 2 91243347 17558980 [6992342,3804456,2103748,1236043])⟩⟩,⟨739570,276150,2969257,⟨630867,11640,1289063,0x123135745fc590f89e7⟩,⟨0x236df4fe2bc4a343dad18,183918432,(Aster71.Swell.mesh18 46025 2 2 68009683 12053893 [5012317,2818534,1591249,948034])⟩⟩,⟨798541,302668,3214077,⟨684007,12744,1310325,0x1990b6e6005311faa25⟩,⟨0x31f16fde16a019b18aeed,201304459,(Aster71.Swell.mesh18 75667 3 2 73766590 13334600 [5490632,3061364,1721206,1021567])⟩⟩,⟨852356,324799,3448006,⟨732298,13677,1331586,0x21b3fee1794aace7e01⟩,⟨0x41bd6f149200c4929c4cd,215970477,(Aster71.Swell.mesh18 54133 2 2 79009063 14334444 [5889652,3281568,1841473,1092704])⟩⟩,⟨761262,290208,3121992,⟨655592,12228,1352848,0x15946567667b7f04798⟩,⟨0x29ff9b8cb52db78ae365f,193111680,(Aster71.Swell.mesh18 24184 1 2 70995630 12743131 [5265566,2945183,1658614,984590])⟩⟩,⟨834243,317614,3465212,⟨719990,13394,1374109,0x1f377d1bcc86b664cb2⟩,⟨0x3a0914d068e21547df85d,211530311,(Aster71.Swell.mesh18 158807 12 2 74514736 3698608 [2307038,1856393,1423492,1065492,792699,592882,448528,344166,268072,211899,168856])⟩⟩,⟨1010184,385766,3936902,⟨874215,16274,1395371,0x43de8592abe89e31039⟩,⟨0x793792ec903e4986cb1f9,255927298,(Aster71.Swell.pairs18 26 16073 86431568 1095397 16072 0 3 2515263 0x1513d15fae73cc7165f96a55be22b54bb63607adda87d22c8656c98e70631304a53c382c1f79d2519c2761a63c291248e3e49f6472d755b5468406ec13dadc84e3471b64ee)⟩⟩,⟨1070512,411521,3998465,⟨924673,16782,1416632,0x571e62ad4c8d757cb5b⟩,⟨0x9d0018639ab0ac3f2c3f2,272230178,(Aster71.Swell.mesh18 171467 10 2 90960441 5098593 [3102390,2438474,1826259,1337214,976324,721458,539193,410204,316380,250499,199161])⟩⟩,⟨1081042,414501,3914455,⟨935589,16923,1437894,0x5aa313ad9205cd67f48⟩,⟨0xa89e70044caac539dfa45,273830983,(Aster71.Swell.mesh18 138167 4 2 95659332 19164609 [7463365,3995144,2185193,1276388])⟩⟩,⟨1024089,398225,3950207,⟨889947,16237,1459156,0x4b5d85148ebb5b5f2cd⟩,⟨0x8e5c065586d3044a557de,263598813,(Aster71.Swell.mesh18 165927 5 2 93437277 18145608 [7191096,3897112,2151194,1259580])⟩⟩,⟨831674,319855,3322563,⟨723340,13073,1480418,0x2046083b7cdec1ceffd⟩,⟨0x3cc171e3090bd254167ac,212343140,(Aster71.Swell.mesh18 53309 2 2 76839480 14274187 [5792826,3197757,1783343,1054312])⟩⟩,⟨866114,335987,3446467,⟨755887,13726,1501679,0x26cb71ed65a8ace534c⟩,⟨0x48e58799dddbde678b928,222819966,(Aster71.Swell.mesh18 335987 6 1 80047646 15104499 [6079808,3334144,1853188,1091335])⟩⟩,⟨783024,309556,3136713,⟨686733,12623,1522941,0x1b034c6dff383815059⟩,⟨0x33096a54cc42368c37c2d,205000801,(Aster71.Swell.mesh18 77389 3 2 72909548 14057806 [5593618,3040009,1680636,987419])⟩⟩,⟨879066,343984,3569934,⟨771643,14058,1544202,0x2a4df76fd1560273734⟩,⟨0x4f5541f9417e33d07572e,228186511,(Aster71.Swell.mesh18 85996 3 2 82135147 15433406 [6226864,3419320,1902986,1122383])⟩⟩,⟨957226,378173,3925372,⟨843352,15449,1565464,0x3ce7bdc45f05691a806⟩,⟨0x725f5664bbc376a42ffe3,250769652,(Aster71.Swell.mesh18 157572 5 2 90022597 17013264 [6843016,3749124,2084274,1225557])⟩⟩,⟨967095,385769,3917469,⟨850178,15201,1586725,0x40f92b4a6afa5a6329b⟩,⟨0x79a1c215f2ae0b47dfd5f,255410008,(Aster71.Swell.mesh18 160737 5 2 90680787 17549251 [6968321,3781669,2089390,1224006])⟩⟩,⟨973584,390105,3833087,⟨858357,15373,1607987,0x43aa973e7d215b75aa9⟩,⟨0x7d88cbb325721583c377c,257797161,(Aster71.Swell.mesh18 130035 4 2 90277608 17992482 [7027975,3770126,2064845,1207134])⟩⟩,⟨828792,332767,3183429,⟨732586,13121,1629249,0x23dce81dcd70a9e5d62⟩,⟨0x41e9ed47d6efbfdf09488,219594311,(Aster71.Swell.mesh18 55461 2 2 76081793 15511567 [5980559,3179894,1730902,1008723])⟩⟩,⟨1018490,412442,3582832,⟨903420,16254,1650511,0x53960cb7039f0392db0⟩,⟨0x96ccd7e718b921c078e70,270851468,(Aster71.Swell.mesh18 206221 6 2 90275004 19965311 [7334304,3768283,2010185,1156576])⟩⟩,⟨850623,348451,3166827,⟨757517,13718,1671772,0x29cde2518ea8441321e⟩,⟨0x4c4a7d0ff589e86a07df4,229212357,(Aster71.Swell.mesh18 58075 2 2 77453676 16645081 [6222125,3236939,1738172,1004995])⟩⟩,⟨969870,399040,3599600,⟨866287,15714,1693034,0x47a1e66ef21e56e48fe⟩,⟨0x823aeefe1bf32817b8f35,262358970,(Aster71.Swell.mesh18 99760 3 2 88297395 19135929 [7118426,3687515,1977717,1141299])⟩⟩,⟨977568,404883,3601461,⟨876081,15943,1714295,0x4b4aae269b171b3c86d⟩,⟨0x886506755706e3284372b,265969115,(Aster71.Swell.mesh18 134961 4 2 88877189 19550296 [7206003,3711766,1981365,1140392])⟩⟩,⟨948063,394516,3529915,⟨852255,15539,1735557,0x43940937df2c27de1d3⟩,⟨0x7a4b8ac082061425c0f71,259187203,(Aster71.Swell.mesh18 98629 3 2 86687885 19033211 [7024371,3618928,1934483,1114243])⟩⟩,⟨1198715,500627,3659082,⟨946252,6430,1756818,0xae4506157220926565e⟩,⟨0x136c55deca1764c6f9ebcc,341036992,(Aster71.Swell.mesh18 500627 6 1 101064785 25949562 [10539016,7571114,306855,152213])⟩⟩]
private theorem nsX7:
  ready18 3 7 54922639896 6000000000000 1756818 ⟨7,10,9,2,2,88020⟩ (132024*3) nA0g=true:=by rw[← Aster71.Swell.readyQ18_eq];decide +kernel
theorem nh5p:Strong 3 7 0xc338bbde686000 1756818:=by
 refine⟨⟨7,10,9,2,2,88020⟩,6000000000000,⟨?_,54922639896,?_,naa2 nsX7⟩,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,17,281829,147600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
end Aster71.Swell.Reach18
end
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 64000
namespace Aster71.Swell.Angular18
private def nAw4:List Window18:=[
 ⟨510576,172324,3972557,⟨403641,8238,566165,0x2d85ea829e977a0a96⟩,⟨0xa5fb5ac9ca823e21b6e5,217838648,[(50261,60509935),(100522,111352473),(150783,164218923)]⟩⟩,
 ⟨447466,152346,3777311,⟨357151,7209,651212,0x1be889f57cc5574173⟩,⟨0x5f3f4ccb60ca043fbefd,192720478,(Aster71.Swell.mesh18 106642 3 1 45651568 34674343 [2214133,629891])⟩⟩,
 ⟨462528,158172,3950811,⟨371097,7487,693735,0x207cf85e00c681ec8c⟩,⟨0x6e1ffcf04e4bf69295f2,200097855,(Aster71.Swell.mesh18 147627 4 1 47427005 35987792 [2305551,657565])⟩⟩,
 ⟨471419,162596,3993106,⟨379389,7480,736258,0x23fd2d291e21aba36f⟩,⟨0x720fea4ec06c784b5934,205704736,(Aster71.Swell.mesh18 108397 4 1 39384242 24532954 [2757415,867930,369463,190896])⟩⟩,
 ⟨494063,171407,3999176,⟨399707,7888,778782,0x2c603a5c4809aa4022⟩,⟨0x8b63145e9c54511872a8,216737740,(Aster71.Swell.mesh18 85703 3 1 41001250 26066905 [2797762,869622,371937,190835])⟩⟩,
 ⟨465940,161772,3969215,⟨378774,7448,821305,0x238f4c3420ad962e85⟩,⟨0x68a72f05ee7cc005912c,204649833,(Aster71.Swell.mesh18 137261 8 1 32224250 13034432 [2883637,1124519,520326,276918,165810,105471,70515,159928])⟩⟩,
 ⟨454330,158400,3837935,⟨370359,7294,842567,0x20921fde7e61f54f45⟩,⟨0x61c5dfd976d5655de63d,200354071,(Aster71.Swell.mesh18 61600 3 1 33813659 17124539 [2816403,980453,434763,228613,132420,148690])⟩⟩,
 ⟨453144,158416,3954116,⟨370357,7294,863829,0x20935222b2946cd255⟩,⟨0x5f8b6036917e9bdea700,200426983,(Aster71.Swell.mesh18 134413 8 1 31686989 12724877 [2838380,1110796,514754,274148,164235,104491,69865,158621])⟩⟩,
 ⟨469247,164327,3976576,⟨383352,7349,885091,0x25c7842f43acbd4f8b⟩,⟨0x6e213e2f5b5a2f1b3dd7,207899133,(Aster71.Swell.mesh18 34857 2 1 32511788 13306581 [2904277,1126066,518726,278356,163247,106173,70267,216432])⟩⟩,
 ⟨227569,79982,2678559,⟨186409,3577,906352,0x21d7cefd01847fab0⟩,⟨0x6521464678e4630617d,101562479,(Aster71.Swell.mesh18 84829 10 1 17744262 5938248 [1596783,681544,329147,179625,107832,69620,47573,149659])⟩⟩,
 ⟨510526,180998,3968654,⟨419520,8094,927614,0x36b821da81bc8fedce⟩,⟨0x9e7ca8ce05bb2eff00d0,228765805,(Aster71.Swell.mesh18 134377 7 1 34555859 15041372 [3049614,1144877,523685,277238,163706,103485,71901,211371])⟩⟩,
 ⟨514629,181943,3977694,⟨423268,8139,938245,0x3860d63da6dddf8ed2⟩,⟨0xac2fc8545a680f6297f7,229957167,(Aster71.Swell.mesh18 90971 3 1 42784157 27964402 [2809493,861328,366806,240022])⟩⟩,
 ⟨507310,178867,3972271,⟨417619,8004,948876,0x35213efa1bcecf2fe3⟩,⟨0x9bd56d8bbd0c8f94f7a3,226104381,(Aster71.Swell.mesh18 162305 7 1 37162591 19695233 [3012689,1025338,451917,234041,138652,206360])⟩⟩,
 ⟨517751,182755,3998487,⟨426759,8179,959507,0x39eba6f784aba371ab⟩,⟨0xa96bf7a5bb37a8b7d0bb,230987100,(Aster71.Swell.mesh18 165833 7 1 37804946 20182409 [3049972,1034263,455236,235629,139535,207052])⟩⟩,
 ⟨471388,167171,3974423,⟨389185,7481,970138,0x283f454a9da9690f9e⟩,⟨0x769c51f419b25b7c391d,211441930,(Aster71.Swell.mesh18 108351 5 1 35366099 18184013 [2919898,1010179,447295,232218,136705,207602])⟩⟩,
 ⟨512848,182193,3993240,⟨423986,8154,980769,0x38b95a8f09d78afcc1⟩,⟨0xa60b303fe46853f26633,230270657,(Aster71.Swell.mesh18 47235 2 1 37658822 20131739 [3033647,1030662,450612,236370,136624,207863])⟩⟩,
 ⟨457679,163273,3852839,⟨378986,7307,991399,0x245a5e3218fa81ddbf⟩,⟨0x68b277da00d4430c8b28,206489570,(Aster71.Swell.mesh18 86584 5 1 31888379 13346572 [2838598,1087373,499995,265171,158579,100746,68338,203954])⟩⟩,
 ⟨443149,158315,3933104,⟨367441,7086,1002030,0x201ffcf8ed387e2ebb⟩,⟨0x5cbdbda21203d5786446,200314555,(Aster71.Swell.mesh18 167909 10 1 31448914 12781221 [2813397,1093327,505799,270086,160074,102457,69532,208599])⟩⟩,
 ⟨476851,170390,3989621,⟨395625,7627,1007346,0x2b25a5a981e93998fe⟩,⟨0x7eafbb2e8960c7115192,215471955,(Aster71.Swell.mesh18 44175 2 1 35834970 18609042 [2940616,1013632,445490,234253,135563,207489])⟩⟩,
 ⟨417092,149094,3955659,⟨346261,6674,1012661,0x194ef48778d23774b7⟩,⟨0x49448d58cca1017a0153,188772420,(Aster71.Swell.mesh18 15813 1 1 30288358 11839021 [2722260,1078200,502922,269618,160143,102632,69711,210707])⟩⟩,
 ⟨415539,148665,3977592,⟨345205,6655,1017977,0x1901dc272fbf83e8db⟩,⟨0x486661b0fcb7a0fd28cc,188244035,(Aster71.Swell.mesh18 141907 9 1 30282770 11780580 [2723928,1080055,505734,269689,161878,102039,71085,210761])⟩⟩,
 ⟨420029,150479,3974458,⟨349190,6736,1023292,0x1a35428a7166a6e510⟩,⟨0x4a33dfd640658d216cee,190513013,(Aster71.Swell.mesh18 87779 7 1 28650810 8184240 [2516528,1155745,578899,321680,194877,125304,87469,61717,45645,88881,117637])⟩⟩,
 ⟨434506,155555,3804013,⟨360148,6755,1028607,0x1e03e91713b12e203b⟩,⟨0x544905c0eda72ac50fc2,196847370,(Aster71.Swell.mesh18 90740 7 1 28746643 8666347 [2551393,1143139,565294,312032,188322,120783,84264,59375,43894,141951,56204])⟩⟩,
 ⟨403930,144931,3512611,⟨335067,6292,1033922,0x1689ec71215ccad115⟩,⟨0x3f4ac76cb152607018c1,183385271,(Aster71.Swell.mesh18 84543 7 1 26674584 8101159 [2369607,1059396,521604,289241,173919,111455,77903,53797,41622,130168,52732])⟩⟩,
 ⟨411764,147951,3907854,⟨341811,6423,1039238,0x186f4ba7730064d429⟩,⟨0x4517139d0cc690b89420,187369069,(Aster71.Swell.mesh18 61646 5 1 28147038 8051948 [2472862,1134969,569317,314765,191265,124011,84830,61635,43756,147572,55038])⟩⟩,
 ⟨414316,148516,3924000,⟨344044,6450,1044553,0x18f93a1a1977829f88⟩,⟨0x47de066560f22616cc83,188087692,(Aster71.Swell.mesh18 126013 8 1 30106341 11811906 [2704180,1070393,498475,266089,159670,101660,93223,218995])⟩⟩,
 ⟨427403,153142,3940881,⟨355099,6652,1049869,0x1c4c76ad804f4d83f3⟩,⟨0x511fe5564b763d314308,193892622,(Aster71.Swell.mesh18 64969 4 1 30766820 12260859 [2759460,1083711,501969,269096,159661,103318,92737,220075])⟩⟩,
 ⟨401528,144718,3917757,⟨333996,6283,1055184,0x164f55917e965aac8c⟩,⟨0x407a532de853d7aba8bc,183318753,(Aster71.Swell.mesh18 76744 5 1 29544844 11448972 [2657785,1057088,493987,264026,158559,100992,94901,215433])⟩⟩,
 ⟨447934,161669,3917417,⟨372867,7019,1060500,0x22b0520fb439f8d0b5⟩,⟨0x63655118517eb1539570,204554655,(Aster71.Swell.mesh18 137173 8 1 31767499 13157040 [2832313,1091860,502732,266900,159684,101486,91263,219697])⟩⟩,
 ⟨428421,155056,3986682,⟨356935,6731,1065815,0x1d36f9ae526e09642c⟩,⟨0x5430ffb047dbbf92ef4f,196300770,(Aster71.Swell.mesh18 65781 4 1 31065618 12439413 [2784621,1091027,504850,270502,160451,103804,94211,220033])⟩⟩,
 ⟨412854,149822,3905561,⟨344264,6503,1071130,0x195a34ddda2fa9f61a⟩,⟨0x49384a85ccdbcd5f097d,189698506,(Aster71.Swell.mesh18 95341 6 1 30139408 11983473 [2703986,1062121,493641,265235,155740,100424,93674,214565])⟩⟩,
 ⟨472623,169815,3934457,⟨393905,7378,1076445,0x2ad1dd80f2515ccf90⟩,⟨0x794512fa8fd699571536,214775093,(Aster71.Swell.mesh18 144085 8 1 32908882 13960403 [2920586,1112709,509809,270031,161331,102456,89653,223985])⟩⟩,
 ⟨478093,173384,3998189,⟨399095,7528,1081761,0x2da9d39a9d98a7ff06⟩,⟨0x823bac0cef629ec7ca10,219267355,(Aster71.Swell.mesh18 110335 6 1 33474918 14292298 [2967496,1125682,515486,274970,160876,103464,92700,223963])⟩⟩,
 ⟨493848,179098,3990968,⟨412485,7777,1087076,0x340f1e4cded67bf09f⟩,⟨0x93e7268b05c3617445d3,226422388,(Aster71.Swell.mesh18 113971 6 1 34192639 14883337 [3017415,1133800,517174,275359,160941,103445,91624,224736])⟩⟩,
 ⟨165945,60327,1645289,⟨138722,2619,1092392,0xaae6b84232a8a11a⟩,⟨0x1ed658d07b21a62fc92,76418906,(Aster71.Swell.mesh18 25593 4 1 12321437 4770733 [1109029,442665,205776,111238,66363,43830,39226,90488])⟩⟩,
 ⟨487302,176830,3962991,⟨407514,7680,1097707,0x318b4a9035c78ce0d4⟩,⟨0x8fbe10a56a904c614b8b,223565281,(Aster71.Swell.mesh18 68767 3 1 36622058 19512751 [2958552,1004204,441166,230991,133505,261671])⟩⟩,
 ⟨458539,166280,3916094,⟨383652,7223,1103023,0x26d916d5e1e3949103⟩,⟨0x70dde719ab86c4e1f761,210324007,(Aster71.Swell.mesh18 86219 4 1 34923512 18176370 [2863014,984506,432899,227650,132757,259202])⟩⟩,
 ⟨480529,175052,3928119,⟨402488,7602,1108338,0x2f4f9f2b9299b894e1⟩,⟨0x864cb92ba01a2378c170,221314910,(Aster71.Swell.mesh18 18566 1 1 33461361 14534350 [2954461,1111310,507139,269053,158903,101495,89805,220590])⟩⟩,
 ⟨479775,175002,3931614,⟨402147,7600,1113654,0x2f30c228f9d8ad53bf⟩,⟨0x85f187ef37f1bc0584aa,221252520,(Aster71.Swell.mesh18 92804 5 1 33454191 14529396 [2954151,1111251,507120,267995,159940,101495,89772,220615])⟩⟩,
 ⟨491282,179193,3890495,⟨412029,7783,1118969,0x33f3b9946429cad7d1⟩,⟨0x92e490adc97dfad34cab,226482102,(Aster71.Swell.mesh18 76021 4 1 33878784 14995763 [2976608,1110309,503307,267067,157584,101658,86902,219454])⟩⟩,
 ⟨164095,59760,1599105,⟨137680,2596,1124285,0xa54e188467a5ab9f⟩,⟨0x1d958d081faa400d69c,75684076,(Aster71.Swell.mesh18 38029 6 1 12120060 4750935 [1089692,431386,201438,109303,63518,41596,38439,88637])⟩⟩,
 ⟨483066,176080,3892116,⟨405576,7650,1129600,0x30a3a00447dff52158⟩,⟨0x893bf244c5d427214153,222582688,(Aster71.Swell.mesh18 18675 1 1 33488903 14672706 [2950428,1105080,503422,266866,157544,100605,87799,219757])⟩⟩,
 ⟨163776,59754,1594320,⟨137600,2596,1134916,0xa508ac7cb279dcee⟩,⟨0x1d7f5339fd0d75d9928,75672991,(Aster71.Swell.mesh18 12675 2 1 12100995 4756056 [1086950,431036,199721,108877,63258,42485,37100,89465])⟩⟩,
 ⟨163197,59543,1589671,⟨137192,2587,1140231,0xa2f09102c954e77b⟩,⟨0x1d158ef24bbfe330d0b,75405325,(Aster71.Swell.mesh18 6315 1 1 12061047 4738081 [1084158,428744,200117,107529,64112,41316,37993,88199])⟩⟩,
 ⟨163302,59905,1613672,⟨137447,2602,1145547,0xa53820c24278438b⟩,⟨0x1d9e1c2bc738ffa8450,75868812,(Aster71.Swell.mesh18 12707 2 1 12155423 4761080 [1092222,433837,201169,109689,63752,42804,37632,89938])⟩⟩,
 ⟨465092,170177,3796335,⟨391563,7395,1150862,0x2a52583dc4c9cf7ce8⟩,⟨0x773f30b023a330dc35c8,215132429,(Aster71.Swell.mesh18 18049 1 1 32434177 14159514 [2860198,1073202,489270,259466,153216,97862,85180,214004])⟩⟩,
 ⟨452689,164846,3861828,⟨381128,7167,1156177,0x25b4385b3c71471fa7⟩,⟨0x67b87f513d417573d460,208492216,(Aster71.Swell.mesh18 96160 7 1 29826282 9340115 [2662686,1172149,574490,315644,191048,121685,83737,59700,44107,138948,60022])⟩⟩,
 ⟨480374,174868,3916568,⟨404654,7604,1161492,0x2fd83ac69e38101f4c⟩,⟨0x82f237439e14419c46a7,221076603,(Aster71.Swell.mesh18 102006 7 1 31107479 10041420 [2787611,1210825,587835,322316,194668,123860,85148,60667,45862,138699,62240])⟩⟩,
 ⟨468437,171576,3960072,⟨395112,7458,1166808,0x2bd0ea3c2931f6b10b⟩,⟨0x78b4eb6e1abc711bab6c,216966602,(Aster71.Swell.mesh18 14298 1 1 30819941 9777533 [2756146,1205935,589251,323240,194397,125482,85587,60995,45052,141941,61283])⟩⟩,
 ⟨397411,146089,3477691,⟨335542,6349,1172123,0x16e1a1ea3aac65023f⟩,⟨0x3f4e2b4419daf724fb03,184785894,(Aster71.Swell.mesh18 12174 1 1 26526623 8254071 [2366120,1044754,512870,282054,169904,109805,74977,53492,39555,125247,52919])⟩⟩,
 ⟨394094,144961,3449299,⟨332957,6300,1177439,0x162efdd2930a7733ec⟩,⟨0x3cffd866d963d0432fcb,183357544,(Aster71.Swell.mesh18 124022 11 1 25908962 7324578 [2270489,1046777,527119,292839,177578,114179,79912,56361,41715,30736,137799,21320])⟩⟩,
 ⟨370748,135778,3296414,⟨313252,5904,1182754,0x1142a9b34145f15735⟩,⟨0x2eb565367006053592e2,171778890,(Aster71.Swell.mesh18 114405 13 1 23704886 5002518 [1891596,990279,535448,311323,191695,127891,86630,63024,47893,34752,29079,21339,64263,68834,95])⟩⟩,
 ⟨397013,146090,3515083,⟨335831,6351,1188070,0x16ed7a45b47f036723⟩,⟨0x3e2e63e04be2ffcab5c5,184803932,(Aster71.Swell.mesh18 85219 9 1 25371834 5407277 [2031924,1060650,570621,331696,205165,134980,93211,65934,50799,38007,29732,22683,69448,71830,1175])⟩⟩,
 ⟨413154,152054,3659575,⟨349694,6611,1193385,0x1aef6dfed77a0213f0⟩,⟨0x47db8488d45daa1c16b9,192348495,(Aster71.Swell.mesh18 14783 2 1 25510620 3359735 [1595878,1000503,610199,383492,248374,170340,118455,88111,64310,51282,38439,32657,24687,22317,16752,16147,11870,63152,41025,2210,54])⟩⟩,
 ⟨420810,155089,3737746,⟨356434,6742,1198701,0x1d1a7b76d3b060b9c6⟩,⟨0x4cefe7dec44de396539c,196188924,(Aster71.Swell.mesh18 78406 13 1 25597692 2246724 [1224728,867455,588281,395378,271823,191327,139357,101718,78040,60581,48961,37542,31510,26096,21881,19604,14845,13741,11987,11595,8276,8325,59675,24195,42,1111,1108])⟩⟩,
 ⟨395975,145785,3569912,⟨335559,6340,1204016,0x16ce4b19ef28f613fe⟩,⟨0x3b9360351f4afd4bb0dc,184447806,(Aster71.Swell.mesh18 150305 38 1 23894076 1026950 [659217,543024,428031,329358,249091,191122,145205,113438,90226,70240,58499,46060,38928,33583,26508,24502,19174,17520,16352,12440,12987,9601,9546,9658,6750,8158,5446,5973,6570,4050,5808,3374,13154,44373,24,2168,20,1092,2164,15])⟩⟩,
 ⟨397739,146712,3562141,⟨335911,6179,1209332,0x1753c31836eced5571⟩,⟨0x3ceac5cb01b6cbaac287,185661576,(Aster71.Swell.mesh18 35825 9 1 23930820 1039012 [664847,548331,430162,330833,249851,191482,146259,112570,90187,70177,58427,45988,39867,31500,28483,23432,19125,18513,14241,14485,10870,11665,8475,9634,7783,6033,7539,4902,6556,4036,5798,19329,40258,1099,25,2169,20,2167,17,2164])⟩⟩,
 ⟨441942,162680,3948623,⟨373364,6854,1214647,0x23782d5725fa756b46⟩,⟨0x5d5833452f51a52638db,205870095,(Aster71.Swell.mesh18 44285 7 1 26951455 2347842 [1283220,909699,618312,416203,287329,200792,145930,109338,81346,64943,49547,41721,32196,27513,24109,18499,17788,13412,13663,10021,9803,49859,45122,2201,47,2191,37])⟩⟩,
 ⟨452053,167075,3990574,⟨382301,7037,1219963,0x272c0844d81419d016⟩,⟨0x68209cbc2ebd62c079d4,211392601,(Aster71.Swell.mesh18 24365 3 1 27895599 3708203 [1755599,1095053,668908,417602,270832,185431,130023,93707,72049,54590,41819,35342,27905,21983,20329,16319,32651,93230,1155,72,2208])⟩⟩,
 ⟨386593,143457,3443067,⟨327279,6040,1225278,0x15232dc56db2467c05⟩,⟨0x385621a892254733e8e6,181514179,(Aster71.Swell.mesh18 83683 12 1 23973848 3181387 [1506652,942229,573471,360038,233892,157787,112971,80608,62269,47110,35978,30700,23102,21021,15674,15247,29863,77659,2220,61,2201])⟩⟩,
 ⟨382307,142081,3386150,⟨323893,5982,1230594,0x144cb0836ed5595267⟩,⟨0x36124df7264e005141e9,179759343,(Aster71.Swell.mesh18 117414 17 1 23656582 3161659 [1493822,929997,567551,353976,229331,157253,110180,80305,59204,47363,36414,28118,24807,19645,16462,12903,30266,77536,70,2207,1125])⟩⟩,
 ⟨405161,150538,3576798,⟨343439,6339,1235909,0x19a12246c820bf17ca⟩,⟨0x4531e7ae2b51bf7998bd,190452957,(Aster71.Swell.mesh18 9757 1 1 25930437 5611627 [2089169,1083579,581664,335803,208006,136729,94360,67780,50330,38433,30059,23999,126539,15152,1180])⟩⟩,
 ⟨373122,138589,3263647,⟨316450,5837,1241224,0x1272ccfa373af5e905⟩,⟨0x31b0c2c9283f95ad7614,175321187,(Aster71.Swell.mesh18 44913 5 1 23784616 5182736 [1920887,994683,532656,306226,191214,123994,87318,62000,45004,36238,26480,23063,115104,13357,2242])⟩⟩,
 ⟨418077,155279,3645354,⟨354777,6541,1246539,0x1d1da27b1393c8b760⟩,⟨0x4f43af260a4a258bb3c6,196428013,(Aster71.Swell.mesh18 60386 5 1 27531870 7896870 [2420037,1109401,556191,307387,186776,121095,82841,60217,42714,69543,128364,1239])⟩⟩,
 ⟨389768,144685,3420884,⟨330921,6096,1251855,0x1600a1197a0f157246⟩,⟨0x3c23670dbed64c66285d,183040041,(Aster71.Swell.mesh18 12057 1 1 26134221 8208811 [2334241,1026182,502659,276135,166241,107406,73327,52311,41773,169745,1261])⟩⟩,
 ⟨367930,137190,3207894,⟨312724,5778,1257170,0x11a3cde53f7386b9dd⟩,⟨0x304cf2887b7927f570f2,173535334,(Aster71.Swell.mesh18 22865 2 1 24646159 7817395 [2203529,965614,470529,259764,154672,101622,67622,50057,38431,159509,171])⟩⟩,
 ⟨382170,143511,3311551,⟨325288,6040,1262486,0x14d54703771247f2ac⟩,⟨0x3944efb92525f9845d06,181500445,(Aster71.Swell.mesh18 59796 5 1 25604263 8221744 [2293347,997876,487331,265476,160197,103424,70578,51404,40316,161964,1248])⟩⟩,
 ⟨428304,160312,3751097,⟨364623,6751,1267801,0x20b6133ef23f7d22d0⟩,⟨0x59a25cfd4a401ffc1293,202778600,(Aster71.Swell.mesh18 93515 7 1 28778065 9139796 [2574036,1126698,548986,301654,182475,116096,79910,56970,47124,183351,1274])⟩⟩,
 ⟨386745,144761,3360831,⟨329434,6097,1273117,0x15c6ff40f88f296515⟩,⟨0x3b8ee17c6ac015ae559f,183094112,(Aster71.Swell.mesh18 36190 3 1 25909231 8272474 [2319999,1010878,493693,271726,161774,105115,72794,50120,40971,166858,177])⟩⟩,
 ⟨458448,171503,3961711,⟨390707,7225,1278432,0x2b032f6b76b8361dfd⟩,⟨0x755f422291b348004c1f,216907755,(Aster71.Swell.mesh18 100043 7 1 30641524 9814573 [2743710,1195111,582660,319262,191887,122765,85478,60169,47557,195914,1282])⟩⟩,
 ⟨452790,169387,3900472,⟨386107,7137,1283748,0x28fbe7233e05a3bb36⟩,⟨0x6fa88e0ca73281b8ca69,214225612,(Aster71.Swell.mesh18 98809 7 1 30227419 9702998 [2706410,1178953,573088,315495,189007,120901,84208,58206,47515,192231,2352])⟩⟩,
 ⟨446683,167083,3858579,⟨381111,7041,1289063,0x26dc860300b4559672⟩,⟨0x69beb0ae2d6c74807b2f,211317283,(Aster71.Swell.mesh18 97465 7 1 29849872 9562525 [2671977,1165074,566594,312019,186946,119587,83318,57578,46793,190402,2352])⟩⟩,
 ⟨386372,144676,3359732,⟨329886,6097,1294379,0x15d39fddf0e1348b06⟩,⟨0x3b6442a6279f20ca74d1,182985761,(Aster71.Swell.mesh18 84394 7 1 25893995 8267722 [2317712,1012140,492468,270532,163743,104020,71697,51141,41010,165626,1252])⟩⟩,
 ⟨408329,153366,3530010,⟨348965,6462,1299694,0x1b6b97b2b1dcb2abf8⟩,⟨0x4aa9891e6981db7bdd98,193957932,(Aster71.Swell.mesh18 25561 2 1 27334724 8793900 [2448085,1065498,517585,285065,169691,111226,74116,54650,40896,175709,184])⟩⟩,
 ⟨451815,169851,3900068,⟨386393,7157,1305010,0x293a3fa0ddec35cbe2⟩,⟨0x702c8a507db0609b75ca,214799384,(Aster71.Swell.mesh18 70771 5 1 30238384 9747356 [2709429,1176680,573863,312660,188441,121571,82894,60129,44972,192915,1276])⟩⟩,
 ⟨468356,175446,3867117,⟨400592,7397,1310325,0x2f5ac581e2baf8858e⟩,⟨0x7fe12ff313e775a4c695,221797153,(Aster71.Swell.mesh18 29241 2 1 30787210 10183529 [2765050,1187628,573339,314539,187019,122238,81534,59879,42762,195005,194])⟩⟩,
 ⟨405802,153912,3510902,⟨347830,6481,1315641,0x1b59ea544ffa125083⟩,⟨0x4ac2881da4e36894e68c,194621074,(Aster71.Swell.mesh18 12826 1 1 27268682 8866526 [2445774,1057926,514064,281235,168917,108975,74324,52988,42257,171794,1254])⟩⟩,
 ⟨340546,127835,2989356,⟨291686,5390,1320956,0xd52fa22ff7cd3ebd1⟩,⟨0x241bc4960356df81cb81,161692172,(Aster71.Swell.mesh18 74570 7 1 22924537 7294100 [2051384,896480,437875,240236,144560,92347,64831,45536,34915,148842,1233])⟩⟩,
 ⟨348861,132064,3047679,⟨299298,5564,1326271,0xeed532f2d1e47edfd⟩,⟨0x28a8088d85e8dfe652a5,167012714,(Aster71.Swell.mesh18 77037 7 1 23512080 7578433 [2106970,916198,444727,244130,147816,93736,64697,46170,37308,148973,1232])⟩⟩,
 ⟨338434,127326,2952929,⟨290292,5369,1331586,0xd1620a236b178bcec⟩,⟨0x236a5b0ce410f9b44a16,161034245,(Aster71.Swell.mesh18 21221 2 1 22748453 7286927 [2036379,888413,431849,238301,141699,93237,61908,45999,33103,148206,154])⟩⟩,
 ⟨397623,149067,3486621,⟨341101,6289,1336902,0x18cde556f1a9b78e70⟩,⟨0x42df6abfed13e8488cca,188548944,(Aster71.Swell.mesh18 62111 5 1 26744017 8502631 [2392495,1045852,511861,279220,168552,108838,74278,54032,38479,174613,1258])⟩⟩,
 ⟨371792,141642,3281518,⟨319784,5966,1342217,0x1391099a8d919ff19b⟩,⟨0x351a3828ad5af5d4e4c1,179125622,(Aster71.Swell.mesh18 55083 5 1 24809130 7275100 [2189982,995141,495028,273214,166906,106447,74567,52523,37815,62274,113079,2290])⟩⟩,
 ⟨351524,133334,3099041,⟨302357,5620,1347533,0xf8785fea5a10bf07f⟩,⟨0x29f03ae72a20c085a30a,168627472,(Aster71.Swell.mesh18 51852 5 1 23411740 6834181 [2066416,938531,469187,258561,157073,102867,68631,50846,35816,57040,110241,136])⟩⟩,
 ⟨328564,124291,2899836,⟨282672,5241,1352848,0xbcf285331319bef46⟩,⟨0x1f648d6922ef5556a7ca,157198687,(Aster71.Swell.mesh18 72503 9 1 21132040 4685274 [1719056,882666,470974,271018,167598,110093,75975,53549,41626,31029,24307,19448,99004,14927,1156])⟩⟩,
 ⟨325197,123517,2875545,⟨280085,5207,1358164,0xb6f4488d16be7e0cb⟩,⟨0x1e750938f5f7240488bb,156212811,(Aster71.Swell.mesh18 56040 7 1 20956284 4664686 [1707334,874250,467416,268323,165876,107906,76201,54022,39098,31752,24053,19245,97145,15547,1155])⟩⟩,
 ⟨302112,114504,2714064,⟨260281,4829,1363479,0x87eb4804cfdf2f675⟩,⟨0x163e1e05444a9e77743e,144840139,(Aster71.Swell.mesh18 33397 6 1 18898526 2568830 [1205552,746980,452896,283051,182329,124260,87586,63859,47937,37950,28010,23307,19023,15765,13247,12328,19641,64160,1128,1121,1113])⟩⟩,
 ⟨321128,121687,2851488,⟨276817,5133,1368794,0xadadf9a14043c610a⟩,⟨0x1c5a213d7ce67738e999,153909269,(Aster71.Swell.mesh18 17746 3 1 19981328 2742923 [1282775,790985,478674,298573,192174,130820,93167,66132,50374,39806,29453,24451,21000,15468,13870,12850,20143,67879,2204,48,1115])⟩⟩,
 ⟨307559,116741,2732069,⟨265330,4924,1374109,0x92cba7c058c9a03d9⟩,⟨0x17be649efe5eaa046af6,147649546,(Aster71.Swell.mesh18 45399 10 1 18818167 1730888 [931100,651181,436055,291613,198916,139462,100612,74570,55622,44986,34820,28055,22960,19058,16021,13626,11711,10166,7845,8919,6999,30893,34196,1110,1104,1101,1098])⟩⟩,
 ⟨284167,107928,2540841,⟨245314,4553,1379425,0x6b3f56515c0f58a56⟩,⟨0x1157420970845f36e376,136510866,(Aster71.Swell.mesh18 20986 5 1 17442716 1596189 [859887,602262,404701,269551,184556,129486,93469,70324,51680,40922,32420,26138,22451,16743,14961,12738,10958,10579,7295,7383,6579,28674,33048,32,1102,1101,1096])⟩⟩,
 ⟨299667,113950,2680508,⟨258305,4735,1384740,0x851b5be5d32660562⟩,⟨0x154703dfedfcad8336b7,144145358,(Aster71.Swell.mesh18 61833 20 1 18112636 829235 [525606,429888,334556,253333,192265,144829,109667,86451,67132,52446,44085,35253,28159,25427,20657,16615,16237,13223,10545,11266,8042,9176,7318,5572,7080,5515,4012,5736,4341,2982,4837,32855,10568,2166,1092,16,2162,1088,12,2160])⟩⟩,
 ⟨467536,177985,3957781,⟨402210,7262,1390056,0x317649b91ed922e58d⟩,⟨0x7f49bf93817f6a479f5f,225068090,(Aster71.Swell.mesh18 131511 19 1 27984148 2704446 [1431757,988370,653336,431821,293969,204388,145823,109409,81069,64552,50151,39240,33890,27174,21705,20323,16494,13192,13473,9847,29194,73602,57,2198,1117,40,2183])⟩⟩,
 ⟨351429,134259,3116255,⟨302631,5476,1395371,0xfea8588be96d44985⟩,⟨0x298dbbeeff62f53032e5,169839416,(Aster71.Swell.mesh18 71791 11 1 21893857 3045737 [1416420,869446,525177,324266,211604,141537,101298,71994,55768,41048,33074,27552,20548,18926,13931,13785,75370,21249,64,2202,48])⟩⟩,
 ⟨389733,148836,3440892,⟨335790,6072,1400687,0x1816c5b493cd528e98⟩,⟨0x3ec484c79ccc426cb641,188273026,(Aster71.Swell.mesh18 86821 12 1 24230430 3382082 [1569694,963613,580082,359523,232762,157418,110719,80566,60365,47429,35392,29164,23748,19628,16443,13945,83806,22682,1143,1134,1126])⟩⟩,
 ⟨331510,126350,2804310,⟨285716,5157,1406002,0xc9481dcb07cb125d8⟩,⟨0x2115922862c220cc2871,159769176,(Aster71.Swell.mesh18 24568 3 1 20992183 4857621 [1735512,873838,461626,265037,161697,106632,74535,51728,39199,31021,22417,51566,76882,98,1152])⟩⟩,
 ⟨353297,135163,2995178,⟨304813,5515,1411317,0x105d8808cbf1cc921a⟩,⟨0x2b1da91ad597b1b51223,170907260,(Aster71.Swell.mesh18 78845 9 1 22416816 5204755 [1853846,934574,491462,282443,172348,114610,78255,55115,42747,30802,25996,54212,81356,102,2233])⟩⟩,
 ⟨324659,124617,2746358,⟨280380,5083,1416632,0xbc234239d77c25386⟩,⟨0x1f92479e2932d9a192bb,157561273,(Aster71.Swell.mesh18 72693 7 1 21726781 7269509 [1954274,833137,403751,219744,131832,83986,59079,41422,76034,90611,1215])⟩⟩,
 ⟨369801,142277,2884907,⟨319638,5802,1421948,0x13e84be8e308f42825⟩,⟨0x352b617a0ac8bbeadd22,179757620,(Aster71.Swell.mesh18 35569 3 1 24042909 8502223 [2169186,900501,429834,234043,138255,89632,62127,42475,79879,96183,136])⟩⟩,
 ⟨560711,217622,3975093,⟨485470,8865,1427263,0x6b1d7868207282d7a6⟩,⟨0x11dcf3be3a92c2554f4aa,274715407,(Aster71.Swell.mesh18 126946 7 1 35349549 13401792 [3183552,1279685,600788,323044,193189,122152,83666,59459,109172,130221,1241])⟩⟩,
 ⟨479971,186175,3860437,⟨415771,7586,1432579,0x398629f6b3c954e5a3⟩,⟨0x9a8b07416d1085bb64c6,235255249,(Aster71.Swell.mesh18 108602 7 1 31652648 11074461 [2852637,1193048,568674,310029,184702,117732,81886,56468,108936,123088,2332])⟩⟩,
 ⟨202019,77605,1968718,⟨174880,3167,1437894,0x1c662aa489344557f⟩,⟨0x4e60577634403455e85,98254178,(Aster71.Swell.mesh18 41154 5 1 15257511 6312844 [1361797,524925,242232,128328,77870,49351,106383,44152])⟩⟩,
 ⟨212278,82392,2073249,⟨184112,3358,1443210,0x235a41da0be689112⟩,⟨0x623bbebb0388527719d,104299937,(Aster71.Swell.mesh18 17477 2 1 16115772 6727810 [1435065,552028,252795,136448,79314,52636,111325,46026])⟩⟩,
 ⟨508812,195817,3792392,⟨441064,7993,1448525,0x47dc4c2695049717c7⟩,⟨0xc26da1923f9d4200be08,247308513,(Aster71.Swell.mesh18 186916 9 1 35300297 16947093 [3016100,1078409,484007,252879,150302,94016,199345,90090])⟩⟩,
 ⟨212206,82330,2039787,⟨184251,3357,1453841,0x235f0ff9bf844289f⟩,⟨0x61e0a7d369a0cf5d914,104204112,(Aster71.Swell.mesh18 87319 10 1 16021886 6747176 [1425292,544647,250398,133489,79187,50821,109976,44970])⟩⟩,
 ⟨214605,83214,2071622,⟨186427,3394,1459156,0x25020f6c3f938349c⟩,⟨0x6641fdae9dfe5e0eb36,105328946,(Aster71.Swell.mesh18 61780 7 1 16222102 6811318 [1443925,551542,255175,135547,80411,50548,112531,45899])⟩⟩,
 ⟨216566,84412,2071261,⟨188368,3441,1464472,0x26cfc39ae88d06360⟩,⟨0x6b746de59c31f17748d,106825740,(Aster71.Swell.mesh18 62669 7 1 16357053 6939563 [1452889,552150,254918,135273,80205,50401,112485,45426])⟩⟩,
 ⟨209437,81571,2010355,⟨182252,3326,1469787,0x21f1bb29e1bcaa0fd⟩,⟨0x5dd285d50d7d5fec209,103235714,(Aster71.Swell.mesh18 77863 9 1 15832499 6697547 [1407936,535537,247443,130292,78937,48936,109109,43245])⟩⟩,
 ⟨204531,78492,1974502,⟨177738,3208,1475103,0x1e0f35a19320da38e⟩,⟨0x521295f98a96c11f09e,99367882,(Aster71.Swell.mesh18 83249 10 1 15391887 6397043 [1372692,527966,243404,129943,77147,49544,105148,45957])⟩⟩,
 ⟨196402,75372,1869334,⟨170770,3081,1480418,0x19977105d995fead4⟩,⟨0x45b53ff14463b86ee12,95404092,(Aster71.Swell.mesh18 7994 1 1 14710806 6164189 [1309800,501804,230990,123244,73161,46994,99301,43921])⟩⟩,
 ⟨200677,77647,1909478,⟨174778,3171,1485734,0x1c5ea46d382837809⟩,⟨0x4f6ea1af714609fdef5,98270358,(Aster71.Swell.mesh18 30196 3 1 16295924 8491504 [1336532,458362,202723,107183,83959,135000])⟩⟩,
 ⟨182515,70864,1749199,⟨159124,2893,1491049,0x1390cb202571bddf1⟩,⟨0x36e1bd39d61e5868f2b,89686703,(Aster71.Swell.mesh18 9186 1 1 14878095 7748037 [1219871,419749,185334,97072,78099,123139])⟩⟩,
 ⟨180017,70010,1719330,⟨157071,2858,1496364,0x1299797c422e2ea5e⟩,⟨0x342817922c621679f32,88600708,(Aster71.Swell.mesh18 27226 3 1 14672597 7663479 [1201892,411644,182089,96414,75631,120960])⟩⟩,
 ⟨178273,69074,1704735,⟨155562,2822,1501679,0x11c956b842e62d11a⟩,⟨0x31abebf6006b8562afd,87422072,(Aster71.Swell.mesh18 8954 1 1 14507578 7550510 [1189955,409593,180887,94758,75617,120835])⟩⟩,
 ⟨187434,73177,1767911,⟨163818,2987,1506995,0x161481bbe7b28e667⟩,⟨0x3de1d1697de5de24415,92591504,(Aster71.Swell.mesh18 75887 8 1 15253891 8039522 [1241605,424663,187090,97890,78536,124211])⟩⟩,
 ⟨189215,73847,1806738,⟨165461,3015,1512310,0x16f26d602b7dd9836⟩,⟨0x404338703fec572fbae,93450173,(Aster71.Swell.mesh18 28718 3 1 15449309 8093590 [1262275,431982,191987,99961,79099,128030])⟩⟩,
 ⟨187286,73554,1798730,⟨164010,3001,1517626,0x165207768e1542b2a⟩,⟨0x3ebfdf385f4111e8010,93076442,(Aster71.Swell.mesh18 38139 4 1 15367037 8068863 [1253781,429619,188345,100159,80058,125298])⟩⟩,
 ⟨182875,71823,1759524,⟨160241,2931,1522941,0x1451a17499d4f0203⟩,⟨0x37c6e2152531c0c7054,90886862,(Aster71.Swell.mesh18 15235 2 1 13885928 5914612 [1231584,469403,213938,115574,66920,44716,92220,40685])⟩⟩,
 ⟨237206,93766,2299741,⟨208155,3824,1528257,0x3a4ee1c772a3c7248⟩,⟨0xa0b7d1b6c3ab21eb0a0,118650956,(Aster71.Swell.mesh18 49724 5 1 18108185 7727400 [1606311,609761,279507,147712,89173,56497,121770,50515])⟩⟩,
 ⟨187842,74116,1808584,⟨164891,3024,1533572,0x16e14cbb886364200⟩,⟨0x3edca750dbc2656aa66,93781890,(Aster71.Swell.mesh18 55025 7 1 14295403 6113636 [1267756,479854,221449,117418,69648,43666,96714,40480])⟩⟩,
 ⟨194853,76840,1902445,⟨171131,3136,1538887,0x1a7fef3f000ed3b31⟩,⟨0x48c08ab335aa08b766f,97242749,(Aster71.Swell.mesh18 65197 8 1 14893866 6315889 [1322208,504890,231422,122279,74204,46977,99420,43672])⟩⟩,
 ⟨238609,93493,2333853,⟨209493,3820,1544202,0x3af084b9a1409277f⟩,⟨0xa0d6ae861a09651b4a7,118331896,(Aster71.Swell.mesh18 99159 10 1 18198114 7660930 [1618843,618621,284351,151525,89828,57598,122376,53392])⟩⟩,
 ⟨231345,91461,2252965,⟨203488,3733,1549518,0x350dbcfc554be2b9c⟩,⟨0x91826aaa5cf704cd84b,115738322,(Aster71.Swell.mesh18 29101 3 1 17688101 7529432 [1570672,595676,273617,146719,85284,55348,119491,49294])⟩⟩,
 ⟨133166,52484,1292156,⟨117146,2143,1554833,0x5cc4919ad38b8b7c⟩,⟨0xf7fdb6e24171ea5453,66416061,(Aster71.Swell.mesh18 48110 11 1 9473870 2979221 [846343,373515,182848,99703,61932,39595,26193,20685,36163,40718,2220])⟩⟩,
 ⟨513461,202546,3999811,⟨452018,8274,1560149,0x5055a6c32ca28e7376⟩,⟨0xd33f61170908199c44c3,255809258,(Aster71.Swell.mesh18 151909 9 1 33688924 12251849 [3038518,1246103,589320,319857,190116,122080,82993,57958,105171,133751,1250])⟩⟩,
 ⟨218796,86618,1928979,⟨191722,3415,1565464,0x2ab9f9f7fa8d56d96⟩,⟨0x717fc95f816dd62dc05,109539516,(Aster71.Swell.mesh18 50527 7 1 15039523 5068913 [1353729,576005,277857,151605,92091,57793,40245,28818,87129,28074,1176])⟩⟩,
 ⟨236824,93963,2051402,⟨207698,3704,1570780,0x3af909d8e5a9ff486⟩,⟨0xa0045c2544ea314f0cc,118804958,(Aster71.Swell.mesh18 69760 7 1 17463086 7959824 [1521684,558212,254050,133900,79111,49591,144330,10639])⟩⟩,
 ⟨222078,88070,1959648,⟨194857,3472,1576095,0x2d9e3722240018e37⟩,⟨0x7bbb3bc196d50f2a538,111373715,(Aster71.Swell.mesh18 65385 7 1 16468439 7428227 [1439869,530923,242225,127792,75559,47351,138107,10058])⟩⟩,
 ⟨228455,90482,2035964,⟨200534,3569,1581410,0x33070ac58bf8d6355⟩,⟨0x8d65d562ad5d2edf210,114436220,(Aster71.Swell.mesh18 11729 1 1 18446050 10089970 [1463098,491134,214855,112008,124675,106652])⟩⟩,
 ⟨208112,82773,1908042,⟨182883,3263,1586725,0x2378908f32eaff70b⟩,⟨0x62a85b27d53ecbba34f,104707682,(Aster71.Swell.mesh18 42919 4 1 16971312 9195176 [1355797,457323,199388,105649,117355,98822])⟩⟩,
 ⟨224621,89062,2049550,⟨197423,3514,1592041,0x2fe9cec2e4d3431ee⟩,⟨0x84bd411ec445752f62d,112662687,(Aster71.Swell.mesh18 11545 1 1 18263715 9892917 [1458970,492141,215667,112516,125310,107227])⟩⟩,
 ⟨210884,84281,1870524,⟨185650,3321,1597356,0x25d8856f94ce93d64⟩,⟨0x69249d6093e09bd3ab7,106574253,(Aster71.Swell.mesh18 54626 5 1 17089616 9431814 [1346527,450055,197676,101433,114746,96748])⟩⟩,
 ⟨207098,82113,1815584,⟨182226,3241,1602672,0x22b639c482f71b735⟩,⟨0x63348728d9d78ec5565,103833227,(Aster71.Swell.mesh18 68427 5 1 19030391 12733076 [1207362,365400,156250,212193])⟩⟩,
 ⟨221233,87959,1965654,⟨194848,3471,1607987,0x2d80ac9475c5b6538⟩,⟨0x824067e33b39a159d32,111234421,(Aster71.Swell.mesh18 43979 3 1 20421388 13625376 [1300475,394449,168582,230632])⟩⟩,
 ⟨210279,84921,1870713,⟨185807,3343,1618618,0x265f9e4052dfd3ffe⟩,⟨0x6875e68699d6d6061bd,107370475,(Aster71.Swell.mesh18 63047 7 1 15766158 7199135 [1373167,503251,229156,120759,71382,44679,131515,8406])⟩⟩,
 ⟨263901,105960,2257385,⟨233273,4178,1629249,0x5e62175051e1ef77a⟩,⟨0xfe7d106bd2bb5fe086b,133934952,(Aster71.Swell.mesh18 67429 6 1 19492037 9041270 [1687987,614956,277253,147475,85349,55250,155618,12270])⟩⟩,
 ⟨218767,88028,1934886,⟨193656,3471,1639880,0x2ce0162f55ddcd073⟩,⟨0x7bfa99f432b189f6af7,111297704,(Aster71.Swell.mesh18 11411 1 1 17781403 9876425 [1394090,464446,202668,105557,117309,100455])⟩⟩,
 ⟨200510,80472,1766382,⟨177635,3176,1650511,0x1f97b7278ec6e4e74⟩,⟨0x56dcc3447b28c706ab0,101744198,(Aster71.Swell.mesh18 20863 2 1 16256601 9028328 [1273980,425839,184403,97680,105466,93888])⟩⟩,
 ⟨188523,76353,1695720,⟨167422,3010,1661142,0x193163979cd291152⟩,⟨0x45a5378fefd892d4950,96541549,(Aster71.Swell.mesh18 19795 2 1 15446650 8558007 [1212799,405963,175831,93253,101648,88599])⟩⟩,
 ⟨222410,89865,2035746,⟨197678,3546,1671772,0x30b4ffe1592315e57⟩,⟨0x8636f67d92a6ce913ec,113647739,(Aster71.Swell.mesh18 11649 1 1 18285164 10033865 [1446944,484943,212034,110517,122492,105698])⟩⟩,
 ⟨205668,84766,1856614,⟨183536,3335,1682403,0x251c0c478b50c3f22⟩,⟨0x6763acec1c12e6427aa,107155882,(Aster71.Swell.mesh18 10988 1 1 17031850 9543509 [1326076,439889,191690,99798,112703,93048])⟩⟩,
 ⟨489942,201093,3410107,⟨437462,7922,1693034,0x4a49d90b40f9416585⟩,⟨0xd26e01d07c384357e7b4,253705033,(Aster71.Swell.mesh18 167577 5 1 44161128 32207651 [2372114,688548,288868,389621])⟩⟩,
 ⟨216576,89801,1935710,⟨193896,3533,1703665,0x2e69ff9d211df8496⟩,⟨0x85ece0428ee49831e38,113500660,(Aster71.Swell.mesh18 44900 3 1 20578362 14021856 [1265793,379935,161940,223238])⟩⟩,
 ⟨210350,86084,1847849,⟨188177,3396,1714295,0x285f314c2e4e7d055⟩,⟨0x72f3cd1769ac8a14921,108805206,(Aster71.Swell.mesh18 57389 4 1 19745778 13433307 [1217679,367884,153932,212511])⟩⟩,
 ⟨189610,77910,1657697,⟨169924,3073,1724926,0x1aef4b3859cb46c00⟩,⟨0x49ef16651b2a9383bf9,98464323,(Aster71.Swell.mesh18 70696 7 1 15544611 8811798 [1199787,394447,173077,88490,99689,84752])⟩⟩,
 ⟨192461,79088,1674207,⟨172683,3121,1735557,0x1cac13ad520e04d87⟩,⟨0x4e798e426cda2575af5,99947905,(Aster71.Swell.mesh18 10252 1 1 15758829 8953202 [1212967,399667,173804,90441,99126,87153])⟩⟩,
 ⟨208067,86260,1500803,⟨162087,902,1756818,0x27e8e46ccc3a43b2e⟩,⟨0x6cc12173aae6df3c794,110970172,(Aster71.Swell.mesh18 64041 7 1 14841024 7890476 [1855566,41598,18332,9016,5551,2770,3979,2349])⟩⟩]
private theorem nw7K:
  ready 6 4 3 7 54924838099 1756818 ⟨7,5,4,1,2,88021⟩ (132024*3) nAw4=true:=by
 decide+kernel
theorem nBV8:Screened 3 7 0xc338bbde686000 1756818 7 4 6 5 4:=by
 refine⟨0xc33546b19e816e,by decide+kernel,⟨7,5,4,1,2,88021⟩,⟨?_,54924838099,?_,ready_sound nw7K⟩,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,19,317057,65600,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
end Aster71.Swell.Angular18
namespace Aster71.Swell.Flux18
open Contact
theorem nc7H:Bound18 3 7 54950:=
 ShortRows18.plain (β:=3) (v:=2) Reach18.high3_7 Reach18.nh5p
  DirectDone18.npD4 Dp Dp Dp Dp
  Dp Dp Dp Angular18.nBV8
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
