import ProximityPrize.SubmissionLower.FieldPairs18
import ProximityPrize.SubmissionLower.MicroPairs18
import ProximityPrize.SubmissionLower.BrStation18
import ProximityPrize.SubmissionLower.BMCert19_8
import ProximityPrize.SubmissionLower.YJoint18
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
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
theorem cut_bound[Infinite E][CharP Φ 2130706433]
  (hp:principal φ H)(hf:Fractions φ.toRingHom)
  (hn:φ (MvPolynomial.pderiv 3 H)≠0)(hd:Deck.Follows φ H d₀ δ)
  (hg:H.degreeOf 3=2)(hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0)
  (hb:19≤H.totalDegree)(hb':H.totalDegree≤20)(hu:0< idx H)
  (ha:w≤a)(hba:H.totalDegree≤a)(huw:idx H≤w)
  (hk:0<k)(hl:l<4000000)(ht:12*H.totalDegree*a<2130706433)
  (hv:V≤roof φ l a w (w+1))
  (hbad:∀P∈V,P≠0→ ¬Gauge.Guarded E δ P k):
  finrank E V≤(l-k)*cut H.totalDegree (idx H) a w (k+1):=by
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
   exact stationary hp hf hn hd hg hx hs (by omega) hu hm' he ht'
 push Not at hv'
 have hz:V=⊥ := eq_bot_iff.mpr fun P h=>by rw[hv' P h];exact Submodule.zero_mem _
 subst V
 simp
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.BMScreen18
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
theorem interpolate_trimmed{x:Fin 4→E}(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (S:Axis k)(hlarge:w≤a)(hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hg:(toE H).degreeOf 3=2)(hx:eval x (toE H)=0)(hse:eval x (pderiv 3 (toE H))≠0)
  (hb:19≤H.totalDegree)(hb':H.totalDegree≤20)(hu:0<Raw.index H)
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
   have hh':=Brunn18.cut_bound hφ hr hn hd hg hx hse
    (by rwa[base_degree]) (by rwa[base_degree]) (by rwa[base_index])
    hlarge h₂ h₃ hi hl hsm hs hbad
   rwa[base_degree,base_index] at hh'
 intro h h₀ hz
 by_contra hbad
 have hfit:=Angular18.Fits.short (φ:=φ) (δ₀:=δ₀) hg hQ (le_rfl:Angle18.width (toE H)≤_)
 have hh:=Angular18.detect hφ hr hn hd hv hfit hpos hsm hl h₀ hz hbad
 rw[base_index] at hh
 exact Angular18.endpoint hφ hr hn hQ h₀ hz hh
end Aster71.Swell.BMScreen18
end
section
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
namespace BMScreen18
open Deck
variable{δ₀:Derivation ℤ Φ Φ}
theorem forbid{trim:ℕ}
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
  (hbl:19≤H.totalDegree)(hbh:H.totalDegree≤20)(hu:0<Raw.index H)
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
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=interpolate_trimmed hA τ.positive S hlarge hsmall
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
theorem solo_visible
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hbl:19≤H.totalDegree)(hbh:H.totalDegree≤20)(hu:0<Raw.index H)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6))(hno:¬ (toE H)∣G)
  (hrun:Runs18 (toE H) g.d jets screen (2*H.totalDegree-4) (2*Raw.index H-10))
  (hplans:Screened H.totalDegree (Raw.index H) (YClip18.excess H) n j)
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
 exact forbid τ hh.toAtom h' g hR hφ hf hs he ((by decide:1<0x2386f26fc10000).trans ht)
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hz hbl hbh hu hQ hok (by exact_mod_cast hv)
  htest ha hlarge hsmall hpay
theorem screen_bound
  (hl:Reach18.High b u (unit18*q) j)
  (hs:∀γ,YClip18.Strong b u γ (unit18*q) j)
  (h₀:∀γ≤u,YClip18.Linear b u γ (unit18*q) j 6 1)
  (hbl:19≤b)(hbh:b≤20)(hu:7≤u)(hu':u≤17)
  (hplan:∀γ≤u,Screened b u γ (unit18*q) j):Bound18 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g p r hb hi
 subst b u
 obtain⟨_,_,_,_,_,c,h₁,h₂⟩:=p.chord
 obtain⟨_,_,hτ⟩:=nau9 ρ c h₁ h₂
 obtain⟨L,hL,hEL,φ,hφ,hf⟩:=field (E:=E) r.full.prime
 have hx:=p.widebox r.toAtom
 obtain⟨δ₀,hd⟩:=has_shift hφ hf g.d
 have hstrong:=hs (YClip18.excess H)
 have hdeg:=(YClip18.joint hτ r g c.fixed hx hl hu' hφ hf hstrong
  (h₀ _ (YClip18.excess_le H))).1
 obtain⟨hG,hno⟩:=Flux18.screening r.full hdeg
 rcases Flux18.run_or_guard r.full g hφ hf hd hdeg (by omega) (by omega) hu with hrun|h
 · exact solo_visible hτ r g hφ hf hd hdeg hbl hbh (by omega) hG hno hrun
    (hplan _ (YClip18.excess_le H)) hl.bound (hl.low r g hx hτ)
 exact YClip18.safe_impossible hτ r g hx hl hφ hf hstrong hd hdeg h
end BMScreen18
end Aster71.Swell
end
end
section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 34000
namespace Aster71.Swell.YClip18
private def naO1:Lane18:=⟨6,18,6,1,1,88199⟩
private def nAI5:List Window:=[
 ⟨463852,203483,2980721,59781,⟨437159,6239,2701846,0x5b11516ed86bc90ccd⟩,⟨0x14e73b5e8c69514195e3b,224214198,(Aster71.Swell.pairs18 96 2076 51615777 90348 2076 0 2 194870 0x2efd5cf12916fd25ec086c43be6737594f3221832522e283243410c4772c7fbe211039a65d04a5e0a2d5d5e3bdfb4bc421646733be7699dc32648453cd3406daa981ddd632d7010ae86ad9c168c768a8b77b42378d5214860631505d11a84ca251ccdf9056adf1e087a2e4d625b5819beaaa8ed717b1d86e686fa8021f5ba09751cb4773480e19712b8c79b51b94938cbb71404d438f1ac4450a7fe9a48c0005a760be5389a107068afaf3b54cc737408fa8b5e1e60d01571fbc2d07a09bfd082ba110fe8f762e22f4b182371fc98e4fc7c6)⟩⟩,
 ⟨559786,253468,3352664,80673,⟨530853,7479,2798541,0xd1e06d91e2ed5c5e03⟩,⟨0x32979f1302d2dc31ad0da,278559851,(Aster71.Swell.mesh18 126734 7 1 63442721 8077567 [3904889,2477738,1526724,959670,626257,424271,300584,217987,163100,125018,97852])⟩⟩,
 ⟨403749,187113,2372297,58778,⟨387370,5489,2895236,0x3cba346a7905ce27e7⟩,⟨0xea5bf4ae5246c255b7c8,205417598,(Aster71.Swell.mesh18 66826 5 1 45812843 6088490 [2894474,1810222,1103933,687275,446900,302556,212744,155649,114611,88626,69389])⟩⟩,
 ⟨511525,246484,3240170,74286,⟨498120,6943,3088626,0xb006e89d27f020b408⟩,⟨0x29340e037f583d461b3cf,270754433,(Aster71.Swell.pairs18 40 5868 58713087 865833 5868 0 2 1299580 0x46a47f7525a0b349b2a6f3047ada083c8a99d34912a6d7d3afd32b4f57ec23c6702b25ba44e07098932ad70366adfad59deeaf88ae1329c85331459a55b0604ec2ab9b2828f765776190636c92bb8d0276846ca9ace80315211ac104ae205aa8573d7e07f5)⟩⟩,
 ⟨580608,290240,3410603,86129,⟨573296,7846,3282016,0x14719b9eebd9f026b65⟩,⟨0x4e9d50fba3d6531b0efbe,318015362,(Aster71.Swell.mesh18 145120 7 1 68087614 9829757 [4516591,2742764,1636114,1004318,647473,433803,304260,221375,163276,126660,97089])⟩⟩]
private theorem nw1D:
  Fund 19 8 0 81097302479 0 2508456 3282016 naO1:=
 ready_sound (zs:=nAI5) Kq
private def nAI6:List Window:=[
 ⟨505191,220921,3269743,66104,⟨475872,6779,2701846,0x7f5277fd1009b1ba1b⟩,⟨0x1d0e4e141d2c16bec4ed9,243497250,(Aster71.Swell.pairs18 194 1127 56345122 8917 1127 707 2 54392 0x89ab35cd2c1606c45707e7f28b6070b283342bce0274bb92fdd1fed8f41192e021630aff09cc56eb21671a8c84bc8c960ae453082f58961416935dc4c9706c807573093ba64c8d46041da5b24ef89b58a60f7ae45925657a5c4de667e896b399c2806fe4efad96059d4e54b95abfc058bb35b6632372c990195fac48d9ae8b41774b52368b92a3ec21ef775b14f3105030402889529d3075d521671e997f179f25db6f6cd4b9c21fc6778166edd20e3b5e56407ebeea7394bbebc0adb9a40254a195450d42e61d5bf4968f8fdc4ddb2184281219d83b7a549ca7b3df42d5fcd7398f7f4443da386ef58c21de45fe617f1fda6e2ddfed5eb68230f813759f9be8c4e169a1461f12d42414ce176c8f30aff49ddf0b52f616e216f58676daa416a42b6e99dd796acb8332e46947cc3b16494113c214caf2644aa3047898b654d257eae5139a989c395d9a6bcbccbd5f23a71b004d8497aaf220f30716d61c8c90b882afddc4ae45131df6f2665b85eefe156d83ab462690b11f714378a956)⟩⟩,
 ⟨412659,185388,2495524,58548,⟨390863,5484,2798541,0x3cff69c02af21f4641⟩,⟨0xe9bda62b7a37c18ff652,203830990,(Aster71.Swell.mesh18 13242 1 1 46820378 5858008 [2851018,1819722,1126539,710463,464699,316097,222980,162425,121660,93351,73148])⟩⟩,
 ⟨413927,190841,2461431,59444,⟨396799,5607,2895236,0x42636b89bd525e7c58⟩,⟨0xff3ab27adb41e3897fe1,209594346,(Aster71.Swell.mesh18 27263 2 1 47121227 6160887 [2947315,1854666,1133681,710776,460933,314072,219325,161242,118836,92929,70917])⟩⟩,
 ⟨563746,270378,3616210,80680,⟨548554,7628,3088626,0x10138fde8930c84648d⟩,⟨0x3b68c12dcfb1d41b7b95d,297123231,(Aster71.Swell.pairs18 96 2758 64793114 131506 2758 0 2 273596 0xa1a1c70072448ba2e69b8baa71a1c0a5729c806d40b75dfb16473de238cfc81e0d1238e1e9edb7d3b9bdbdb52adafdf8ca9424ceff46e1cea978fde504bf3054d4190e44229264ac2026625505e232486fc4717a2f7f5f65b72f8dc38c585e2d7ca8729142d3fe4254ac210c40e0c942506ace673e9670bad6ffcf2f124b28f0da4a200bc2e268d3b2c2e174fc0e4df12611e397d32987a1add4503d0d81d6957027a2f265be8ac99ef606f2a1e39e5d6f5f5dc4c3b8099103445b9dd1d1852a6f31083329a01d6f516fb17405a7f0567b15fe03bbee92c5)⟩⟩,
 ⟨622786,311133,3714469,92871,⟨614848,8411,3282016,0x1b088f2a736e112561e⟩,⟨0x680587e043ccafaaf8b64,341015864,(Aster71.Swell.mesh18 200014 9 1 73519328 10466689 [4837161,2953259,1765843,1089593,701265,472076,330567,238451,179638,136575,106692])⟩⟩]
private theorem nw1E:
  Fund 19 8 1 81097302479 0 2508456 3282016 naO1:=
 ready_sound (zs:=nAI6) Kq
private def nAI7:List Window:=[
 ⟨570679,245991,3600352,78969,⟨531967,7561,2605151,0xc5811f1be647c791ea⟩,⟨0x2dd41a9a0c2af2872b9f1,271078224,(Aster71.Swell.pairs18 40 5856 62684416 797992 5856 0 2 1221130 0x632fc43a55dca7f605b757c9f5258089b535d904332a34160e8a905964acdd4bb969d5de92bb005201cabfa80125ca742610722bcf93a5f66677eda6056c53ee8be6ef48282cede1bcdf12d27ac72dc694b2541b5981d459eb4a09602f655da1a8728f11f)⟩⟩,
 ⟨479256,210909,3015762,66554,⟨451814,6455,2701846,0x68771a2167026ec767⟩,⟨0x19195c5777c4a700e3a54,232252813,(Aster71.Swell.mesh18 195844 13 1 54903166 6474285 [3220872,2095947,1317707,839939,553288,378124,267568,195311,146493,112501,88193])⟩⟩,
 ⟨417029,186840,2540119,57327,⟨394794,5529,2798541,0x3f488fa1e116a50fd8⟩,⟨0xf200759e93229c3390c8,205477833,(Aster71.Swell.mesh18 93420 7 1 47417695 5876505 [2870503,1837094,1141418,720609,471865,320209,227687,165195,122730,96007,74433])⟩⟩,
 ⟨409678,188051,2455620,58490,⟨392438,5532,2895236,0x3f233aa03d81e3f418⟩,⟨0xf1e52574aa0139a5f14d,206591606,(Aster71.Swell.mesh18 67161 5 1 46719592 6035181 [2901411,1832175,1125681,704404,459543,311796,219566,160770,118527,91670,71798])⟩⟩,
 ⟨394232,186833,2240981,58621,⟨379688,5274,2991931,0x3ae4746836000ff31f⟩,⟨0xe311eab8c3c02f5da23d,204848678,(Aster71.Swell.mesh18 66726 5 1 44492279 6239902 [2902100,1781383,1071056,660448,426851,287815,201825,147444,108324,83735,65521])⟩⟩,
 ⟨565585,273453,3104526,84858,⟨546512,7435,3088626,0x108d77e85263b8ba433⟩,⟨0x3fa3c18f709ed6ce90d2d,299467254,(Aster71.Swell.mesh18 58597 3 1 63381153 9366063 [4260376,2565510,1520156,931753,596173,400926,281306,201820,151182,116603,89220])⟩⟩,
 ⟨747610,373345,3998683,109798,⟨737915,10088,3282016,0x381ae86760350e857bb⟩,⟨0xd5b1e66f4c73196e386de,408361567,(Aster71.Swell.mesh18 53335 2 1 84008712 13142723 [5826189,3438526,2004917,1217022,774227,519292,360221,261863,193025,149146,114481])⟩⟩]
private theorem nw1F:
  Fund 19 8 2 81097302479 0 2508456 3282016 naO1:=
 ready_sound (zs:=nAI7) Kq
private def nAI8:List Window:=[
 ⟨505049,217822,3195594,71156,⟨470768,6690,2605151,0x794e3ea6680f69f4b5⟩,⟨0x1c2b2065195fd33b08429,240049832,(Aster71.Swell.pairs18 40 5186 55567870 705684 5186 0 2 1080088 0xbbde71b6b8c115360d007aaa2873d0eba0cbd6bf61d239efd05808075054be6e5e0332158006e9e8aa4da147bfdde913211cf42a83afd3fabc724e14314a7e2682e727e7f2c0feb085c7ec6d440bd7d4b5495aa64644987bf04847d202f88e80e07d490)⟩⟩,
 ⟨434491,190645,2751251,61333,⟨409394,5838,2701846,0x4626cae6cbe91ba40a⟩,⟨0x103c9870592ad9870b9ed,209989714,(Aster71.Swell.pairs18 40 4539 48130141 625341 4539 0 2 954244 0x1494e424a26fbd8a80a9e5601676a704a3e8b68e3e27e364f36089d21d1a57fc04d5dfa2f32424823ff090db03237d223510f404ad473de97d48ddf6e4ab4179f7770a6eec09ee858d2719025bb63fbe512011c70da108d06397a39ac1e4df2a5e34c8)⟩⟩,
 ⟨444619,198800,2723931,62740,⟨420756,5885,2798541,0x516f3135586ef4da9b⟩,⟨0x136ffece42ec7db0ee270,218673398,(Aster71.Swell.mesh18 14200 1 1 50647203 6229874 [3051435,1958614,1217910,770421,504919,343899,242795,176952,132582,101746,79728])⟩⟩,
 ⟨414688,189790,2512349,59032,⟨397012,5586,2895236,0x41e43ca375b635e40f⟩,⟨0xfbfd395dc5c4132861ba,208569155,(Aster71.Swell.mesh18 94895 7 1 47463478 6052863 [2925197,1854110,1143349,717139,469529,317261,224236,164245,121166,94755,72372])⟩⟩,
 ⟨394177,185761,2265532,58093,⟨379307,5254,2991931,0x3a308b2ef6c5f1be7e⟩,⟨0xdf62966634b4f4a8b2d2,203748584,(Aster71.Swell.mesh18 145955 11 1 44600640 6156909 [2881751,1779845,1073323,664180,431028,290347,202738,148909,110503,83598,67282])⟩⟩,
 ⟨438331,210714,2434895,64091,⟨423196,5742,3088626,0x5e6f0be2b1cb326ab5⟩,⟨0x1696f42ef7673a5001bd5,230844876,(Aster71.Swell.mesh18 15051 1 1 49261561 7159946 [3279938,1987894,1182899,726450,466976,314005,219763,159198,118765,90862,71040])⟩⟩,
 ⟨99111,49490,605368,14203,⟨97804,1336,3282016,0x46fbb6746be80504⟩,⟨0x11176a0b725886d7083,54270077,(Aster71.Swell.mesh18 3535 1 1 11824705 1647695 [769232,473563,285284,176800,114476,77481,54584,39822,29945,23118,18263])⟩⟩]
private theorem nw1G:
  Fund 19 8 3 81097302479 0 2508456 3282016 naO1:=
 ready_sound (zs:=nAI8) Kq
private def nAI9:List Window:=[
 ⟨434406,186909,2769118,64567,⟨404738,5742,2605151,0x4212f03b6c5a982d25⟩,⟨0xf52a989d5a6ed189fe91,206036839,(Aster71.Swell.pairs18 40 4450 47931088 601783 4450 0 2 922448 0x58a953b898a4de716a7ca19db41f8305b75c8500334721054570bf87134719df3e8c663a9bc5e2b8dbbc5ebad4934023bb87242112ca732b8cf9bbd0101629e96c3d06f13604e09be22f02c6d117152316332f646ada02da198685fea2bda46147460)⟩⟩,
 ⟨494342,216689,3146102,71761,⟨465662,6634,2701846,0x755209b3dbae795621⟩,⟨0x1b248f368b367d2144626,238713826,(Aster71.Swell.pairs18 40 5159 54878191 708087 5159 0 2 1081496 0xc20249f1916eda31de8ea3819eecadfe233e4bb07af0d1f8627c6f450e4cd9ba59fcb020c8e8a890dac2b1f916f2d85b2ff72e22cf5c89667f3bab41083865249f58ee6992da0b2f507e282afb80aca09af2b60f0282a02212abcc1ec8cc9e554c9cf50)⟩⟩,
 ⟨403205,178785,2497328,56401,⟨381089,5307,2798541,0x36258980a373a87f83⟩,⟨0xcd690549b26a9e3c241b,196757185,(Aster71.Swell.mesh18 38311 3 1 45999345 5549890 [2738776,1768041,1105360,702670,460088,314513,223332,161178,121603,94421,72184])⟩⟩,
 ⟨398249,181509,2435300,56345,⟨381017,5349,2895236,0x3793d646edf1d57d6d⟩,⟨0xd3e5e41676b5d7971631,199534480,(Aster71.Swell.mesh18 168544 13 1 45695855 5752389 [2793351,1779299,1099745,692799,452817,307867,217108,158115,118417,90858,71194])⟩⟩,
 ⟨394055,183634,2287955,55871,⟨378586,5217,2991931,0x38cb94147807b1c61f⟩,⟨0xd7f3ab0896f785ccc269,201517299,(Aster71.Swell.mesh18 91817 7 1 44576678 6023938 [2844853,1768130,1073947,667569,432715,291576,206551,149317,110588,86564,66963])⟩⟩,
 ⟨475002,227249,2674541,67539,⟨458277,6204,3088626,0x80f6b45cbab125df5e⟩,⟨0x1ebe5ba9a99236f0f13bc,249055303,(Aster71.Swell.mesh18 16232 1 1 53597870 7658518 [3533851,2154814,1287992,793301,510885,343929,240882,174571,130264,99667,77922])⟩⟩,
 ⟨714154,355038,3998920,98317,⟨704304,9605,3282016,0x2e4de37dc1cdaa1cd03⟩,⟨0xb03bb01df06140d34a6cc,388705988,(Aster71.Swell.mesh18 177519 7 1 81755667 12234180 [5533491,3318393,1959108,1196814,766600,513141,360121,259695,193422,147736,115311])⟩⟩]
private theorem nw1H:
  Fund 19 8 4 81097302479 0 2508456 3282016 naO1:=
 ready_sound (zs:=nAI9) Kq
private def nAJ0:List Window:=[
 ⟨417693,179570,2666822,66974,⟨389046,5513,2605151,0x3861b8fec6e98c9934⟩,⟨0xd116e24fbc9adaeeeda8,197960082,(Aster71.Swell.pairs18 40 4275 46109631 577170 4275 0 2 885646 0xe93a6e9196aea6c30616d39024e17730c3658f077004dbb807c7894fea8def99ff8082fba5dd0fd1cc40e2d5a8c0f523135e919f9bf956d36d87a05ab205c1baaec06198475240e0e83b348500cd0bb99067b702f0440e59bd42a347f4f310ed530e)⟩⟩,
 ⟨451048,196771,2905315,68883,⟨424525,6030,2701846,0x50861d66703f95cc5d⟩,⟨0x12932e356578ead9599e8,216869510,(Aster71.Swell.pairs18 40 4685 50284919 636209 4685 0 1 487114 0x30c3d7c36d38f3c379eb61a53e83e14c41b44e10a2f4d4d51af5af24b5a3a4b7258ee961e32b1b11a5ef1512561aba01de97c2a52109f9e93ae198df52d07fb60d627e11f8fa6a2e315534f55a2d630508a3c8f168de4fa36cb1600bf752)⟩⟩,
 ⟨553280,246802,3453396,81794,⟨523278,7304,2798541,0xc25e1ea726f01a3a21⟩,⟨0x2e5f822adca44226a25da,271612887,(Aster71.Swell.mesh18 123401 7 1 63505946 7660832 [3779508,2440544,1526516,968489,636130,432869,307550,223529,166472,129561,100691])⟩⟩,
 ⟨409915,186080,2533778,57994,⟨391903,5489,2895236,0x3de07fbdec7bb343c7⟩,⟨0xeb4712bf5edb7c8a12a1,204633768,(Aster71.Swell.mesh18 93040 7 1 47187988 5856531 [2859798,1829136,1136020,716042,470330,318504,225449,165297,122051,95485,72976])⟩⟩,
 ⟨502437,231649,2952291,68823,⟨481982,6609,2991931,0x92d7ac19e2c4ae352a⟩,⟨0x2296c21460f0e40fafdc3,254346110,(Aster71.Swell.mesh18 49639 3 1 56885353 7516562 [3582064,2243451,1369326,856041,554678,376229,265568,191238,143722,111151,85125])⟩⟩,
 ⟨564868,269124,3203183,77543,⟨544631,7358,3088626,0xffc18f2addb97cd8db⟩,⟨0x3cc34a81dd979d4b1414e,295020895,(Aster71.Swell.mesh18 134562 7 1 63827601 9022817 [4182060,2559712,1534286,946691,611328,410160,288043,208771,155774,119159,93128])⟩⟩,
 ⟨706286,352681,3998043,94601,⟨696859,9516,3282016,0x2cb8b41b31155be5ccf⟩,⟨0xab0418b35ed601b7be000,386165081,(Aster71.Swell.mesh18 50383 2 1 81411736 12125700 [5495012,3302085,1950611,1194051,763660,514005,357388,260240,192054,148536,114083])⟩⟩]
private theorem nw1I:
  Fund 19 8 5 81097302479 0 2508456 3282016 naO1:=
 ready_sound (zs:=nAJ0) Kq
private def nAJ1:List Window:=[
 ⟨492677,212666,3096781,95687,⟨458921,6505,2605151,0x6dfef26d7b09042c19⟩,⟨0x198d500628263ec9d393d,234322430,(Aster71.Swell.pairs18 40 5063 54044713 692062 5063 0 2 1058662 0x47844ccadeb5f8e58a3ce6a9bda1af113ee1867306989df181bdbd5c60a70c25bd9f2abe7415c151074f188372eef1efe622c6e16337a8982979dfb851ec3b66ea43ac8c7d004c6a27151b4e1df122e2689b3bd98a2d6b6f5bd0d1bbe503288fee8c03e)⟩⟩,
 ⟨456673,199545,2925277,79386,⟨429770,6102,2701846,0x54e1cd682989d15c75⟩,⟨0x139956a286af12e2f3587,219884845,(Aster71.Swell.pairs18 40 4751 50801294 648074 4751 0 2 991322 0x60cc7696b80ce511ec1e707b869dddaaa7bcf4172d27f3281f71a038522dbc9e9f854a6d29f052230bd8f67a9dbf01aabd43cb40ac350261f6e6b0156190077b492a8cf83cea0b8804d12cec7827089355633500365d58b862ac12387cd985bc2fad68)⟩⟩,
 ⟨410983,181709,2584504,62904,⟨388163,5392,2798541,0x3a1bcabcbab1b684b6⟩,⟨0xdc2fab958ab259b3a9df,200066041,(Aster71.Swell.mesh18 64896 5 1 47160376 5593970 [2777025,1803768,1133253,720216,474685,324298,229448,168512,124624,96509,75682])⟩⟩,
 ⟨391626,177123,2447333,55828,⟨374185,5230,2895236,0x332a9eee4f14d03304⟩,⟨0xc2177bb4cbf0820611be,194854520,(Aster71.Swell.mesh18 139168 11 1 45239445 5537052 [2716741,1747783,1087911,687887,452676,307854,216424,159533,118827,90186,72548])⟩⟩,
 ⟨509829,237552,3030246,68295,⟨489700,6743,2991931,0x9f2b4ea1f41d0d645a⟩,⟨0x25e377f63284591ca20c3,260817815,(Aster71.Swell.mesh18 16968 1 1 58290193 7713909 [3673147,2300448,1403176,875968,569066,385292,270892,196833,147141,112719,88194])⟩⟩,
 ⟨471667,223727,2708036,60773,⟨454489,6128,3088626,0x7b3828c134a7c5ef25⟩,⟨0x1d2ebc67e2430091996b8,245344748,(Aster71.Swell.mesh18 31961 2 1 53493857 7444233 [3472648,2138464,1285905,797137,513336,347898,242287,177503,130748,101913,77848])⟩⟩,
 ⟨480404,240081,3045323,60811,⟨474000,6473,3282016,0x99748e2cae3b84ab5f⟩,⟨0x23befed7dbb6528d4b2f9,263467874,(Aster71.Swell.pairs18 40 5716 55939184 865292 5716 0 2 1290476 0x2c0c02c7f255cf10560f6875b8ebb3ac878ef23637b43b1030de55c4223df3c284ad286e9ac8f34dd0131cc4167aa5fd7b86fa81e99d277440095454a754381f2ed00d3f93698800289325d882d88f10f4a52c6562155f9a9903af749f2080dd898f6b2cd8)⟩⟩]
private theorem nw1J:
  Fund 19 8 6 81097302479 0 2508456 3282016 naO1:=
 ready_sound (zs:=nAJ1) Kq
private def nAJ2:List Window:=[
 ⟨378829,166255,2386251,80697,⟨356160,5039,2701846,0x2888994e85cb5b1d69⟩,⟨0x96206f2a323b0077bc3c,183100033,(Aster71.Swell.pairs18 40 3958 41857494 547028 3958 0 2 834692 0x1422702a1dbe7835efe89376801bbcce9bb5d7e445d495e22c41d99f1a96bc07f8591920a077daa19b6ff8e5cb71f07189e3e801851ce32af4fd7740f736c74a5c875d702e5a54df08f7ddb8357dfaf13ca6d16187e82a2ad24d94f5743bc5ee222c)⟩⟩,
 ⟨732000,324084,3998640,132844,⟨691120,9589,2798541,0x24a4994a74ff8aac356⟩,⟨0x89148a82318aa4369ed94,355668461,(Aster71.Swell.mesh18 162042 7 1 78776776 10618373 [5018502,3122976,1895524,1179354,764414,515706,363830,263369,196692,150537,117674])⟩⟩,
 ⟨504191,227231,3178778,75871,⟨481402,6713,2895236,0x8b8dd74fe24ef90e50⟩,⟨0x21022f8ed10fc9c05e6ea,250057399,(Aster71.Swell.mesh18 146077 9 1 58393909 7061968 [3480957,2246724,1402294,891159,584634,398687,281691,204367,154937,118129,92551])⟩⟩,
 ⟨441640,203103,2651903,54810,⟨423451,5797,2991931,0x573c75d005a949cfe1⟩,⟨0x148949e45c55f0d26f5d4,223124814,(Aster71.Swell.mesh18 43522 3 1 50446048 6519726 [3134428,1977856,1214362,762320,495113,336515,237955,171349,128962,99911,76382])⟩⟩,
 ⟨500663,236911,2904914,61291,⟨482258,6495,3088626,0x9bad4f06ac01a7178f⟩,⟨0x24d187fe6f07517bdd195,259875094,(Aster71.Swell.mesh18 84611 5 1 56995497 7837258 [3674607,2271107,1372264,849425,549949,371267,260515,190067,140155,108074,84523])⟩⟩,
 ⟨592158,294913,3783168,59731,⟨584006,7965,3282016,0x15fcce2636729f475ad⟩,⟨0x51bd61815cd6dd258c5c7,323724400,(Aster71.Swell.pairs18 40 7021 69129463 1055538 7021 0 2 1577056 0x2151b71b00ecaaa956040003d51cefd3d4e6a124799f56786d4aeecca565b54774740ed65d6ce69dce8e2c81ccd88aaf85bc5b834c2da4e2bad20a9f0307ddb19046ce8d7bbb8fafd271d6487a29d73c936ffed2ebedf5da2b22b0db04c346dc5fd3d81b1d3a1)⟩⟩]
private theorem nw1K:
  Fund 19 8 7 81097302479 0 2508456 3282016 naO1:=
 ready_sound (zs:=nAJ2) Kq
private def nAJ3:List Window:=[
 ⟨372457,164132,2269309,82053,⟨349703,4924,2701846,0x2633b5ec2289915f72⟩,⟨0x92948740523f949b4d91,180593989,(Aster71.Swell.mesh18 82066 7 1 42060459 5114858 [2516306,1620408,1011976,641081,420792,285927,203738,147889,109854,86187,66783])⟩⟩,
 ⟨358868,161736,2195310,80864,⟨339289,4730,2798541,0x231d9722778881ebf5⟩,⟨0x87201bdac359d4b6ad9e,177856850,(Aster71.Swell.mesh18 80868 7 1 40988435 5093888 [2485054,1590830,985361,623664,407744,276542,196879,141745,108007,81099,65431])⟩⟩,
 ⟨371369,167554,2325772,76519,⟨354212,4922,2895236,0x2923c8ae7016c3e5ba⟩,⟨0x9bd9086cbd418913b058,184350241,(Aster71.Swell.mesh18 83777 7 1 42898303 5225798 [2569113,1654364,1031395,653642,429920,291474,206611,150683,112972,86753,68024])⟩⟩,
 ⟨628773,289033,3793382,53586,⟨602887,8254,2991931,0x1663012e533943f32fe⟩,⟨0x544de77fbe799edddee49,317563005,(Aster71.Swell.mesh18 103226 5 1 71962732 9257163 [4457079,2818321,1732759,1085668,708119,480427,338216,246974,182913,140921,110252])⟩⟩,
 ⟨577083,271574,3371222,5591,⟨555545,7468,3088626,0x10fb94159d5a6877390⟩,⟨0x3ff7a3b26e604e1761b85,297983158,(Aster71.Swell.mesh18 135787 7 1 65742459 8931703 [4208236,2611779,1582013,982966,637574,429122,301926,219136,163666,125282,97959])⟩⟩,
 ⟨560790,275600,3608963,0,⟨552154,7494,3282016,0x11333073df4295f1a30⟩,⟨0x3f3bc2c6da2355823ffc4,302680336,(Aster71.Swell.pairs18 40 6561 65370665 972827 6561 0 2 1458410 0x181f8cbaa3ec0c756ece50acfa39fc24f329f68ba00476b973eef6833aeedd7d98d9099946d739fa615fbbed8c082ac15f4b0a69059b972227e3a857c606a809654a463d11a39b39a85a3cc86fe85c319094686831bbdc88fb22b658a74df1876a164d4bf717)⟩⟩]
private theorem nw1L:
  Fund 19 8 8 81097302479 0 2508456 3282016 naO1:=
 ready_sound (zs:=nAJ3) Kq
theorem npB7(g:ℕ)(hg:g≤8):Linear 19 8 g 81267000000000000 3282016 6 1:=by
 have ok:Lane18.Allowed 19 8 naO1:=by
  refine⟨by decide,by decide,by decide,by decide,285,4819261,98400,?_⟩
  constructor<;>decide+kernel
 have grant:Grant18 19 8 81267000000000000 81097302479 0:=by
  constructor<;>decide+kernel
 have covered:Fund 19 8 g 81097302479 0 2508456 3282016 naO1:=by
  interval_cases g
  · exact nw1D
  · exact nw1E
  · exact nw1F
  · exact nw1G
  · exact nw1H
  · exact nw1I
  · exact nw1J
  · exact nw1K
  · exact nw1L
 have pay:Supply 19 8 g 81267000000000000 3282016 naO1 0:=⟨ok,81097302479,grant,covered⟩
 exact⟨naO1,pay,by decide,by decide,by decide,by decide,by decide⟩
end Aster71.Swell.YClip18
end
section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 34000
namespace Aster71.Swell.YClip18
private def naO2:Lane18:=⟨6,19,6,1,1,88220⟩
private def nAK2:List Window:=[
 ⟨648203,288874,3998535,87969,⟨614133,8570,2816725,0x16e9dfe7a99af013623⟩,⟨0x58413ef6ccec9d85037e5,317526276,(Aster71.Swell.mesh18 144437 7 1 72564594 9174173 [4447060,2828426,1745973,1098804,717585,486505,344505,249967,187023,143337,112169])⟩⟩,
 ⟨394569,183376,2498313,56421,⟨379028,5219,2992971,0x38c0df4f1aec9f36ff⟩,⟨0xdc79791163a842d63790,201447267,(Aster71.Swell.mesh18 91688 7 1 45522497 5888967 [2829801,1787016,1095328,687103,448619,302716,213831,155567,117457,88248,69928])⟩⟩,
 ⟨546062,267206,3301776,83667,⟨532112,7246,3169217,0xef8c288110c849b858⟩,⟨0x3acb0ffcc9ad9e0c1ddcd,292862354,(Aster71.Swell.mesh18 133603 7 1 63105019 8993239 [4154561,2535693,1516617,934440,602861,404203,283747,205599,153374,117308,91673])⟩⟩,
 ⟨563194,281583,3159318,86803,⟨554248,7371,3345462,0x124ebf7d044ddbc089b⟩,⟨0x468b04f08c699ea2c4692,308025612,(Aster71.Swell.mesh18 20113 1 1 63530851 9887326 [4394516,2597894,1517950,921208,587636,393107,274129,198039,147423,112583,87881])⟩⟩]
private theorem nw1U:
  Fund 20 8 0 89011297276 0 2640480 3345462 naO2:=
 ready_sound (zs:=nAK2) Kq
private def nAK3:List Window:=[
 ⟨635361,283430,3999944,88473,⟨601994,8402,2816725,0x153203c6335c6d4c559⟩,⟨0x51e073365bfd77f2a6a35,311679289,(Aster71.Swell.mesh18 20245 1 1 71827458 8926228 [4355117,2785869,1727491,1090559,713672,485526,342446,249354,186659,143111,112023])⟩⟩,
 ⟨408614,188696,2618394,57742,⟨392149,5383,2992971,0x406e0cb772ab634a94⟩,⟨0xf91090040d22475f8220,207383753,(Aster71.Swell.mesh18 94348 7 1 47271638 6007741 [2906734,1846548,1137146,715574,468130,316390,223657,162814,122928,92468,73242])⟩⟩,
 ⟨501051,243353,3059836,75977,⟨487733,6620,3169217,0xa735130f0559524fab⟩,⟨0x28c7ef5f8ebd375f111e9,266821744,(Aster71.Swell.mesh18 52147 3 1 57971786 8124187 [3780459,2319996,1394182,862529,555074,374797,263750,189489,142194,109855,84031])⟩⟩,
 ⟨710452,355217,3934801,108164,⟨699065,9293,3345462,0x2e60244964fcf63426d⟩,⟨0xb2747bed257bc2cc3dc31,388484877,(Aster71.Swell.mesh18 279099 11 1 79685460 12539050 [5544162,3265171,1901779,1150900,734767,490435,340710,247739,183546,139031,110312])⟩⟩]
private theorem nw1V:
  Fund 20 8 1 89011297276 0 2640480 3345462 naO2:=
 ready_sound (zs:=nAK3) Kq
private def nAK4:List Window:=[
 ⟨618488,274761,3988882,85963,⟨585608,8154,2816725,0x12df76496ab722a549e⟩,⟨0x48cb3af8fb8bbfb3cb8af,302354447,(Aster71.Swell.mesh18 176632 9 1 70577524 8542263 [4209314,2716108,1695011,1076625,706264,481518,340131,246903,186753,142487,111588])⟩⟩,
 ⟨409958,188769,2651016,58083,⟨393239,5389,2992971,0x40e64d02e53abd7d01⟩,⟨0xfa66c1eafd7d68bb3915,207523868,(Aster71.Swell.mesh18 26967 2 1 47566242 5977268 [2903957,1852002,1143929,722269,470610,321615,225114,165686,122294,95644,73086])⟩⟩,
 ⟨519221,250460,3226802,76625,⟨504914,6832,3169217,0xbe21c42451ab66a502⟩,⟨0x2e23fdba04159ab16e646,274760668,(Aster71.Swell.mesh18 17890 1 1 60371975 8269919 [3883827,2403678,1452816,901382,583205,393798,276350,200532,149757,114636,89641])⟩⟩,
 ⟨731928,365955,3995918,110202,⟨720103,9569,3345462,0x3441b9d0a2ac2e234fb⟩,⟨0xc8caa2bff5453dc3300cd,400126465,(Aster71.Swell.mesh18 287536 11 1 81568224 12994636 [5712933,3349090,1944283,1174187,748620,499260,346653,251924,186601,141327,112083])⟩⟩]
private theorem nw1W:
  Fund 20 8 2 89011297276 0 2640480 3345462 naO2:=
 ready_sound (zs:=nAK4) Kq
private def nAK5:List Window:=[
 ⟨561995,248688,3666062,79497,⟨531778,7388,2816725,0xcc386488e951b0ad4b⟩,⟨0x2f65978fe02f1153419b1,273769967,(Aster71.Swell.pairs18 40 5921 62080039 826639 5921 0 2 1257354 0x12da4ffa60a635f482f98d6e8f3264249cbedd32e277fbee25f6fb99e478b4ecc3622d6d2d60e6eaefec12c9410b432ccf39ed40f8ae642ee592316ac3d077ce1e8f3db773cbc3aeda84dd8b4f2341db8bcc52f06b3b9da7a5616f153c7caf697172525ff0)⟩⟩,
 ⟨344811,158264,2241662,48860,⟨330568,4522,2992971,0x2044e1347e461642b8⟩,⟨0x77d062b1222810c69806,174025281,(Aster71.Swell.pairs18 40 3768 38558784 541335 3768 0 2 817688 0x9e7cf37f2f5cc046b81f4dbad2724ed993e3c7a6af0223d40b43778b31991fe99b579c59b147718b41b43c40d77657c67a798da06f04ce2d55895fe7e58f4375923798a6168a4567e51df29894cf05e25100588e7a7313f5f0413c6b756023a9090)⟩⟩,
 ⟨519677,249658,3258929,75749,⟨505033,6820,3169217,0xbd3804cf6c0387cc25⟩,⟨0x2dc6566036213c3a5ebe0,273961653,(Aster71.Swell.mesh18 124829 7 1 60564951 8193956 [3867820,2403241,1458628,906499,587349,395958,279746,202366,150137,116778,90527])⟩⟩,
 ⟨524140,261971,3044025,77788,⟨515570,6847,3345462,0xdbc522803bc4f9c2f3⟩,⟨0x3505f5d4ae58fece23d3f,286757128,(Aster71.Swell.mesh18 93561 5 1 60045435 9065529 [4084681,2441831,1439260,876526,561551,376481,262926,191187,140638,108255,84546])⟩⟩]
private theorem nw1X:
  Fund 20 8 3 89011297276 0 2640480 3345462 naO2:=
 ready_sound (zs:=nAK5) Kq
private def nAK6:List Window:=[
 ⟨605782,267778,3973627,89147,⟨573057,7954,2816725,0x1131c5b5e2fc0e8bc6c⟩,⟨0x3fd2c0d27169603c719e4,294834485,(Aster71.Swell.pairs18 40 6375 67075080 886522 6375 0 2 1349918 0x16c0df0398067c192c8c9d47746657ab81009ceaae9ac6cb7fcda5f40b23ecd2fdd4b1a14ac8ac09fe74bb109a725d1afcab4a69bd3f13daf720752c228a8b61efaa8dbb3553204a2b318fb40a3881ef6030fbc229414b09f797d0628fe67d79b8579736ed7)⟩⟩,
 ⟨451578,206623,2966103,64606,⟨432699,5909,2992971,0x5e53d6b8cc85518343⟩,⟨0x15d97573eab656645a3ed,227275041,(Aster71.Swell.pairs18 40 4919 50697479 700976 4919 0 2 1060506 0x5de066cfecdf9ff010a555e47266b0fd4358722f0026b28a77bf3fcf6da7a7433bb879c4c7dfa0ca59e36ddae398c1dd63d19c0aa64aba2ba649ed2f860ad447a8211d7537fa45bce7dd9916ddb245f407136d7188ca839127980b168d1ce32bee0736d)⟩⟩,
 ⟨480286,229170,3050614,68606,⟨466300,6278,3169217,0x882026d479c5ef538b⟩,⟨0x20c2063f4673cad39c25e,251592721,(Aster71.Swell.mesh18 114585 7 1 56133815 7453256 [3544722,2218455,1350672,843150,548516,369646,260525,189283,142530,107360,84812])⟩⟩,
 ⟨556320,278106,3266521,80557,⟨547159,7264,3345462,0x1171b21ecaa15c9f8e8⟩,⟨0x43654f3816e07fb5d533b,304480258,(Aster71.Swell.mesh18 139053 7 1 64052647 9581012 [4334848,2599251,1536123,938070,600958,402123,282649,203733,150761,117035,90591])⟩⟩]
private theorem nw1Y:
  Fund 20 8 4 89011297276 0 2640480 3345462 naO2:=
 ready_sound (zs:=nAK6) Kq
private def nAK7:List Window:=[
 ⟨518640,228961,3411318,81865,⟨490448,6799,2816725,0x936a3f9d02724771db⟩,⟨0x222b52ff8fb033b500113,252122127,(Aster71.Swell.pairs18 40 5451 57476454 755937 5451 0 2 1152272 0x8120ca29a03589dda12c619abdd660632f51d11af996256f0ad0846a492624822e1d843cd1b201b41afcd63987d0912856f3db58efad3dc38359fc8ae8897b170b0395f05bfcb2d5ee52a433c67b9936ab46bfa401e7d86ad23dbec4ae743e9f4e9415f0)⟩⟩,
 ⟨425269,194260,2818626,62496,⟨407341,5556,2992971,0x49f163e30ddc674d94⟩,⟨0x111dff91230f926c81c32,213732201,(Aster71.Swell.pairs18 40 4625 47929063 654648 4625 0 2 992426 0x5cc380df92841d494c7e9d0a811447c2a91ef11f6db273dd1591b4c581319ee8cd432edc436d1823061831fe4577afd1042e79faa1d1eb907b4f55b5f1047b809999f498b9454a62a92f82753ec43f7d7a3821416a98c7b67e713d3093a4f2656992c8)⟩⟩,
 ⟨525104,251326,3360948,74777,⟨509942,6871,3169217,0xc3cbd2cdfe9627a834⟩,⟨0x2f46b235b1247488144a5,275939731,(Aster71.Swell.mesh18 125663 7 1 61670488 8160169 [3886355,2434157,1484738,926844,602078,406603,287546,208197,155614,119193,93245])⟩⟩,
 ⟨566053,283004,3362196,79494,⟨556673,7388,3345462,0x12b4f461ac83f54e158⟩,⟨0x4855e95a469b5acc6ac3f,309909893,(Aster71.Swell.mesh18 141502 7 1 65516473 9703511 [4408558,2654973,1570504,962645,616798,413035,290399,208371,157083,118221,94191])⟩⟩]
private theorem nw1Z:
  Fund 20 8 5 89011297276 0 2640480 3345462 naO2:=
 ready_sound (zs:=nAK7) Kq
private def nAK8:List Window:=[
 ⟨502882,222317,3263580,93896,⟨475412,6584,2816725,0x82a3e58140d8b10270⟩,⟨0x1e483ec1b2dfb07542d43,244715803,(Aster71.Swell.pairs18 40 5293 55387017 740682 5293 0 2 1125976 0x3a1466edd9eaa87d62c47f9611b9a04772dfaf16e537776684eb29af12b78f2984e8d214ee041cef77acb228f260dc54da896a4e05cf45ca01df40f11a45d776390097998b280d5a46882dde76c23e1d2ef29ca9302e3b993dd2a6dc76999ea9c7b3d1d0)⟩⟩,
 ⟨428474,194686,2855959,65402,⟨410055,5577,2992971,0x4b5da63b3880056dda⟩,⟨0x1121c10d51a4ebd6e21cf,214263319,(Aster71.Swell.pairs18 194 993 48178291 8926 993 779 2 49648 0x34b5907f5eaef9a9ec8ca565b5cfdb2e33c5efd12baa0eb951524da606937dd1331a284d4dab555a2d803d7789fc2e4d570ed0b097649adce5544c634762cf824135045e4265a497bb3fcef5efd83540ffef7b51ba29731f8e980210713164deaaf9bbd73d1f582557b13d0f8406feaac0fedb6091f86ef92f6371997fc002726fd3c341db097bfe9ef4e5f351cdd575c412b50772d524af7ad09b8b3378655331525edf17d1de9e837910c3b4101ba2f3b4a689d004adfaa8d2b359fb7bd1c57138df62516b27cd78d9c403aa30af95addf83e5cd663ca881b40458fe29ec8a91f0b37e6fa3f9d169e55c5a38cb7b6dac9a64828c790cc8d8f468ec8f2350b70fe4a89aaa03fddbe7919b606ef07fe3237b4e777ef4de49cacb01e47271538ee3b66b5dc23224112facdbcaad86b63fd1ab80707f849aa6a16c599c8cbbda70366ac772f3ea1168b2e017c26622ab6cc60d33bde9e85b47ce1428a93ab90b9c87b7eabce0d2bbdf03532f0e225c5dd7eaa33ed61fbf0a3dfa36)⟩⟩,
 ⟨450633,213611,2924003,61334,⟨437053,5865,3169217,0x68186eef33116aca88⟩,⟨0x18f0d2a0d6c4576064edd,234662506,(Aster71.Swell.mesh18 198353 13 1 53032410 6859309 [3296378,2080734,1276854,800376,521365,353645,248963,181075,135467,103841,81295])⟩⟩,
 ⟨561104,280163,3385003,73943,⟨551684,7317,3345462,0x12043ff50e709b7fe79⟩,⟨0x45a88b131581027372096,306900267,(Aster71.Swell.mesh18 220128 11 1 65362978 9537127 [4361171,2640624,1569157,961862,619448,415650,289706,211488,156913,118906,94742])⟩⟩]
private theorem nw10:
  Fund 20 8 6 89011297276 0 2640480 3345462 naO2:=
 ready_sound (zs:=nAK8) Kq
private def nAK9:List Window:=[
 ⟨399599,176302,2502006,88139,⟨377373,5207,2816725,0x33d99d05adbf6f6617⟩,⟨0xc631a56f094bd18718ba,193911170,(Aster71.Swell.mesh18 12593 1 1 44848563 5532428 [2707172,1736090,1078773,682088,446906,304349,214872,156612,117364,90090,70617])⟩⟩,
 ⟨481495,219179,3121173,89859,⟨460624,6257,2992971,0x789a79052c502f46b3⟩,⟨0x1b55cd9b5ce57528576de,241047693,(Aster71.Swell.pairs18 348 626 53425883 0 626 957 2 27576 0x3302438870274c2dbc443470176c0cae44b97deca793d3d9ea6317887d6ed23fde232ec4c3035a67ddf8e94e5ece2897fddf863114f1edda4f720bafcf8955edcdd30c117149d70d3441d6144a3ffcde2f7550b9524f74d175e2789abb162ef0b9ed0f2567ee56dfcffc98d607eb349d272cf3a660d93349297760440e5f10bb61d9b5fbe442d58996cec76e274874169c2fb7caa69870d13eaeb93ba9f286e4203a0a353f1ce296dea0be018691671e4dc63a5b6cef5770382e10bf0b52e8f93c4b9deb77e584d519dda6bc8be4f5b8741d515302b6d8e2a21e5cd4fe9c99ac89ba2f29c1583883779eb1c9e783e69a88ddc2d384c2ea1b69eb03233203febc0faa6b0e56ce6dc4637a589a5e511e15933eb41102176fb39885b16d5c240e852a3fe990fc75e4007aa178015bb5293377763e54b6a358f0f04680726ee00a402fcf924931a2e9155e51db193898f386e9294a152f7c7b30a3b72b0d58af090e09d750d6c19ffa04ce424b7970ef3a119589bf49fc83d6fa0c89b5dc4ae25e091b80b463ed817c35feb7c2ca1a9edef8b6d4fe22399a07eb1338ba91d252506a54d5789e618a245a90dcfd5a010f45580e5810bc6e9df43cd693989dab6554c67d0a1d922844c3190c262f6fcc7d4051ecb210b288bf14ff5be17441b0f88dc178c97fab12768f7eaa5fb172ef2af843614515dd5e7bdd3b1882648e0988e7286ffabcb82c9401df66f4b9fc172aab742742518ada666724481faf269730d58cbca555197979ea307716a97fa532f0d16cd9f0f96475b2241ecdac1af1a4a928937db784d90f99b410d812614ab863503db9a23ce9296c12b667faab93649066a39d816f1e645708a8d4235856657d1987f5395133501edb1c099deb6d405a5f2ba)⟩⟩,
 ⟨434108,205565,2842569,57024,⟨420937,5645,3169217,0x597835ae5589a9db4f⟩,⟨0x14ac04021712ec1e7a5a5,225875913,(Aster71.Swell.pairs18 40 4894 49308114 716056 4894 0 2 1077434 0x77de59528f0ceea32f3133da3c969d2b831ffbc98caf68554294af602de17a0feec94c871d38e370dfaef799ea8e2bcf2e49a180e6d3ef4dd7d3d56155f6ffdf3519f70150a3ede1b6d8f28e3cf7c90ec9a47cb96b140022084e0f5d3324742792c083a)⟩⟩,
 ⟨477082,237465,2902977,50277,⟨468896,6212,3345462,0x95b6e938a5a1ffc08d⟩,⟨0x2416f4b880d3d4777e5db,260190686,(Aster71.Swell.mesh18 152656 9 1 55713685 8041302 [3695189,2245200,1337468,823744,529293,356026,249207,179490,135686,102998,80505])⟩⟩]
private theorem nw11:
  Fund 20 8 7 89011297276 0 2640480 3345462 naO2:=
 ready_sound (zs:=nAK9) Kq
private def nAL0:List Window:=[
 ⟨93947,42611,613258,20944,⟨90289,1245,2992971,0x2c6e2d5cb4ae013e⟩,⟨0xa3300bdb93a7b3d022,46875102,(Aster71.Swell.pairs18 40 1014 10479292 144193 1014 0 2 217938 0xe78e4c67f45fc821f114b3498fc52c922d11c808a54df6779f88e71c28f5793f0012def22dc365da1c62d77172318581b4a7f7d6375f111080e7f40b45527d1b72c70583fd3c9190f025ac8bfca99c658923be2028ca1495)⟩⟩,
 ⟨544577,255927,3602311,13040,⟨527630,7058,3169217,0xda271775184c5dbb5e⟩,⟨0x321975397efcb4d165f56,281338066,(Aster71.Swell.pairs18 40 6093 61988381 881557 6093 0 2 1328896 0x8a1f202bdec92991a17bf030071ffba0260ba779e591475cefe233aede4d5384cba584d281bd2e5be44b2127023ff872b2f66ad570db800ab92af95a0ee9b16788136c834c5d76c98e6732dfed8a77bbbdb6bcd28abe00760ab75752d0a39eaeaf911b7201)⟩⟩,
 ⟨655062,325802,3994737,32957,⟨643793,8528,3345462,0x2135b82a1e6c7752f40⟩,⟨0x80004607d594248f23633,357003770,(Aster71.Swell.mesh18 162901 7 1 76548199 11018262 [5067845,3083216,1837837,1131754,727491,488298,343426,246935,185903,140277,111415])⟩⟩]
private theorem nw12:
  Fund 20 8 8 89011297276 0 2640480 3345462 naO2:=
 ready_sound (zs:=nAL0) Kq
theorem npB9(g:ℕ)(hg:g≤8):Linear 20 8 g 89192000000000000 3345462 6 1:=by
 have ok:Lane18.Allowed 20 8 naO2:=by
  refine⟨by decide,by decide,by decide,by decide,317,5354734,98400,?_⟩
  constructor<;>decide+kernel
 have grant:Grant18 20 8 89192000000000000 89011297276 0:=by
  constructor<;>decide+kernel
 have covered:Fund 20 8 g 89011297276 0 2640480 3345462 naO2:=by
  interval_cases g
  · exact nw1U
  · exact nw1V
  · exact nw1W
  · exact nw1X
  · exact nw1Y
  · exact nw1Z
  · exact nw10
  · exact nw11
  · exact nw12
 have pay:Supply 20 8 g 89192000000000000 3345462 naO2 0:=⟨ok,89011297276,grant,covered⟩
 exact⟨naO2,pay,by decide,by decide,by decide,by decide,by decide⟩
end Aster71.Swell.YClip18
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 32000
namespace Aster71.Swell.BMScreen18.Group20
def row:Lane18:=⟨8,36,6,1,2,88409⟩
theorem paid(g:ℕ)(xs:List YClip18.Window)
  (ht:ready 20 8 g 88935297276 3345462 row 2640480 xs=true):
  Screened 20 8 g 89192000000000000 3345462:=by
 refine⟨89116000000000000,88935297276,row,by decide+kernel,?_,?_,ready_sound ht,rfl,rfl,rfl,rfl⟩
 · refine⟨by decide,by decide,by decide,by decide,600,10145811,98400,?_⟩
   constructor<;>decide+kernel
 constructor<;>decide+kernel
private def list_0:List YClip18.Window:=
 [⟨782857,349978,3611142,107179,⟨742025,10370,2816725,0x3110aea5a2b221913f5⟩,⟨0xb9542ef043996ec868906,517966894,(Aster71.Swell.mesh18 147359 6 1 95822269 9882930 [5146324,3490626,2271324,1483918,993047,687984,1126724,1224403,16059,12172,8445,8717,6287,5277,4513,3922])⟩⟩,
 ⟨749834,349002,3353211,107832,⟨720449,9927,2992971,0x2e67f563c93f1473fd7⟩,⟨0xb1ce5230807604257db13,515910306,(Aster71.Swell.mesh18 232668 7 1 95098513 17856143 [7243330,3985023,2213294,1302138,2738115,280920,20776,14665,11910,7250,6601])⟩⟩,
 ⟨733695,361115,3000382,114574,⟨715477,9765,3169217,0x316329f97872cfc866e⟩,⟨0xcc7b5f0164248c21481a5,532155996,(Aster71.Swell.mesh18 206351 3 1 111696487 57849709 [9640435,6217916,71386,34726])⟩⟩,
 ⟨809610,404718,2959589,124808,⟨796766,10597,3345462,0x4e27a1868db3b1e1766⟩,⟨0x162ad3ba74dfddc0a6f071,594818955,[(134906,169199813),(269812,305295757),(404718,450013322)]⟩⟩]
theorem covered_0:Screened 20 8 0 89192000000000000 3345462:=
 paid 0 list_0 Kq
private def list_1:List YClip18.Window:=
 [⟨819778,366357,3804844,114009,⟨776907,10852,2816725,0x3af5fe151daf7f9a978⟩,⟨0xdd487686baae6ab187d0c,542331843,(Aster71.Swell.mesh18 244238 11 1 99727820 7776796 [4392833,3215302,2241983,1543041,1075447,762353,556004,439483,1773961,13905,11642,10363,6516,7395,4293,5700,2974,4661,2146])⟩⟩,
 ⟨712938,330981,3217197,102339,⟨684683,9420,2992971,0x25baf2ca7d8472c6bef⟩,⟨0x8f242477f18a0b317bc23,489449604,(Aster71.Swell.mesh18 110327 4 1 89248149 13253289 [6018461,3620094,2140392,1310407,896842,2294360,22233,17462,12069,9227,6214,6987,4918])⟩⟩,
 ⟨510690,249267,2130004,77887,⟨497416,6764,3169217,0xb65499003297d0fc6b⟩,⟨0x2ef48804f42fc59fcdecc,367607557,(Aster71.Swell.mesh18 237397 5 1 77752156 39701999 [6752655,4418504,52483,24467])⟩⟩,
 ⟨758803,379319,2820066,115969,⟨746651,9926,3345462,0x3c52b2aa06961c4a02d⟩,⟨0x1121ff0238be09e96b7540,557740016,[(126439,158937174),(252879,286395136),(379318,422024344)]⟩⟩]
theorem covered_1:Screened 20 8 1 89192000000000000 3345462:=
 paid 1 list_1 Kq
private def list_2:List YClip18.Window:=
 [⟨608898,271080,2853184,85316,⟨576695,8038,2816725,0x11ceaa255b31118fcbc⟩,⟨0x421985ba7ea45d45dfefa,401463475,(Aster71.Swell.mesh18 90360 7 1 73560860 3542882 [2227229,1807172,1395107,1051692,785274,588080,447233,341912,268143,210282,445101,720641,6498,7371,4272,5675,2955,4639,3199,1827,3726,1377,3352,1064,3087])⟩⟩,
 ⟨747103,345128,3428663,106446,⟨716942,9839,2992971,0x2d0abc0ec935ca8d0bc⟩,⟨0xa7c27de834d824c40d461,510716540,(Aster71.Swell.mesh18 230085 11 1 91767296 7501136 [4183691,3026575,2085839,1423171,985512,696096,504445,1000264,995150,12680,11786,8573,7019,5867,3919,5391,3791,3371,3033])⟩⟩,
 ⟨767810,371780,3261451,114870,⟨747013,10123,3169217,0x3946a6816fcf146a727⟩,⟨0xe6762405a8bed2f8ffdae,548676214,(Aster71.Swell.mesh18 247853 4 1 111055384 48625135 [9843475,6184237,1769890,45518,25935])⟩⟩,
 ⟨754695,377288,2847603,113857,⟨742471,9865,3345462,0x3b0d12d29361f69ec93⟩,⟨0xfd51f5437b572dbc87b4d,554989074,(Aster71.Swell.mesh18 100610 1 1 136226470 95091591 [12637837,222370])⟩⟩]
theorem covered_2:Screened 20 8 2 89192000000000000 3345462:=
 paid 2 list_2 Kq
private def list_3:List YClip18.Window:=
 [⟨789610,347248,3635417,117360,⟨740914,10309,2728602,0x30469565fa12acc20f8⟩,⟨0xb8abc06bda9ef488f1eda,514184971,(Aster71.Swell.mesh18 376185 13 1 97191063 13428996 [6287336,3881007,2338651,1448713,936955,2050696,629265,19734,12622,10432,9274,5554,5482])⟩⟩,
 ⟨887470,400036,3904081,133311,⟨841828,11796,2816725,0x5271352232fbede8a83⟩,⟨0x14ef3d05b5195c49a3e46e,591059299,(Aster71.Swell.mesh18 333363 5 1 124236562 50850579 [11169275,5882800,3555458,52550,31505])⟩⟩,
 ⟨874604,403637,3944480,126134,⟨839088,11506,2992971,0x546f8ca682d372b60fe⟩,⟨0x13546db17d0ee7abd5c6e0,596980999,(Aster71.Swell.mesh18 416657 24 1 105039390 4474438 [2876894,2381203,1882409,1447212,1100129,838774,642492,498014,389912,311695,250176,793815,711675,9056,7591,5389,6651,4877,3241,4930,3480,3171,1838,3764,2507,1275,3287,2095])⟩⟩,
 ⟨748082,360704,3229712,109883,⟨727334,9836,3169217,0x332c0d97feea6753ab2⟩,⟨0xc828e960c6e954beb5ba0,532648382,(Aster71.Swell.mesh18 240469 5 1 101521150 33356012 [9168673,3939946,4379552,703548,34303,20806,14044])⟩⟩,
 ⟨762276,381061,2924186,113206,⟨749832,9959,3345462,0x3d78966a4a64139e2bc⟩,⟨0x10817e2224c47b59982680,560799428,(Aster71.Swell.mesh18 101616 1 1 138021359 95860221 [12961606,205681])⟩⟩]
theorem covered_3:Screened 20 8 3 89192000000000000 3345462:=
 paid 3 list_3 Kq
private def list_4:List YClip18.Window:=
 [⟨753681,331213,3500466,116943,⟨707031,9829,2728602,0x2803e6e653df36c147a⟩,⟨0x97b97e2233949fd49a202,490606172,(Aster71.Swell.mesh18 23243 1 1 91820597 9240135 [4849745,3313581,2169656,1424065,957011,662966,1095651,1180431,15976,12112,9471,7610,6259,5256,4495,3907])⟩⟩,
 ⟨885842,395855,3956836,134106,⟨839202,11707,2816725,0x50669db92acf13c0612⟩,⟨0x14035aef21ad60c158646f,585295737,(Aster71.Swell.mesh18 58645 1 1 119787860 41725715 [10865461,4539752,5302873,438290,35727,22342])⟩⟩,
 ⟨826467,375623,3596611,123868,⟨785235,10734,2904848,0x4023e9e36e77d5894d2⟩,⟨0x101dc66533f8ffdb624dc3,555180830,(Aster71.Swell.mesh18 250415 4 1 115856358 47990272 [10395608,5975706,2732541,52158,29031])⟩⟩,
 ⟨945983,436572,3878884,138868,⟨907448,12438,2992971,0x7392b20c1d525220585⟩,⟨0x1f20bec9873ff6e0a5c378,643806119,(Aster71.Swell.mesh18 116419 1 1 163194644 107724289 [15330351,1833262])⟩⟩,
 ⟨741368,357257,3251825,108953,⟨720685,9741,3169217,0x314f09125085faf526d⟩,⟨0xbdd209acbc2424f48123a,527830734,(Aster71.Swell.mesh18 238171 6 1 97287600 24381229 [8300716,4040956,2084092,3685298,50233,25831,17315,12297,9150])⟩⟩,
 ⟨794605,397294,3095053,115209,⟨781569,10378,3345462,0x48a15417681f54bfe4b⟩,⟨0x138838edb2b7f9657f1430,584940434,(Aster71.Swell.mesh18 105945 1 1 144315679 99770002 [13704311,194235])⟩⟩]
theorem covered_4:Screened 20 8 4 89192000000000000 3345462:=
 paid 4 list_4 Kq
private def list_5:List YClip18.Window:=
 [⟨847115,371114,3952684,140045,⟨794192,11016,2728602,0x3f74dcf79fa5c603481⟩,⟨0xee7f0c61eac8b122d4f28,549857986,(Aster71.Swell.mesh18 247409 11 1 102393567 7771766 [4420482,3257604,2285931,1582304,1105542,786533,574753,453653,1842612,14833,13421,9842,6952,7747,5654,4865,3175,4829,3363])⟩⟩,
 ⟨375378,167089,1688848,59336,⟨355360,4945,2816725,0x2925cbbf0f4bc7cde3⟩,⟨0xa1b04c8c5673814155d3,247138990,(Aster71.Swell.mesh18 44557 2 1 49481788 14836119 [4414181,1981880,1643494,999630,16832,12464,6778])⟩⟩,
 ⟨842683,381309,3699340,128390,⟨800069,10910,2904848,0x44b44828373d2bf9d72⟩,⟨0x10f75499dd86af135c17b3,563811696,(Aster71.Swell.mesh18 282451 5 1 114053338 40556097 [10350141,4505708,5091090,59449,34253,21448])⟩⟩,
 ⟨944278,434718,3914597,139752,⟨905394,12391,2992971,0x722d551b62c7a323391⟩,⟨0x1da0c866eaf8a61838a50c,641325211,(Aster71.Swell.mesh18 96604 1 1 147886514 84512004 [13522324,5535579,77543])⟩⟩,
 ⟨759170,362344,3383960,107511,⟨737000,9920,3169217,0x352733c4d4918d09736⟩,⟨0xc731bb5a0a77a11891db5,535737333,(Aster71.Swell.mesh18 392539 13 1 95791215 14777005 [6597561,3914441,2290768,1392243,1580055,1781106,24906,18575,11798,9825,8816,5200,5203])⟩⟩,
 ⟨518311,259138,2054561,72213,⟨509744,6766,3345462,0xd26a13c88094194c25⟩,⟨0x369e11e714e79be0fee57,381725091,(Aster71.Swell.mesh18 57586 1 1 85157154 51524251 [8170076,2057526,41374])⟩⟩]
theorem covered_5:Screened 20 8 5 89192000000000000 3345462:=
 paid 5 list_5 Kq
private def list_6:List YClip18.Window:=
 [⟨704016,309314,3236860,136630,⟨659969,9151,2728602,0x1e717d04078b7b523d4⟩,⟨0x7341bde6aee70f7c014a4,458062847,(Aster71.Swell.mesh18 108531 5 1 85353826 8668189 [4536327,3091100,2020205,1322324,888142,614770,1052958,1055776,13723,11234,8806,7091,6920,3851,4224,3682])⟩⟩,
 ⟨751312,335859,3374567,136656,⟨711369,9905,2816725,0x29a0f8d55dc92a6b4c3⟩,⟨0xa168b7210840819fad733,496715182,(Aster71.Swell.mesh18 111953 3 1 95714935 22051092 [7941484,4010331,2114181,2587982,1281724,27416,17638,11439,10371])⟩⟩,
 ⟨480523,216807,2135198,76943,⟨455956,6205,2904848,0x738a655531aadef335⟩,⟨0x1c314570f3af234dc50f5,320732953,(Aster71.Swell.mesh18 144538 5 1 63511555 19420067 [5684040,2528236,2422218,922153,24022,13421,10963])⟩⟩,
 ⟨392570,180812,1652352,58718,⟨376365,5149,2992971,0x36a20542a53bffa307⟩,⟨0xe350c0492d274d932d33,266870446,(Aster71.Swell.mesh18 120541 3 1 61744270 35062552 [5697538,2316050,33872])⟩⟩,
 ⟨788076,375048,3574272,108392,⟨764706,10278,3169217,0x3d5c7e53dbaae4d67be⟩,⟨0xe211ad26f3c71a65e40a5,554874666,(Aster71.Swell.mesh18 250032 11 1 97575097 8330632 [4590468,3283101,2239005,1516969,1041049,733331,529742,1718586,362652,13463,11311,9038,7392,6166,6312,3451,3962,3518,3157])⟩⟩,
 ⟨777749,388208,3117287,100370,⟨764669,10141,3345462,0x427643ba1e8b3a954c4⟩,⟨0x113edc9bc42f82701512b8,572055541,(Aster71.Swell.mesh18 258805 3 1 127970273 77032251 [12361281,3110459,62965])⟩⟩]
theorem covered_6:Screened 20 8 6 89192000000000000 3345462:=
 paid 6 list_6 Kq
private def list_7:List YClip18.Window:=
 [⟨728465,323039,3268501,161500,⟨688407,9521,2816725,0x242b33b9f2b34e7d6f5⟩,⟨0x8b5ce68a6b6c0cb581664,477891303,(Aster71.Swell.mesh18 215359 6 1 92377853 21146732 [7646817,3873148,2043867,2526175,1222762,25799,17281,12266,9123])⟩⟩,
 ⟨764965,344502,3410869,146957,⟨725242,9841,2904848,0x2e2ff6b597887f951e0⟩,⟨0xb4319bfabe2e074e8b44d,509763116,(Aster71.Swell.mesh18 229668 5 1 101137526 30804234 [9045596,4029708,3905360,1432631,37408,21630,16359])⟩⟩,
 ⟨467623,215678,1984589,80384,⟨448228,6128,2992971,0x6e4ce1ee051eb7d9ce⟩,⟨0x1c029601b22c8a1101b5d,318417947,(Aster71.Swell.mesh18 205407 5 1 68923288 33781368 [5869471,4191093,216614,22992])⟩⟩,
 ⟨844038,395615,3454128,119182,⟨811132,10869,3081094,0x4cf115c821b788d8e9a⟩,⟨0x14a84069b6e1848b2b90d6,583692866,(Aster71.Swell.mesh18 105497 1 1 147278054 97866262 [14293611,1008276])⟩⟩,
 ⟨528390,253185,1995778,59423,⟨513151,6915,3169217,0xc957d5068a3af35adf⟩,⟨0x38e28d7c49d9ae10023e8,372493488,[(84395,107047344),(168790,191386777),(253185,281910084)]⟩⟩,
 ⟨778981,389153,3171517,82907,⟨765955,10161,3345462,0x43063089091f8eaa13d⟩,⟨0x116e62e2c267d5c5cfc4a1,573699598,(Aster71.Swell.mesh18 259435 3 1 128740573 77042157 [12548411,3134000,65008])⟩⟩]
theorem covered_7:Screened 20 8 7 89192000000000000 3345462:=
 paid 7 list_7 Kq
private def list_8:List YClip18.Window:=
 [⟨386459,171546,1643282,85765,⟨365096,5044,2816725,0x2df3ac370cd615f237⟩,⟨0xbfc02058da2764706361,253355467,(Aster71.Swell.mesh18 114364 3 1 59397124 32961965 [5364220,2538947,33749])⟩⟩,
 ⟨657530,301306,2992775,150636,⟨628882,8536,2992971,0x1a90cd09acea939c5b0⟩,⟨0x62ed09a196d2878db9dd8,445976385,(Aster71.Swell.mesh18 84577 4 1 80902297 8671446 [4458497,2990014,1925343,1249403,832827,574707,1567695,379841,13894,11643,7230,6703,5539,5750,2949,3516])⟩⟩,
 ⟨566075,264769,2343005,9052,⟨543979,7288,3081094,0xf814e7054fee57657e⟩,⟨0x402d572dff002c9620d6f,390781612,(Aster71.Swell.mesh18 117675 2 1 89615893 51644693 [8529612,2904694,47573])⟩⟩,
 ⟨665464,318326,2528956,1005,⟨646183,8704,3169217,0x1f8d9cdd95277b4d909⟩,⟨0x8e7a95880fc89b1d4432d,468418421,[(106108,134744574),(212217,240718903),(318325,354529812)]⟩⟩,
 ⟨860157,429337,3527732,54,⟨845719,11217,3345462,0x637a196e80208596081⟩,⟨0x1930949d340840ca0beff8,633082779,(Aster71.Swell.mesh18 408892 5 1 132305535 68952828 [12013044,6660316,87251,41402])⟩⟩]
theorem covered_8:Screened 20 8 8 89192000000000000 3345462:=
 paid 8 list_8 Kq
theorem covered(g:ℕ)(hg:g≤8):Screened 20 8 g 89192000000000000 3345462:=by
 interval_cases g
 · exact covered_0
 · exact covered_1
 · exact covered_2
 · exact covered_3
 · exact covered_4
 · exact covered_5
 · exact covered_6
 · exact covered_7
 · exact covered_8
end Aster71.Swell.BMScreen18.Group20
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 30000
namespace Aster71.Swell.BMScreen18
open Contact
theorem no8g:Reach18.High 19 8 81267000000000000 3282016:=by
 refine⟨by decide,by decide+kernel,[⟨3955,2246,3941,54,3285755,0xfa2905f6962⟩,⟨3892,2191,3879,53,3310708,0xe6d1ea5e017⟩,⟨3565,2048,3573,49,3363345,0xaacea762edd⟩,⟨3144,1829,3150,42,3493651,7411041261339⟩,⟨2846,1765,2897,38,3636355,5917870951316⟩,⟨3529,2284,3650,47,3867578,0xe868ddfc217⟩,⟨3332,2264,3498,43,4201790,0xd8e1a38c237⟩,⟨2399,1713,2545,29,4813965,4769483890965⟩],?_⟩
 decide+kernel
private def nmO2:List Window18:=[
 ⟨351148,149500,1121015,⟨326639,4606,2605151,0x1ba320a046163c05b5⟩,⟨0x5233246cbda83c0000ed,119255465,(Aster71.Swell.pairs18 40 4747 51607876 126924 4746 0 1 232949 0x2e5f642e426618fb184c4e286ec262262157ffdb9f36d8096ef639effcc6194871f15f836c0c75dc5a818a5fd8debc6b5f9c9a7a9bc9545e440c839da152ccb060f97ab85ef9c812c2c6fe2a86c91c6a5e7fe0703478f1db7)⟩⟩,
 ⟨1132573,491434,3575035,⟨1065168,15089,2701846,0xc60ef65486b9ae1a0eb⟩,⟨0x25463586b13f1f3324b215,390690683,(Aster71.Swell.mesh18 304221 13 2 167962786 5006673 [3412706,2973420,2488779,2025242,1622767,1288599,1025317,817383,655638,532659,1392440])⟩⟩,
 ⟨464342,205331,1398712,⟨438638,6097,2798541,0x5eca8f25cdb8d5fcfb⟩,⟨0x11899717c4198f1edd463,162609448,(Aster71.Swell.mesh18 29333 3 2 67778560 2173346 [1465843,1264757,1048450,843963,668229,527964,415907,328979,264639,212859,977340])⟩⟩,
 ⟨974409,441249,2868579,⟨931261,13028,2895236,0x7af4c646e0f74164a80⟩,⟨0x169381f96cb6fde031cf59,347823684,(Aster71.Swell.mesh18 147083 7 2 141934403 4804055 [3211386,2752188,2260494,1805041,1419734,1110336,872288,687866,547715,440464,2027022])⟩⟩,
 ⟨1306857,606486,3561823,⟨1254683,17251,2991931,0x1aa279ca881134e4430d⟩,⟨0x4cbf6828d0ce21311f62a6,474932877,(Aster71.Swell.mesh18 202162 7 2 185027931 6993032 [4590761,3873990,3124705,2451893,1898900,1464779,1136603,888988,703619,1123648,2567022])⟩⟩,
 ⟨525482,250728,1363968,⟨506728,6849,3088626,0xc04813a8e0742f1353⟩,⟨0x225282ec65446be5d87a7,195600132,(Aster71.Swell.mesh18 83576 7 2 73437707 3020211 [1955393,1628012,1295795,1001470,767209,585028,450691,351240,274632,983405,441784])⟩⟩,
 ⟨938114,469855,2698283,⟨925899,12656,3282016,0x8c2d8b5e3d96e45cf9c⟩,⟨0x19a31ad7fac3db05502f72,368418917,(Aster71.Swell.mesh18 22374 1 2 140595205 5531126 [3606914,3025217,2424531,1889800,1454489,1117609,863355,673154,530751,2518781,239411])⟩⟩]
theorem nB3R(g:ℕ):YClip18.Strong 19 8 g 81267000000000000 3282016:=by
 refine⟨⟨8,36,11,2,2,88216⟩,0,YClip18.Supply.plain ?_,rfl,rfl,rfl,by decide,by decide,.inr (by decide)⟩
 refine⟨?_,81097302479,?_,naa2 (zs:=nmO2) (by decide+kernel)⟩
 · refine⟨by decide,by decide,by decide,by decide,311,5257375,180400,?_⟩
   constructor<;>decide+kernel
 constructor<;>decide+kernel
theorem no8r:Reach18.High 20 8 89192000000000000 3345462:=by
 refine⟨by decide,by decide+kernel,[⟨3738,2102,3704,49,3358401,0xc5f1f7718d7⟩,⟨2220,1260,2201,29,3394414,1725047799964⟩,⟨3075,1794,3084,41,3507225,6852223868033⟩,⟨3411,2057,3461,45,3731438,0xa7df969a339⟩,⟨3340,2163,3450,43,3984378,0xbe9e2bcd75f⟩,⟨3110,2130,3271,39,4353459,0xabbaeb40d7b⟩,⟨2340,1668,2474,27,4992260,4419178239966⟩],?_⟩
 decide+kernel
private def nmO3:List Window18:=[
 ⟨876969,384246,2821749,⟨828472,11445,2816725,0x4a3aa6cb1bf76e27e93⟩,⟨0xdf131b8f25d4413bd9b9b,305328661,(Aster71.Swell.mesh18 128082 7 2 129107949 3988075 [2704728,2345135,1953970,1581205,1261063,996767,789701,629053,502460,407807,1902799])⟩⟩,
 ⟨1233451,560054,3917885,⟨1180517,16060,2992971,0x143424ae622f38c4608e⟩,⟨0x3c1cad454af142e98ebcbd,444143448,(Aster71.Swell.mesh18 346700 13 2 182986916 5993661 [4027115,3466535,2862400,2296214,1814895,1426115,1123034,887220,708629,1433673,2363113])⟩⟩,
 ⟨1267887,602937,3781215,⟨1230257,16534,3169217,0x19aaec25d743e0e9a0c2⟩,⟨0x4b49f60190c394d129066e,474594651,(Aster71.Swell.mesh18 200979 7 2 185725710 6879075 [4531382,3835454,3104161,2443845,1898227,1467880,1141284,894083,708543,2850030,860982])⟩⟩,
 ⟨788751,396638,2108707,⟨776181,10321,3345462,0x4772f75803af6f35616⟩,⟨0xce5a752a1cdec38eb54e2,308726937,(Aster71.Swell.mesh18 37775 2 2 112005896 4967431 [3171433,2610323,2047162,1564924,1182119,896695,683169,529399,847843,1655160,22596])⟩⟩]
theorem nB3S(g:ℕ):YClip18.Strong 20 8 g 89192000000000000 3345462:=by
 refine⟨⟨8,38,11,2,2,88239⟩,0,YClip18.Supply.plain ?_,rfl,rfl,rfl,by decide,by decide,.inr (by decide)⟩
 refine⟨?_,89011297276,?_,naa2 (zs:=nmO3) (by decide+kernel)⟩
 · refine⟨by decide,by decide,by decide,by decide,345,5841528,180400,?_⟩
   constructor<;>decide+kernel
 constructor<;>decide+kernel
end Aster71.Swell.BMScreen18
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
namespace Aster71.Swell.Flux18
open Contact BMScreen18
theorem nh1o:Bound18 19 8 81267:=
 screen_bound no8g nB3R YClip18.npB7
  Dp Dp Dp Dp Group19.covered
theorem nh1z:Bound18 20 8 89192:=
 screen_bound no8r nB3S YClip18.npB9
  Dp Dp Dp Dp Group20.covered
end Aster71.Swell.Flux18
end
