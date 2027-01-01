import ProximityPrize.SubmissionLower.QuickTier18
import ProximityPrize.SubmissionLower.FieldPairs18
import ProximityPrize.SubmissionLower.MicroPairs18
import ProximityPrize.SubmissionLower.FluxClear18
import ProximityPrize.SubmissionLower.FluxSettled18
set_option autoImplicit false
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
namespace Flux18
open Angular18
variable{trim:ℕ}
def passes(d c b u γ p i:ℕ)(row:Lane18)(z:YClip18.Window):Bool:=
 decide (z.a≤z.l∧z.w≤z.a∧z.w-u≤z.a-b) && YClip18.passes b u γ z.trim z.a z.w z.l z.tier.cap i z.block &&
  test z.tier row d c b u z.a z.w z.l z.block.scale p
def ready(d c b u γ p j:ℕ)(row:Lane18):ℕ→ List YClip18.Window→Bool
 | i,[]=>decide (j< i)
 | i,z::zs=>passes d c b u γ p i row z && ready d c b u γ p j row (z.block.top+1) zs
structure Fund(d c b u γ p i j:ℕ) (row:Lane18):Prop where
 get:∀L h,953≤h→h≤1074→i≤L→ L≤j→(131071+h)*b≤L →
  ∃(a w l trim m e δ:ℕ) (o:Tiers),w≤a∧w-u≤a-b∧test o row d c b u a w l e p=true ∧
   Biv.allowed (131071+h) L m e∧YClip18.Funding b u γ trim L h l a w m e δ o.cap
theorem ready_sound{zs:List YClip18.Window}(h:ready d c b u γ p j row i zs=true):
  Fund d c b u γ p i j row:=by
 induction zs generalizing i with
 | nil=>
  rw[ready,decide_eq_true_eq] at h
  exact⟨fun L _ _ _ hi hj=>by omega⟩
 | cons z zs ih=>
  simp only[ready,passes,Bool.and_eq_true,decide_eq_true_eq] at h
  refine⟨fun L h₀ hf hg hi hj hd=> ?_⟩
  by_cases he:L≤z.block.top
  · obtain⟨ha,hm⟩:=YClip18.coupon18 h.1.1.1.1 h.1.1.2 hf hg hi he hd
    exact⟨_,_,_,_,_,_,_,_,h.1.1.1.2.1,h.1.1.1.2.2,h.1.2,ha,hm⟩
  exact(ih h.2).get L h₀ hf hg (Nat.lt_of_not_ge he) hj hd
structure Supply(d c b u γ n L:ℕ) (row:Lane18):Prop where
 ok:Lane18.Allowed b u row
 proof:∃p,Grant18 b u n p 0∧Fund d c b u γ p (132024*b) L row
def Plan(b u γ n j q c d s t:ℕ):Prop:=
 ∃row:Lane18,Supply d c b u γ n j row ∧
  row.hazard=2∧row.q=q∧row.s=s∧row.t=t
open Deck
variable{δ₀:Derivation ℤ Φ Φ}
def Screened(b u γ n j q c d s t:ℕ):Prop:=
 ∃m,720*m+screenRate b u≤720*n∧Plan b u γ m j q c d s t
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
  (hfit:Angular18.Fits φ (toE H) δ₀ row.q c d)
  (ok:Lane18.Allowed H.totalDegree (Raw.index H) row)
  (hcost:1000000*((p:ℚ)+4)<I₀.card)
  (hp:test o row d c H.totalDegree (Raw.index H) a w l e p=true)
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
 obtain⟨j,y,hnode,P,hP,hr,hne,hg⟩:=Angular18.interpolate_trimmed hA τ.positive S hlarge hsmall
  hμ IRSProfile.card_index hφ hf hsep hd hb hfit hp hf₀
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
  (hfit:Angular18.Fits φ (toE H) δ₀ q c d)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6))(hno:¬ (toE H)∣G)
  (hrun:Runs18 (toE H) g.d jets screen s t)
  (hplans:Screened H.totalDegree (Raw.index H) (YClip18.excess H) n j q c d s t)
  (hj:j≤1100000000)
  (hh₁:altitude (131071+D.natDegree) H≤j):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨m₀,hcost,row,hp,hz,rfl,rfl,rfl⟩:=hplans
 obtain⟨p,hc,hr⟩:=hp.proof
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
  (hc.smooth.trans_lt (by rwa[zero_add])) hd hrun hdg hz hfit hp.ok (by exact_mod_cast hv)
  htest ha hlarge hsmall hpay
theorem finish_visible
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:Reach18.High H.totalDegree (Raw.index H) n j)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)
  (hfit:Angular18.Fits φ (toE H) δ₀ q c d)
  (hG:G∈flat.frame E (H.totalDegree-2) (Raw.index H-6))(hno:¬ (toE H)∣G)
  (hrun:Runs18 (toE H) g.d jets screen s t)
  (hplan:Screened H.totalDegree (Raw.index H) (YClip18.excess H) n j q c d s t):False:=
 solo_visible τ hh g hφ hf hd hdg hfit hG hno hrun hplan hl.bound (hl.low hh g hH τ)
end Flux18
end Aster71.Swell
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
 {μ:I→ℕ}{J:Finset I}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
open Deck
namespace Flux18
variable{δ₀:Derivation ℤ Φ Φ}
 {P:MvPolynomial Coord E}{J₀:K→ Coord→E}
open Plane
theorem Fund.plain(h:Angular18.Fund d c b u p i j row):
  Fund d c b u γ p i j row:=by
 refine⟨fun L h₀ h₁ h₂ hi hj hd=> ?_⟩
 obtain⟨a,w,l,m,e,δ,o,ht,ha,hf⟩:=h.get _ _ h₁ h₂ hi hj hd
 exact⟨a,w,l,0,m,e,δ,o,hf.large,hf.small,ht,ha,by simpa[YClip18.Funding] using hf⟩
theorem Fund.join(h:Fund d c b u γ p i t row)(h':Fund d c b u γ p (t+1) j row):
  Fund d c b u γ p i j row:=by
 refine⟨fun L h₀ h₁ h₂ hi hj hd=> ?_⟩
 by_cases he:L≤t
 · exact h.get _ _ h₁ h₂ hi he hd
 exact h'.get _ _ h₁ h₂ (by omega) hj hd
structure TrimPlans(b u n j:ℕ):Prop where
 short:∀γ≤u,Screened b u γ n j (min u 8) 4 6 (2*b-4) (2*u-10)
 high:8<u→ Angular18.Screened b u n j (min u 12) (max 4 ((min u 12+1)/2)) 12 (2*b-4) (2*u-10)
theorem trim_regular
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:Reach18.High H.totalDegree (Raw.index H) n j)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:YClip18.Strong H.totalDegree (Raw.index H) (YClip18.excess H) n j)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)(hm:¬ Multiplicity φ δ₀ 2)
  (hbl:8≤H.totalDegree)(hbh:H.totalDegree≤39)(hu:7≤Raw.index H)
  (hbig:8<Raw.index H→ Large)
  (hplan:TrimPlans H.totalDegree (Raw.index H) n j):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hn:φ (pderiv 3 (toE H))≠0:=fun h=>
  partial_out hh.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hwide:=width_of_not_multiplicity hφ hn hd hm
 have hlead:∀ν∈(toE H).support,ν 3=2→ν 2=0:=
  fun ν hν he=>leading_of_not_multiplicity hφ hn hd hm ν hν (he.trans hdg.symm)
 have hcap:=(width_bound _).trans hh.full.index.le
 have hsafe:=YClip18.safe_impossible τ hh g hH hl hφ hf hs hd hdg
 by_cases hsmall:width (toE H)≤8
 · have hfit:Angular18.Fits φ (toE H) δ₀ (min (Raw.index H) 8) 4 6:=
    Angular18.Fits.short hdg (le_min hcap hsmall)
     ((Angle18.width_range hdg hlead).2.trans (by omega))
   obtain⟨hG,hno⟩:=screening hh.full hdg
   rcases run_or_guard hh.full g hφ hf hd hdg hbl hbh hu with hrun|h
   · exact finish_visible τ hh g hH hl hφ hf hd hdg hfit hG hno hrun (hplan.short _ (YClip18.excess_le H))
   exact hsafe h
 have hu':8<Raw.index H:=by omega
 have hfit:Angular18.Fits φ (toE H) δ₀ (min (Raw.index H) 12)
   (max 4 ((min (Raw.index H) 12+1)/2)) 12:=
  Angular18.Fits.regular hdg (le_min hcap (by omega)) hlead
   (fun _=>hbig hu' hφ hf hn hd (hh.full.degree.le.trans hbh) hdg (by omega))
 exact finish τ hh g hH hl hφ hf hd hdg hbl hbh hu hfit hsafe (hplan.high hu')
theorem trim_bound
  (hl:Reach18.High b u (unit18*q) j)
  (hs:∀γ≤u,YClip18.Strong b u γ (unit18*q) j)
  (h₀:∀γ≤u,Lines b u γ (unit18*q) j)
  (hbl:8≤b)(hbh:b≤39)(hu:7≤u)(hu':u≤17)(hbig:8<u→ Large)
  (hplan:TrimPlans b u (unit18*q) j):Bound18 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g p r hb hi
 subst b u
 obtain⟨_,_,_,_,_,c,h₁,h₂⟩:=p.chord
 obtain⟨_,_,hτ⟩:=nau9 ρ c h₁ h₂
 obtain⟨L,hL,hEL,φ,hφ,hf⟩:=field (E:=E) r.full.prime
 have hx:=p.widebox r.toAtom
 obtain⟨δ₀,hd⟩:=has_shift hφ hf g.d
 have hstrong:=hs _ (YClip18.excess_le H)
 obtain⟨hdg,hm⟩:=YClip18.rigid hτ r g c.fixed hx hl hu' hφ hf hstrong
 have hdeg:(MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3=2:=by
  rcases h₀ _ (YClip18.excess_le H) with hlin|hdir
  · exact(YClip18.joint hτ r g c.fixed hx hl hu' hφ hf hstrong hlin).1
  have:=Direct18.straight_of_single hτ r g hx hl hφ hf hdir hm
  omega
 exact trim_regular hτ r g hx hl hφ hf hstrong hd hdeg (hm _ hd) hbl hbh hu hbig hplan
theorem trim_bound_plain
  (hl:Reach18.High b u (unit18*q) j)
  (hs:Reach18.Strong b u (unit18*q) j)
  (h₀:Reach18.Linear b u (unit18*q) j 6 1)
  (hbl:8≤b)(hbh:b≤39)(hu:7≤u)(hu':u≤17)(hbig:8<u→ Large)
  (hplan:TrimPlans b u (unit18*q) j):Bound18 b u q:=
 trim_bound hl (fun _ _=>YClip18.Strong.plain hs) (fun _ _=> .inl (YClip18.Linear.plain h₀))
  hbl hbh hu hu' hbig hplan
end Flux18
end Aster71.Swell
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 27000000
set_option maxRecDepth 65000
namespace Aster71.Swell.Flux18
open Contact
private def nB3X:List Window18:=[
 ⟨859277,356483,3539010,⟨788297,10280,2669939,0x3f1b513052303096080⟩,⟨0xfc3e1e25473afb546f147,531658287,(Aster71.Swell.mesh18 237655 16 1 104413689 3253199 [2203320,1907721,1587339,1282489,1021807,806593,638657,508625,405801,329592,267169,435830,1229164,13756,9493,8925,8711,5552,6874,4064,5660,3065,3756,4510,2096,4008,1666,3639,1348])⟩⟩,
 ⟨961057,401731,3821818,⟨881253,11275,2716992,0x6513912f79d80f5928f⟩,⟨0x1a01d69bb07d9768de9851,598718690,(Aster71.Swell.mesh18 38260 1 1 120416864 18839938 [8369308,4940803,2881407,2137493,3718046,55614,36864,25799,18857,14285,11154])⟩⟩,
 ⟨875674,369466,3411607,⟨806960,10355,2764045,0x479486622d8cd2f4c17⟩,⟨0x128d830a0faeadbd05bc3c,549966349,(Aster71.Swell.mesh18 164207 4 1 111385382 23089938 [8877580,4690222,2537507,4474449,272291,40827,26109,20196,14069])⟩⟩,
 ⟨907613,386472,3483138,⟨840576,10817,2811097,0x54dc846e9a7600426e0⟩,⟨0x15ef914b9f6ce19b8aa898,574727089,(Aster71.Swell.mesh18 128824 3 1 115202925 24393061 [9262752,4849184,2610451,4560031,296037,40644,28128,17965,14004])⟩⟩,
 ⟨692609,298850,2831385,⟨643765,8131,2905203,0x1e0c31f2bc3ebf3c763⟩,⟨0x74761e8b1315b3007c368,445737988,(Aster71.Swell.pairs18 208 1897 84385127 23268 1897 1051 2 327150 0x23e170b27de2c437c11be42da540c176419c79e266c8d2848cd7397931f9304f2fb3df4162c0e466729afbf3fc2721edf600e88b5817a0120d7818ed9ab664b05d5f27ecb4dd2c51658e755d176c0eb897f013b2aa290cfb253e16d16f37f480466f720be6ff87c5160a3c267fcc019ad6d8e1ddb4f5759bd40dc1f3897e42afc6b05a84640922397b2040c6156d5f488a9299730dcc42422166064bcec8fdfd1247fa90cccd63bff1b813f5d236c65f951d3aacd63d394966bc1b3c704a3ed42f8b4b6b2141d104c79fe483816c0a201638f0c6859cdda488868e0684b186d63d9424b7729482fd1453f41a3df09d6d7508f01ac73dc7dde8c0733559ef370837a75fe27fde733e23d6aa6415072e54eb4dd5a0fc86d1957f7aee3c5ef776e6782b61033e92ebb1f7a0ec0386e78cc065cc5977fd35be9a5b5c008609b8b4aacf97d0db951a8739a69106454b0c7a14ca2236d077c01cd67bc8325b3f680ef0fc1b84511ab246897796b2efd59f5b20d2eb74b54e26343dcb62526efa7b5823df001bb5e7882826356e7e772bf8fa72f82d6f2b11efc9eb5a64ee71355893856a1e30dcf8d0a5971b39dbf84ad09a3d577d69fe7982c89c918db00f003f67101cc2b81d586e9e2dd471e4a3ba54173a551c5537796be05c40504)⟩⟩,
 ⟨933753,411095,3642341,⟨876832,11146,2999308,0x692421c54ef275c5452⟩,⟨0x1ad9ada7ed92b6ec86f0cf,611501986,(Aster71.Swell.mesh18 274063 7 1 118727490 19946949 [8569268,4924502,2817920,2725893,2876764,50285,35140,23871,17471,13259,10371])⟩⟩,
 ⟨844638,379329,3152212,⟨796372,9963,3093414,0x4a823b996d28cd77806⟩,⟨0x13257b5449442ab5e3f7b5,563469238,(Aster71.Swell.mesh18 126443 3 1 108686565 24779142 [8990717,4560994,3387820,3354800,58709,38173,24748,16375,13940])⟩⟩,
 ⟨625788,288756,2185738,⟨596709,7535,3187519,0x1820cf490a13b493216⟩,⟨0x6b27500faa085193a3920,427531568,(Aster71.Swell.mesh18 64168 1 1 98922805 55869730 [10423340,2472428,64170])⟩⟩,
 ⟨955430,449373,3110616,⟨914133,11345,3281625,0x8a93315969591610130⟩,⟨0x2975f6167a72faaba29815,664030396,[(149791,192016466),(299582,342693365),(449373,503290517)]⟩⟩,
 ⟨838329,407572,2482287,⟨811868,10190,3375730,0x596a6f82fe1dd0c1171⟩,⟨0x1d1c5b75df71dc4cb6f3c4,600029194,[(181143,213761055),(362286,405625755)]⟩⟩]
private theorem nB4T:
  Angular18.ready 6 4 17 9 95076833314 3375730 ⟨8,30,8,1,2,88222⟩ 2622887 nB3X=true:=by
 decide+kernel
private def nz84:List YClip18.Window:=[
 ⟨511077,205164,2139733,58239,⟨458604,6196,2339027,0x6f6558bc799d756fda⟩,⟨0x1d2ea8670cfd88f1eb559,306124736,(Aster71.Swell.mesh18 91184 7 1 62607399 4255392 [2489358,1885523,1355616,958917,681651,489760,360638,773789,684464,11415,9758,8905,5366,5399,4611,5077,2456,3150])⟩⟩,
 ⟨519672,209650,2154923,56143,⟨468601,6224,2433647,0x7a574129075aaab5ad⟩,⟨0x1f9c4b03d0ad472968802,312834229,(Aster71.Swell.mesh18 146422 11 1 63492252 4382430 [2554225,1927065,1381850,974209,690043,496511,364506,992619,476425,11637,9927,7968,6543,5485,4684,4062,3578,3192])⟩⟩,
 ⟨1017730,419616,3996389,118527,⟨927542,12422,2528267,0x777d0245ab3a432f08e⟩,⟨0x1e39c9d125feeb8357e9b6,624183661,(Aster71.Swell.mesh18 17484 1 1 120495011 3913670 [2632885,2268284,1874537,1506254,1191647,937437,738401,584922,467141,376595,306600,252068,1138153,524051,10957,9248,7908,6847,5991,5297,4729,4255,3861,3531,3247,3009,2802,2624,2471])⟩⟩,
 ⟨1011975,423807,3999658,121482,⟨926626,12203,2622886,0x7a885f240d6b5cff932⟩,⟨0x1f683918c45679cc9ae44f,630775106,(Aster71.Swell.mesh18 215267 8 1 122661463 9276332 [5284631,3899711,2738227,1897929,1324972,945397,687197,2429979,307268,20576,16732,14336,9674,9946,6384,6360,6574,3747])⟩⟩]
private theorem njo2:
  ready 6 4 17 9 0 95076833314 2622886 ⟨8,30,8,1,2,88222⟩ (132024*17) nz84=true:=by
 decide+kernel
private def nz85:List YClip18.Window:=[
 ⟨518711,207609,2183611,58482,⟨465166,6267,2339027,0x7585e419ad63a04866⟩,⟨0x1e4cda189ee5bf38ef681,309896872,(Aster71.Swell.mesh18 69203 8 1 62841530 1827309 [1251227,1092341,917769,750540,601852,481322,382138,306305,247549,199289,163917,136401,469334,431567,5835,5898,6177,3412,3978,4638,2162,4024,1649,2525,3430,1146,2094,3063,826])⟩⟩,
 ⟨573484,232360,2406925,63454,⟨517410,6889,2433647,0xb700eec6952e27d2f7⟩,⟨0x2f8da8249eed10f469426,346836938,(Aster71.Swell.mesh18 14753 1 1 70597675 4841159 [2825920,2135255,1533371,1082328,767316,552467,405766,1134994,500530,14166,11041,8834,7232,6040,5137,4440,3893,3458])⟩⟩,
 ⟨465881,191814,1956869,54328,⟨424477,5678,2528267,0x53b8113f7f5702c0bb⟩,⟨0x153d0e8c2167b72149ae4,286107334,(Aster71.Swell.mesh18 18268 3 1 56772390 972530 [717056,658063,587958,513845,439745,373168,314785,262627,220809,186367,155511,132387,113589,95463,82910,72687,226770,397659,5637,3004,3668,4401,1981,2814,3686,1372,2297,3243,989,1966,2954,737,1743,2760,562,1589,2623,439,1479])⟩⟩,
 ⟨1029139,430373,3970095,125954,⟨942103,12394,2622886,0x82afde897085f5c1e60⟩,⟨0x2154d4a8a4cadafa1bfcfe,639992274,(Aster71.Swell.mesh18 464529 17 1 123229396 9523149 [5394209,3960183,2767098,1907834,1329778,945140,688493,2370411,355571,21056,17351,11841,10465,8648,8342,5134,5372,4710])⟩⟩]
private theorem njo3:
  ready 6 4 17 9 1 95076833314 2622886 ⟨8,30,8,1,2,88222⟩ (132024*17) nz85=true:=by
 decide+kernel
private def nz86:List YClip18.Window:=[
 ⟨514309,205738,2164231,59461,⟨461128,6207,2339027,0x7178107c816bddf8c7⟩,⟨0x1d3d429c93419474b4500,307114366,(Aster71.Swell.mesh18 42862 5 1 62283442 1810558 [1239825,1082417,910107,742525,597092,477037,378737,304489,243584,198422,163437,133302,475101,417743,6861,6930,4007,5527,2885,3549,4287,1868,3779,1443,2348,3281,1016,3055,820])⟩⟩,
 ⟨604639,244987,2526181,69163,⟨545501,7262,2433647,0xe223f3cd5819c8bb67⟩,⟨0x3a9c224531c1d607964c5,365618360,(Aster71.Swell.mesh18 44543 3 1 74120018 4666923 [2778493,2138880,1566311,1123003,805282,586832,433423,599734,1174723,15492,10978,10686,7851,5467,6615,4777,3102,4767,3312])⟩⟩,
 ⟨456696,188122,1926542,53901,⟨416107,5566,2528267,0x4d632d697b1ccdd086⟩,⟨0x1384d1c28025d642672c9,280648241,(Aster71.Swell.pairs18 61 3981 55628485 390813 3981 903 2 738982 0x4e24f4b3323b59fc5fde1e7abebfa83ff97686aad358dd759130fe559ad4291fd548f80362bfa3cabd14eb6bbafef7257e863800eec45616b6eae2e1246dcde03a0a9f5ab8fabb9bd316923469d4841f2ee57254f3568b4f2632117724968f3acb5d997a94fc4565aef361f185f9f8b2d3b25b4b4e2ff0bd9806da48e93641c6fd915ceac81a6dba9d85335363d5aa2c8c0)⟩⟩,
 ⟨1024109,427893,3994446,119228,⟨937268,12318,2622886,0x7ff44402f921d977e57⟩,⟨0x202f4316f7c21cf4749094,636607809,(Aster71.Swell.mesh18 142631 8 1 121472609 4040901 [2708388,2325988,1915211,1533282,1208932,948252,744207,589887,469658,378119,307504,402610,1495036,13428,10094,10490,8055,6970,6097,5391,4807,4326,2852,4655,3298,3051,2842,2659,2502])⟩⟩]
private theorem njo4:
  ready 6 4 17 9 2 95076833314 2622886 ⟨8,30,8,1,2,88222⟩ (132024*17) nz86=true:=by
 decide+kernel
private def nz87:List YClip18.Window:=[
 ⟨522939,209128,2207553,64622,⟨468810,6307,2339027,0x7933a7bbc369f322be⟩,⟨0x1f3de87c3c44a5f4a3b2b,312225818,(Aster71.Swell.mesh18 252696 29 1 63421171 1836996 [1257847,1099972,924206,754799,608032,484640,385511,310001,249009,201220,166487,136810,491377,418832,7001,4908,6244,4537,2956,4679,3269,1912,3820,2549,1307,3309,2112,932,2986])⟩⟩,
 ⟨519712,211074,2176924,61235,⟨469006,6251,2433647,0x7c046ee80f4516095e⟩,⟨0x1fd3c078ed05f0498b781,315013940,(Aster71.Swell.mesh18 35179 4 1 63161070 1881555 [1283357,1117823,935077,762350,610096,485134,384781,308680,247447,200564,163078,136343,702076,194980,5853,6982,5122,4493,2917,4648,3239,2961,1655,3602,2364,2221,1027,3066,1903])⟩⟩,
 ⟨506299,208009,2143178,60703,⟨461106,6157,2528267,0x744af71430f0616ccb⟩,⟨0x1d10a00b7098edab4fb3f,310397040,(Aster71.Swell.pairs18 136 2009 61636111 60416 2009 1033 2 248334 0x5c166aee90663ae0e56313592db35d0fb1d205fa114fcd600537f96c1552bc29b7cfc0bc943d3e1dda83af53a367f8fb66367a1130be4df07b2b10154877fbde3fc0b06e1ed4be9f11c72686bc579f3b5d32763969af0fda62ea7570f4881a06a6f038e207c83031dffd31c08676bd853cada7297b60ab17caaff606d4145b7305d1bfb86092b87c55b49043a676a8740208d0dd23426b200596531a86f0b6b96bce66d4d6217e8ea01ab66ad5702c481865b723dc4980a8f9a7cdd689802aa29f29fc6d61971f0bd224d9c0989aa53afdbb02f75336765ce4164a29c24e199560850126f408ac4f0238008cf4d89faa8c18108bd6fb8fc27836b5af255a59719b3b0ebfcf6285b18e8e58f36ce46a75e0d4e61969913211075cdece1a225c18c30b53257bf172f6211bb276cc8a5659)⟩⟩,
 ⟨984066,410405,3963278,118912,⟨900345,11818,2622886,0x6caf2db15b0bfa4499f⟩,⟨0x1b6e8202447e8df8d1aaf6,611400983,(Aster71.Swell.mesh18 273603 16 1 118502207 3804521 [2564133,2212419,1831599,1475107,1167669,920397,725844,575539,460947,370183,302279,462201,1409739,14809,10354,9634,8234,7122,6229,6573,3835,4410,3999,3649,4429,2030,2889,2701,2539])⟩⟩]
private theorem njo5:
  ready 6 4 17 9 3 95076833314 2622886 ⟨8,30,8,1,2,88222⟩ (132024*17) nz87=true:=by
 decide+kernel
private def nz88:List YClip18.Window:=[
 ⟨499955,199942,2113181,65136,⟨448127,6024,2339027,0x6542c6e173dd40c714⟩,⟨0x1a1bf467a7df0d1ac32d8,298538840,(Aster71.Swell.mesh18 174949 21 1 60672100 1755020 [1202410,1051023,883476,722362,580850,463538,369612,295804,237347,194364,158465,130957,485630,385466,6763,5781,5010,4400,3907,2436,4252,2908,2681,2490,2327,2190,2071,1968,1879])⟩⟩,
 ⟨930329,377717,3895059,118699,⟨839493,11185,2433647,0x4f88b27df160248d7c5⟩,⟨0x1467c02299457658793ec5,563717859,(Aster71.Swell.mesh18 251811 16 1 113023447 3367144 [2295577,1999367,1673503,1363001,1090162,867210,689196,549988,442828,357118,292662,241417,1257809,346676,10472,9732,8316,7192,6287,6624,3878,4449,4030,3680,4453,2055,2907,2720,2555])⟩⟩,
 ⟨472165,193223,2013508,57084,⟨429746,5723,2528267,0x574862029bcfb6ae1f⟩,⟨0x15af4ccffcca00e68ebf2,288472388,(Aster71.Swell.pairs18 350 731 57611513 0 731 1067 2 84706 0x1323693eebf6a1e1a519c3966d22db280a1a26bf82d9bf2814150b8f5ca1afd495b2f43bf25e9e4c1ae0c6984c787ae804b42a97e96c71b66b9d00653057d836afb7b30e8e7b4e7682425d799f6ea685c9eb8868835d867313311aa2d981a8bcb2a463343a04d42351420f6343fd873492e01fa99561ec128a35ce13d08cae57af8cea8a8013e0d708ba7284500af66054840e17b24c4e93a413cbed668953e29998288fe3199af633341668617ec2abe5560d69dd8e618e21f8d6bd6d5f9bee667db20ad4ba822cd587965c914829b2b59bee96ef2ad786297f2453a0636efff4c55dfe4d338fbef9829d6b06c1270bd2516e6133e9240c77e7fe711041f5de34670364a06baa959c6cfe11677adaa5f455ae3f7355a0aa9149009e6606e587e883fe9057e1dd9bf14f3e1c46c7f909926dd0b2d3dd6cd3b183f8f3f1390750714175866bb0dcdd54794aea833509b2811df3b64bdae17a5349fabc1a39e77d2dbc431a401a9da71d694998849e8443ba09894dc891a15f889c47a824cd40512e263662077ca240b00e7aae11f98e68ecbf6095e1a61a145c800b59d29713461dac8f731d7bd90f03f73269d7d2f0550a089481217fd4bd5e41d863d5bc6c8c24f7e98ddd655a41f153afb5b50db6e82a9c59177617bca543cba869b22f86e6aaef64b9ec15106b6b7a26ae074e1fde8fc2628bf6a81f290e06a3969caa43b5ed6169a4962d0401c1b8d59d1acde8c83a257ee4d261ad62f39a2dafc8d9bebbcb82ebec3dcd5681336f532971aa040c374153cdf2e438b4b6bc4ee34691be7c3329762e933cb6e21993620e810e6b06df682674c04e81172c80dc4aac8e3aaf99fa0d541855e53ae0117d7ab7dc8b2869684a4931a76d7e37f07e7e9f4eaf2ba2d7d551d97257cdc8dadb699b48d7d249189153dc7c3dc2c58135ed4e56b50c491bb571172ca967d87885d04e9b8d7c5aad5b75e655d98e0eba7cb3cbc8b48cfba789ddbcd9c6f2e0680cd9)⟩⟩,
 ⟨472657,196592,1975534,56892,⟨432247,5663,2622886,0x5c0f8e644ca3bba7c9⟩,⟨0x171ff366b47bfa37961d8,293348742,(Aster71.Swell.mesh18 131061 23 1 57628179 828314 [624799,581266,526562,468033,409546,352317,302039,258072,217998,186019,158487,136332,115302,100080,87551,74369,65775,139518,471564,4516,5118,2596,3342,3071,3911,1576,2476,3404,1135,2096,3073,845,1841,1776,2790,593,1619,2648,466,1505,2546,373,1421])⟩⟩]
private theorem njo6:
  ready 6 4 17 9 4 95076833314 2622886 ⟨8,30,8,1,2,88222⟩ (132024*17) nz88=true:=by
 decide+kernel
private def nz89:List YClip18.Window:=[
 ⟨958960,384138,3994980,134750,⟨859527,11553,2339027,0x55efd5652df9f5ca0cf⟩,⟨0x16241ac6e463952f6e6e06,573214655,(Aster71.Swell.mesh18 64023 4 1 115614890 3402653 [2324118,2027186,1699080,1386636,1111733,885151,703469,563485,452470,366838,299081,248564,928820,720004,10617,10921,8417,7276,5286,6684,5001,4495,2997,4786,3411,3154,1859,3814,2574])⟩⟩,
 ⟨925085,375050,3879309,125665,⟨834526,11105,2433647,0x4d889d88a3e541b2ca4⟩,⟨0x13df853c57dfc5f0a2eeb5,559818503,(Aster71.Swell.mesh18 250033 16 1 112413518 3337268 [2276417,1983521,1661075,1352861,1083799,862008,685314,547053,439659,356273,291287,240317,1261817,335798,10468,9729,8315,7190,6285,5552,4947,4449,4030,3678,3381,3126,2907,2719,2556])⟩⟩,
 ⟨932878,379776,3860226,122762,⟨845199,11246,2480957,0x518cf6267c918e3c1d2⟩,⟨0x150c456cab67d72a0034c5,566439286,(Aster71.Swell.mesh18 96451 4 1 114276828 7990946 [4642062,3491467,2495210,1755876,1240587,891148,652339,1812702,816177,21688,15696,14361,10766,8892,6397,7443,5510,4827])⟩⟩,
 ⟨1013247,415943,3985530,131123,⟨918009,11990,2528267,0x745d41f69c219108358⟩,⟨0x1e300d4d2364eb614605ec,619527877,(Aster71.Swell.mesh18 277295 8 1 123725530 15175863 [7449191,4788241,2978902,1884010,1414087,3361635,42062,31166,21923,16549,12869,10268,8379])⟩⟩,
 ⟨975015,404898,3962712,123793,⟨891401,11665,2622886,0x67dc09083c855c6030d⟩,⟨0x19c048476eab774bc6c22e,603533412,(Aster71.Swell.pairs18 72 7295 116850677 600325 7295 826 2 1346606 0x2876ba214258814c17530cdd784a11649317243f1bf2400aaa20a04d7c4f8a1ef87c04b1d8c7f15335dd5438d4e7d861d0305869290a4dad060bd08945a18a88a0c960fdcb739319e00226fc2800e65058a87599014937b754ecfd7fa8ad9ffbee69849b1e6420aa01882aa3cb0154f3507c30e28b1fca5f3ea5ecfb9c0c9cc95dbe08b5531c1f7a392e149b620775fd908d05df6f8ea279163cec3aba4e06dd255da1cafe4b612fe9a5ebaeafc3e9e392eaf0ce)⟩⟩]
private theorem njo7:
  ready 6 4 17 9 5 95076833314 2622886 ⟨8,30,8,1,2,88222⟩ (132024*17) nz89=true:=by
 decide+kernel
private def nz9a:List YClip18.Window:=[
 ⟨929041,373162,3891381,145809,⟨832609,11185,2339027,0x4c1824a35ec1cf1509b⟩,⟨0x13acb96818caab6dab49c0,556960837,(Aster71.Swell.mesh18 77742 5 1 112426004 3301549 [2256160,1967765,1651299,1345959,1080310,861196,683996,548030,439194,356827,292849,239976,990951,612967,11483,10754,7206,8229,5187,5526,5999,3357,5086,2592,3367,4186,1825,3783,1473])⟩⟩,
 ⟨430076,173777,1804188,62526,⟨387742,5146,2433647,0x399060c512866af7f3⟩,⟨0xeb69546b37cf5462d5c9,259436184,(Aster71.Swell.mesh18 115851 16 1 52203627 1542463 [1053577,918072,770333,627586,502431,401301,318744,253761,205713,166152,135018,113251,590683,153044,4895,6190,4459,2862,4582,3167,1813,3724,2457,1219,3225,2034,859,2915,1768])⟩⟩,
 ⟨951465,387121,3952597,135088,⟨861868,11458,2480957,0x58245dafe3a47737ab5⟩,⟨0x16c0dd4253dd3f9a73d0e2,577515044,(Aster71.Swell.mesh18 270370 11 1 116747106 8126973 [4726084,3558413,2546494,1792141,1267563,910964,668073,1875421,814438,21226,17230,13651,11053,9121,7659,6528,5641,4938])⟩⟩,
 ⟨970944,397824,3959591,134777,⟨879358,11467,2528267,0x61be0c1ea89b9f43b38⟩,⟨0x191fbff026ab12da858f2d,593461598,(Aster71.Swell.mesh18 75776 3 1 118415215 8463810 [4890381,3658546,2603562,1822729,1283342,921227,673535,2492263,204071,22685,16458,14957,11243,8203,8857,6634,4658,6085])⟩⟩,
 ⟨865455,360037,3654975,113489,⟨791353,10362,2622886,0x40b470dc1393a67f90c⟩,⟨0x10149b1c05e2ad6c90c55f,537483426,(Aster71.Swell.pairs18 136 3478 105729953 106401 3478 1006 2 404376 0x59b32fd131547d63c6eeae25cdcd66b2454da8d1e0739e30ac26e421b7042643ee2ec97e97b6975958adc20314ae7d739a22d818cf20fd8ce57ab8d1df132d82e063809601be6f57daabc2100fd2b150de564f6e1b37a777ec06f9af8ec3b8d5192ef310c8b704dd4004c091709c99cc06561d5646c1fb8a87d8ce8f5b2f43edb1c583115d7d393736f2677f997c52f00e62fce1c3bd22b019a5eb93ba552c5f5f605d75ef0cd34932ca9e652490072e67bbcf1844100210bf5d4d59373dd08d8d27ca50775db4cc246325563f2b2e75e8fc4686f48b606d5dd233c5f937ffca0b97bba7fc70ee8730bdec9cd5a0c50290fd5dc22ec3dc0dd96ff0d1bbb0642df81bcdb29aeb7e483c5303ff4079591483b1e3adfc09b7a87a0f55f555e5948811231f74839fd893196cc3dcb5a0a24078fc1be9ee1d4aad6576c85d)⟩⟩]
private theorem njo8:
  ready 6 4 17 9 6 95076833314 2622886 ⟨8,30,8,1,2,88222⟩ (132024*17) nz9a=true:=by
 decide+kernel
private def nz9b:List YClip18.Window:=[
 ⟨522433,213787,2173840,99318,⟨472091,6329,2433647,0x80722df45f77100e13⟩,⟨0x20f4d5f3d9c7e4a106be8,318856721,(Aster71.Swell.mesh18 169672 25 1 63217543 1085152 [799469,734163,655587,572131,490667,415770,348994,294006,245840,206470,174002,147292,125308,107181,91218,80659,249934,445880,4952,4404,3954,3580,3269,1935,3854,2596,2431,2291,2171,2063,1971,818,2889,1754,1697,1646,1601,1561,1525])⟩⟩,
 ⟨794986,323688,3298267,124451,⟨720059,9569,2480957,0x2b03e5caac4fae4c16d⟩,⟨0xb1c4bcb01766ff756eaf8,482864886,(Aster71.Swell.mesh18 267171 13 1 97514010 6802713 [3953644,2976300,2128610,1496613,1059701,759916,558869,1586593,656692,19847,14553,10495,10469,6718,7638,5625,3812,5370])⟩⟩,
 ⟨817687,334949,3340308,124695,⟨740428,9648,2528267,0x3122ee9b8dcf93ee818⟩,⟨0xca1e6a3e714e1441c6c85,499721397,(Aster71.Swell.mesh18 148866 7 1 99796514 7119155 [4115000,3081498,2191831,1536782,1082625,775099,568993,2120491,153698,18292,16069,11919,8607,9088,5681,6851,3944,5480])⟩⟩,
 ⟨925610,384480,3906819,136691,⟨846025,11060,2622886,0x546404cec889dbb7cdc⟩,⟨0x14e6c09dc289189d8b5031,574017068,(Aster71.Swell.pairs18 212 2395 112976704 23987 2395 1043 2 430750 0x25f3935b813eb6e4a9445a2febdaa3e291542bdb1d1b07226564a6e57a94e64c538847592bcb59b3f2d29c70a60e637cf68e4ffbf48e57a15a4d0cc216457247e57aa4f76d721551afcea9688a8765b83791279efb8d4e97a34742bc1a373f19dd51f7d408a5ab9ded7d1dacc2091f45ef291d3e8ae23a62fba88362297b134e96e6185c4383277038244d39db1edf5bc3981e66b0d4b90378d2c6236f2a683599dc218cc13873fd906bad6cdaf35a71c9e096738b78b225e64049823a769f842039d2328bfc77a60eeead47d3390a8ce927beefdbadf5cb972e896560d1b3b3bdc5f0c140338a2e83adb10c719b5c28ed3122236efe71ba22499510fbf0ae86e51cbda56208d2183e0c4d13e5e5bd0fa0ba952b4d646b5297f2a22e9c68b4c62528e31783b5a0a0ae411b700b2c6e0cabe89382d2bce6891a3f97598900e0f85a6c4db9c17ee2d5716443bcb4fa1c59b39f5ccccfa0b02364d52e1208ba64610ab993ca475aba20ca00646f0490ec0309848485752efa0fd9b05bd579c15e1c053b3d13c3eb82386d654f764f317e61578b530448d44837c16ec4df4b14c40c4ceefd0525ebf59d4c7b1e33b312eb813cc881007528b7504c1daa591035d0269fe31927dee7e132fa90c9b24f4293c90f8f8960f48f9c9820f0b0ffb26f7cfc0d4f9da0e805bab59bb0e95e0101ff7)⟩⟩]
private theorem njo9:
  ready 6 4 17 9 7 95076833314 2622886 ⟨8,30,8,1,2,88222⟩ (132024*17) nz9b=true:=by
 decide+kernel
private def nz9c:List YClip18.Window:=[
 ⟨897386,364238,3605130,171781,⟨809184,10747,2433647,0x44c66cf752ed0c93528⟩,⟨0x125cb2ec5757cecedc4302,542774425,(Aster71.Swell.mesh18 242825 6 1 113602339 22090117 [8806907,4777398,2629347,3673823,1331157,44071,28596,20095,14761])⟩⟩,
 ⟨805274,332063,3361087,151370,⟨733165,9777,2528267,0x2ed408020de32ba2da3⟩,⟨0xbe438a2fbc4f4654dbd4a,495241210,(Aster71.Swell.mesh18 31625 3 1 97878499 1691848 [1244647,1141896,1019680,888850,760955,645421,541983,453251,381094,319167,267876,228221,193270,164231,142882,122645,488643,584721,7078,5159,6600,4954,3400,5136,3721,2356,4247,2959,1698,3678,2462,1265,3296,2126,966,3032,1890,754,2843])⟩⟩,
 ⟨810216,335739,3401007,137736,⟨740117,9652,2622886,0x314af92f92422979b32⟩,⟨0xc44f977d0cfce11dbfe82,501208258,(Aster71.Swell.pairs18 72 6049 98612551 486219 6049 853 2 963506 0xb8e433288b446767b55fb32cd3a56e4a4a7941dc9f11d7fd364652196c9905a9607efcc19013ed959e45658e01d4d11964b540b80a89ce8f9baa3bbf4d0b8e402422a5b7e1730db75f9009cbe297187e340b0d5a8f03cb4780c23ecbe332ffd31ffe4818eea20f90a639d2da80ab5507d6e495361d2a23dc6bb02eab67e2372a76af24e47206154ea33b790b2a29d731a7b9fd34e87bc7755a53df5e25bd865539db3ce2938c8c5be9f001c5d9c50ec)⟩⟩]
private theorem njp0:
  ready 6 4 17 9 8 95076833314 2622886 ⟨8,30,8,1,2,88222⟩ (132024*17) nz9c=true:=by
 decide+kernel
private def nz9d:List YClip18.Window:=[
 ⟨815419,332372,3169642,166162,⟨735448,9778,2433647,0x2f47bb624311b22c3ba⟩,⟨0xd1883236ca330d279a268,494602416,(Aster71.Swell.mesh18 221581 4 1 110870473 40016303 [10078438,6022476,3188680,67201,38077])⟩⟩,
 ⟨828361,346356,3366599,173147,⟨759264,10040,2622886,0x36d357a2c787b5ba1da⟩,⟨0xd8cc2f928f12b4b7494e2,515970091,(Aster71.Swell.pairs18 350 1311 99445371 0 1311 1063 2 136522 0x17dab73146a79cbd3356cb780be9d231d83a11063e162e331acfcf8d18a31568a7289fa8a7f7ab8c95a4d88b733927add296c65b5f1fd164a1e26e1af7c07191b6bf541b339d977613046fbf9ce0c8365c3357d84085a30b80122bdccf9f269a0ec6c9ee64bde8bb7b768ef8b3088b0eb6ce4030eda7cd2033d60b32931b33696885aab7fe3e16c653f489f9638d3d1965cccb9d089453b40c9905c901fd841a903824e5827bd61584932469571f115dbfd1a74d61d57490912c2fea28d14544c5368a29394013f79923132c363e5a932bf9d60cb88c29f43ea1374375747850b130da17871091d4eb88c5497ff55200ba7ea527822626417dac187d43c97e75dedbec1b96b7a013486c2f00610bf1c0b5c3e6441dc33c0af9ff785753d9ba4d0e8795d594cec4f8100606c72693c12457032aea209d3d006ba93c6512bb4f52a0494d742fe6f268df621aed81891c6e257db12aa81c10ffff795e71b4157e22d232591aa94d75cc4ff96987968dd9a7e29847208a9a7e9848fd518a48f08bbc2e2937d4128e47b132e6c5e446e9b850783f9c861d906b1cfefca4ce1d0cd5b29ac958589a5a7f48f7a99fd1b8c2f9cea628d5c6c3533f3f412aefd515af4ee98626e1ad33e1d4a8867cb169551d87f2e8364acab9e244db3bff0e1d3a80d17daf6c4ba1b31f836fa656e8b25366cdc05b2b0cc3fe2c15999cd9b69a4b8a208f09d39a384300752e6a197f6a3b9e8b7a1b71f7a54d9fe3a4608eaf5646a5867495fb91bee724104f96ab9357b45207e42bbd78f0c0fa4231c1b06c8f73685ce878bed9a358f682ae328d8a1bccbed83e79af4ad7991fabbcb75a86b2447de32b7a08651cfdf2fbeb952a9041db9ecbdda33057635c2d9bf09e4e5fca34b4230144f8c4ac954fefcc546f1a071bc74835053dcce3f8d830287f6ec1582274711726ab11e149f7e2fcd2f04a35473eb56f04c66717b062df3c2b8b88daf49f6e039b488e76ca56ba7d0793e3bb40ca244a922e6b4370ad3adcf5539a28a85132e294d356ca333963acd621)⟩⟩]
private theorem njp1:
  ready 6 4 17 9 9 95076833314 2622886 ⟨8,30,8,1,2,88222⟩ (132024*17) nz9d=true:=by
 decide+kernel
theorem nB0A(γ:ℕ)(hγ:γ≤9):Screened 17 9 γ 95400000000000000 3375730 8 4 6 30 8:=by
 refine⟨95294550838238111,by decide+kernel,⟨8,30,8,1,2,88222⟩,⟨?_,95076833314,?_,?_⟩,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,319,5389963,131200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · have hend:=Fund.plain (γ:=γ) (Angular18.ready_sound nB4T)
   interval_cases γ
   · exact Fund.join (ready_sound njo2) hend
   · exact Fund.join (ready_sound njo3) hend
   · exact Fund.join (ready_sound njo4) hend
   · exact Fund.join (ready_sound njo5) hend
   · exact Fund.join (ready_sound njo6) hend
   · exact Fund.join (ready_sound njo7) hend
   · exact Fund.join (ready_sound njo8) hend
   · exact Fund.join (ready_sound njo9) hend
   · exact Fund.join (ready_sound njp0) hend
   · exact Fund.join (ready_sound njp1) hend
 · decide+kernel
private def npf6:List Window18:=[
 ⟨653692,258921,2822135,⟨586829,7791,2385823,0x125210a629842c03f6d⟩,⟨0x45a248aaab6faa503f889,225318062,(Aster71.Swell.pairs18 25 7192 79494663 941158 7192 0 2 1453946 0xef43112c5295ad588c4c1f26730411851404339de6496f2be8228a0ece72df57456572d79c06c4079bbb2ad894770aed529e4a7f4f29f0727d788ce3108da0)⟩⟩,
 ⟨747827,300232,3156699,⟨674844,8911,2456531,0x20a34d05b2ca9806a13⟩,⟨0x7f3abb2d1718ca8100844,260751671,(Aster71.Swell.mesh18 112587 4 1 94424162 13061234 [6120586,3777777,2275794,1409852,2518177])⟩⟩,
 ⟨897117,363175,3788266,⟨811119,10504,2527238,0x4596fac5d2dd096cb75⟩,⟨0x1088f58c50a4ff7a4ca698,315794621,(Aster71.Swell.mesh18 85119 5 1 109602960 4099152 [2696508,2278980,1842228,1447211,1123436,868098,674029,527702,416505,334887,1406793,478694,15335])⟩⟩,
 ⟨872821,356187,3622672,⟨794384,10299,2597946,0x402a051989a18df15e7⟩,⟨0xf70884928efb3b1aa8016,309084234,(Aster71.Swell.mesh18 66785 2 1 110141847 15743609 [7276204,4440283,2651379,1632785,3424252])⟩⟩,
 ⟨624389,258547,2567121,⟨572608,7460,2668654,0x1185ec6c137614c2ea7⟩,⟨0x435d1c6ac687f100bff8a,223933264,(Aster71.Swell.mesh18 96955 4 1 78956089 11561766 [5289542,3199397,1898286,1164647,2426381])⟩⟩,
 ⟨960866,401553,3863714,⟨882590,11279,2739362,0x65586f0bb05b6deac9a⟩,⟨0x188d674d89bc4b6f3f661f,347616516,(Aster71.Swell.mesh18 50194 1 1 125683554 30249937 [10602676,5254457,4940427])⟩⟩,
 ⟨803824,341251,3162810,⟨744077,9560,2810069,0x33e238e3528e9f99216⟩,⟨0xcec6fda08f84015bdddd4,294604690,[(63984,116501480),(127969,166117536),(191953,226183015)]⟩⟩,
 ⟨724417,311637,2811491,⟨671780,8481,2880777,0x2396bfe78fd9bc8aaa7⟩,⟨0x8dade9bb2813aa99318b0,269013007,[(58431,105339211),(116863,150979362),(175295,206526867)]⟩⟩,
 ⟨909845,397333,3385174,⟨850180,10784,2951485,0x5c7182784db100a3d9b⟩,⟨0x17a0a1e508bd5e8d9d147a,341642926,[(99333,149142741),(198666,237130581)]⟩⟩,
 ⟨707509,313396,2573588,⟨666164,8486,3022193,0x233b87023a856f08c59⟩,⟨0x9984e12bb8a01a9246f49,268816063,[(117523,149532894)]⟩⟩,
 ⟨610684,274570,2126994,⟨575849,7208,3092900,0x1467f0dd9e770fa87f3⟩,⟨0x58bde277b4bf15fd14395,235058460,[(102963,129859005)]⟩⟩,
 ⟨752991,349191,2942773,⟨721234,9113,3234315,0x33863a930ce585d69b9⟩,⟨0xc4dbff2c9a2e4772ff52b,300535881,(Aster71.Swell.mesh18 163683 5 1 97942494 16885423 [7161697,4075987,2316163,2626032,1941479])⟩⟩,
 ⟨716040,349297,2526136,⟨693757,8720,3375730,0x2fec942320f4196cbe5⟩,⟨0xc79f10bf450806a9d34a8,298372722,[(87324,125404302),(174648,204991200)]⟩⟩]
private theorem nt7y:
  Angular18.ready 12 5 17 9 95076833314 3375730 ⟨9,30,8,1,2,88222⟩ (132024*17) npf6=true:=by
 decide+kernel
theorem nDw5:Angular18.Screened 17 9 95400000000000000 3375730 9 5 12 30 8:=by
 refine⟨95294550838238111,by decide+kernel,⟨9,30,8,1,2,88222⟩,⟨?_,95076833314,?_,Angular18.ready_sound nt7y⟩,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,319,5389963,131200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
namespace Receipts
open Reach18
theorem no70:High 17 9 95400000000000000 3375730:=by
 refine⟨by decide,by decide+kernel,[⟨3725,2020,3646,46,3379233,0xbdb05cd64c0⟩,⟨3584,1918,3505,44,3404746,0x9e58ebe4c0c⟩,⟨3508,1958,3460,44,3465212,0x9fd2d1e83ab⟩,⟨3151,1825,3137,40,3572930,7833911963293⟩,⟨2933,1741,2951,37,3778455,6370752190570⟩,⟨2660,1688,2721,33,4136720,5207590862718⟩,⟨1455,991,1515,17,4635670,582530497380⟩],?_⟩
 decide+kernel
private def nAO8:List Window18:=[⟨496884,201243,1511748,⟨452230,6024,2527238,0x68f56e8bf1e59740d4⟩,⟨0x14a7e055e539060d9d09c,179946323,(Aster71.Swell.mesh18 67081 4 2 73316794 6017146 [3359213,2432124,1674287,1142402,1028084,2172846])⟩⟩,⟨867510,360340,2588499,⟨795920,10388,2668654,0x41b4e9bb5bc12c032ca⟩,⟨0xccac1c02f4a59bc6fd730,321675973,(Aster71.Swell.mesh18 90085 3 2 128009839 11049454 [6082742,4343040,2955526,1997173,2824031,2673255])⟩⟩,⟨746095,316193,2243305,⟨690473,8863,2810069,0x265fbba45a0dab66633⟩,⟨0x7690f418962b995ac78c2,282525445,(Aster71.Swell.mesh18 131747 5 2 111326466 9782134 [5358199,3807314,2580602,1735781,3210657,1537570])⟩⟩,⟨1120497,488086,3356544,⟨1046651,13259,2951485,0xd38ba73ed83aca49890⟩,⟨0x289e497b60ca7d4bc9d9eb,435713658,(Aster71.Swell.mesh18 244043 6 2 168633109 15385915 [8334739,5862773,3934985,2629750,6009268,1089532])⟩⟩,⟨701914,315138,2025502,⟨665945,8516,3092900,0x23878d8c4347f198b7f⟩,⟨0x6bbbefdc40aed0999144a,279311686,(Aster71.Swell.mesh18 52523 2 2 104990977 10297632 [5457088,3761549,2478213,1635158,3544836,788764])⟩⟩,⟨614975,287231,1666145,⟨589634,7475,3234315,0x17439d15a3261181b2f⟩,⟨0x45d249fbb09db376c0e8e,252760643,(Aster71.Swell.mesh18 382975 8 1 90687059 9891473 [5064484,3380495,2168555,1401446,3515370,98694])⟩⟩,⟨1360013,658700,3383886,⟨1316407,16496,3375730,0x2667d0eb5c8a8483d782⟩,⟨0x71802be0a037d1762f3f11,575032415,(Aster71.Swell.mesh18 164675 3 2 195587019 24066569 [11802218,7578452,4711840,4033738,6272597,129836])⟩⟩]
private theorem nsL9:
  ready18 17 9 95176282476 6000000000000 3375730 ⟨9,32,13,2,2,88148⟩ (132024*17) nAO8=true:=by rw[← Aster71.Swell.readyQ18_eq];decide +kernel
theorem nh3v:Strong 17 9 95400000000000000 3375730:=by
 refine⟨⟨9,32,13,2,2,88148⟩,6000000000000,⟨?_,95176282476,?_,naa2 nsL9⟩,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,209,3538027,213200,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
private def nA07:List Window18:=[⟨637403,256116,3999360,⟨579447,7681,2527238,0x117c4645aaecfcdee1c⟩,⟨0x3ef3931e241d8c559e480,283063056,(Aster71.Swell.pairs18 61 4065 68866405 310647 4065 0 2 552666 0x303ac125e36aee7a10c4d5bf84294fe6c9ed7d1eda39866ecbb583f58eced19959a47a334a13c9881541c1623149ff8aaef7e10334d2944b13acbb910319fd1bc41e934a1f2f45e0764d05957540ccb2ce72b205eed2d39f2b9b4d80773fa8e79dd7893409b940ebf2a762b312a6f064b0ba18d45c4590b3d660477ce3e7bf31b333a864e37f06c8ea09a17a23b021d67a)⟩⟩,⟨465696,191490,2988910,⟨426650,5536,2668654,0x558c6d2abafc4a0d1d⟩,⟨0x13807fa37d240a5e63395,211587863,(Aster71.Swell.pairs18 25 7092 51632521 1496228 7092 0 2 2047194 0x541051084a3faa50ad9ac34db1fd8e39391a0438dcac33445cb1d5e31916254b608564d256bee2846a7903148aba4f144efd747e1b4ee617791593e2e042e24bc0)⟩⟩,⟨606582,255581,3930977,⟨560901,7177,2810069,0x1091de29189d1af4a32⟩,⟨0x3b60919ccc0db0172dbf6,282226899,(Aster71.Swell.pairs18 61 4056 67651581 316636 4056 0 2 559628 0x6318ac31bd3ab059a7cbace60d7373c43a551ad1bf899053f549794d29fe0f299d249c7fa5f20d29d52c84e19363b1fc2536234bed3df2d402205ed56d7981570c197fc7c73e831bb310846d5237c3392473417d2080466a969b8388b4d8b4d09935f903be120a39a5475d4f983aa13e294f57614674edd7476800dd2452a140a4818887078433e544126e2c5e24bf0c55)⟩⟩,⟨503191,217722,3272979,⟨469588,5928,2951485,0x87c9c3d58ff43f59fc⟩,⟨0x1e2f6aed126c4f754ac82,240216587,(Aster71.Swell.pairs18 124 1727 56674860 45548 1727 0 2 123268 0x6ba154547dcdd4e5cec07dcc837115944da69446d4c0c8708137bd3a372fa4a713c2ba7817de9022f1ca6a15b5f28aa32fc31afb872d7a116df782afc408acb8012d8b061e4f326e8a7dd40cf29035f4527bb7e34a3a6c8cb70d60bedcba5939ee36caf7f622c1a7864069142cdd9f0c3334f940891c3b07a0f92c1698e3747b8d7b97f8f26eb1d3d795230ea825f18fa5154f45bf11b56f706f329389e5425d186b19467f89244561c1b1ef07db3ad764716b24ff8adbae5ff5e8e4ebbd9da98777d9c4174fdcb8d9077ce5b7aaa3c9e3d3b8683bc72504f5c149a5f3d68406bad1142a3ed0d7f91ff02d67ea73350be31c443e03c130654e5793f7764e16927c130766f9d)⟩⟩,⟨606183,269911,3850529,⟨574424,7315,3092900,0x136e186827448960302⟩,⟨0x464e199541f6515176883,297326999,(Aster71.Swell.pairs18 25 9996 68712935 2245995 9996 0 2 3017312 0x11eb7df62f4da7d9c245543cf3d9f1104c7eba5355a333e352ab3218b34597c344629cc94d9a92fa09cfb6489bbc38117555e216e9e916c1e60d6e382aff21bcce71a1)⟩⟩,⟨578342,267188,3510738,⟨553651,6983,3234315,0x11ca7bb0b3b0cfbe39b⟩,⟨0x441c644072f6c245ad37a,293670100,(Aster71.Swell.mesh18 59375 2 1 71162061 18571292 [6148033,2940659,1499720,841819,510022,332568])⟩⟩,⟨644084,306702,3689569,⟨621992,7737,3375730,0x1dd727864931b07246f⟩,⟨0x71dd8d9eccad1bbdf815b,336387438,(Aster71.Swell.mesh18 34078 1 1 78539227 22023561 [6910554,3197925,1603896,890265,538195,348002])⟩⟩]
private theorem ns0E:
  ready18 17 9 95182282476 0 3375730 ⟨6,16,7,1,1,88138⟩ (132024*17) nA07=true:=by rw[← Aster71.Swell.readyQ18_eq];decide +kernel
theorem nh6g:Linear 17 9 95400000000000000 3375730 6 1:=by
 refine⟨⟨6,16,7,1,1,88138⟩,⟨?_,95182282476,?_,naa2 ns0E⟩,?_⟩
 · refine⟨by decide,by decide,by decide,by decide,194,3285311,114800,?_⟩
   constructor<;>decide+kernel
 · constructor<;>decide+kernel
 · decide+kernel
end Receipts
open Receipts
theorem nh08:Bound18 17 9 95400:=
 trim_bound_plain no70 nh3v nh6g (by decide) (by decide)
  (by decide) (by decide) (fun _=>large) ⟨nB0A,(fun _=>nDw5)⟩
end Aster71.Swell.Flux18
end
