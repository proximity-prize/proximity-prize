import ProximityPrize.SubmissionLower.Sky056
import ProximityPrize.SubmissionLower.LinesPhysical7112
import ProximityPrize.SubmissionLower.Sky096
import ProximityPrize.SubmissionLower.CropPole
import ProximityPrize.SubmissionLower.North050
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasConcave71 -/
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:Iris71.Layers μ}
variable{v₀ b₀ x₀:ℚ}
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
omit [Infinite F] in
theorem LayerData.after(p:LayerData e lim D n R d)(he:0<v₀)
  (hl:j+1≤n)(h:ratio d (j+1)<v₀*ratio d j):
  ∀k,j≤k→k+1≤n→ ratio d (k+1)<v₀*ratio d k:=by
 intro k hk
 induction k,hk using Nat.le_induction with
 | base=>exact fun _=>h
 | succ k hk ih=>
  intro hk'
  have h₁:0<ratio d k:=div_pos (Nat.cast_pos.mpr (p.stage.positive _ (by omega)))
   (Nat.cast_pos.mpr (p.stage.positive 0 (Nat.zero_le _)))
  have h₂:0<ratio d (k+1):=div_pos (Nat.cast_pos.mpr (p.stage.positive _ (by omega)))
   (Nat.cast_pos.mpr (p.stage.positive 0 (Nat.zero_le _)))
  apply lt_of_mul_lt_mul_left _ h₁.le
  exact lt_of_le_of_lt (p.hodge k hk') (by
   linarith only[mul_lt_mul_of_pos_right (ih (by omega)) h₂])
omit [Infinite F] in
theorem LayerData.interpolate(p:LayerData e lim D n R d)(he:0≤v₀)(hv:v₀^n≤R)
  (i:ℕ)(hi:i≤n):v₀^i≤ratio d i:=by
 induction i with
 | zero=>rw[pow_zero,p.unit]
 | succ j ih=>
  by_contra! hc
  have he':0<v₀:=by
   rcases he.eq_or_lt with h|h
   · rw[←h,zero_pow (by omega:j+1≠0)] at hc
     exact False.elim (hc.not_ge (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
   exact h
  have hj:=ih (by omega)
  have ht:=p.after he' hi (lt_of_lt_of_le hc (by rw[pow_succ'];gcongr))
  have h:∀l,j+1≤l→l≤n→ ratio d l<v₀^l:=by
   intro l hl
   induction l,hl using Nat.le_induction with
   | base=>exact fun _=>hc
   | succ l hl ih=>
    intro hn
    rw[pow_succ']
    exact(ht l (by omega) hn).trans (mul_lt_mul_of_pos_left (ih (by omega)) he')
  exact(h n hi le_rfl).not_ge (hv.trans p.bound)
def dropScale(y:ℚ)(j:ℕ):=y^(4-j)
theorem Factors.drop(hy:0≤x):Factors 5 (dropScale x) (dropScale x):=
 ⟨by simp[dropScale],fun _ _=>pow_nonneg hy _,fun _ _=>pow_nonneg hy _⟩
theorem Balance.drop(ha:x₀<a)(hb:x₀≤b₀)
  (hq:∀j<5,l≤j→j<4→y (j+1)≤b₀):
  Balance 5 a x₀ y l (dropScale ((b₀-x₀)/(a-x₀))) (dropScale ((b₀-x₀)/(a-x₀))):=by
 refine⟨ha,?_,fun _ _ _ _=>le_rfl⟩
 intro j hj hl
 rcases (show j≤4 by omega).eq_or_lt with hh|hh
 · subst j
   simp[dropScale]
 rw[dropScale,dropScale,show 4-j=4-(j+1)+1 by omega,pow_succ,mul_assoc,
  div_mul_cancel₀ _ (sub_pos.mpr ha).ne']
 exact mul_le_mul_of_nonneg_left (sub_le_sub ((min_le_right _ _).trans (hq j hj hl hh)) le_rfl)
  (pow_nonneg (div_nonneg (sub_nonneg.mpr hb) (sub_pos.mpr ha).le) _)
end

/- AtlasLeak71 -/
section
def shortSeries(s:ℚ):=1+s+s^2+s^3+s^4
theorem shortSeries_bound(hx:0≤x)(hu:x≤1)
  (hv:0≤v₀)(hw:v₀≤1):
  (1-x*v₀)*((1-v₀)*shortSeries (x*v₀))≤1-v₀:=by
 rw[mul_left_comm]
 apply mul_le_of_le_one_right (sub_nonneg.mpr hw)
 rw[shortSeries,show(1-x*v₀)*(1+x*v₀+(x*v₀)^2+(x*v₀)^3+(x*v₀)^4)=1-(x*v₀)^5 by ring]
 exact sub_le_self _ (by positivity)
omit [Infinite F] in
theorem LayerData.leak(p:LayerData e lim D 5 R d)(hx:0≤x)(hu:x≤1)
  (hv:0≤v₀)(hw:v₀≤1)(hr:v₀^5≤R):
  (1-x*v₀)*stream (dropScale x) 5 (ratio d)≤1-v₀:=by
 have h:=p.interpolate hv hr
 have h₀:=sub_nonneg.mpr hu
 apply le_trans _ (shortSeries_bound hx hu hv hw)
 apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ((mul_le_of_le_one_right hx hw).trans hu))
 norm_num[stream,dropScale,shortSeries,p.unit]
 have h₁:=h 1 Dp
 have h₂:=h 2 Dp
 have h₃:=h 3 Dp
 have h₄:=h 4 Dp
 have h₅:=h 5 Dp
 linarith only[mul_le_mul_of_nonneg_left h₁ h₀,
  mul_le_mul_of_nonneg_left h₂ (show 0≤x*(1-x) by positivity),
  mul_le_mul_of_nonneg_left h₃ (show 0≤x^2*(1-x) by positivity),
  mul_le_mul_of_nonneg_left h₄ (show 0≤x^3*(1-x) by positivity),
  mul_le_mul_of_nonneg_left h₅ (show 0≤x^4 by positivity)]
theorem leak_layer(H:Clocked N π D Λ)(ht:t≤N.T)
  (p:LayerData e lim (liftSystem F π (N.V t)) 5 R d)
  (he:(t:ℚ)/Λ=a)(hD:D=paddedBox e F lim)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀i∈U,Site N π D Λ (spaceMass 5 lim) 5 (L i) x₀ (q i) (k i) (low i))
  (hd:∀i∈U, ∀j<5,k i≤j→x₀≤low i (j+1))
  (hy:∀i∈U,low i 5≤a)
  (hq:∀i∈U, ∀j<5,k i≤j→j<4→low i (j+1)≤b₀)
  (ha:x₀≤b₀)(hb:b₀<a)
  (hv:0≤v₀)(hw:v₀≤1)(hr:v₀^5≤R):
  (1-(b₀-x₀)/(a-x₀)*v₀)*(∑i∈U,rise a x₀ (low i) (q i) (k i) 5)≤1-v₀:=by
 subst D
 have hp:=sub_pos.mpr (ha.trans_lt hb)
 have hu:=div_nonneg (sub_nonneg.mpr ha) hp.le
 have hl:(b₀-x₀)/(a-x₀)≤1:=(div_le_one hp).mpr (sub_le_sub hb.le le_rfl)
 have heq:d 0=spaceMass 5 lim:=p.volume
 have hc:=H.sum (z:=fun _=>x₀) (q:=q) (k:=k) (low:=low) ht p.stage he hn
  (by rw[heq];exact hh) hd hy (Factors.drop hu)
  (fun i hi=>Balance.drop (ha.trans_lt hb) ha (hq i hi))
 exact(mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl))).trans (p.leak hu hl hv hw hr)
end
end Atlas71.Multi
end

/- AtlasFifth71 -/
noncomputable section
namespace Atlas71.Multi
open Finset Iris71 Iris71.Certificate
open scoped Classical
variable{μ z x:ℚ}{rows:Layers μ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
def lowerFifth:ℕ→ℕ:=entry 14 0x9c3a70c9c2a7089c1a7049c0a7009bfa6fc9bea6f89bda6f49bca6f09bba6ec9baa6e89b9a6e49b8a6e09b7a6dc9b6a6d89b5a6d49b4a6d09b3a6cc9b2a6c89b1a6c49b0a6c09afa6bc9aea6b89ada6b49aca6b09aba6ac9aaa6a89a9a6a49a8a6a09a7a69c9a6a6979a566939a4668f9a3668b9a266879a166839a0667f99f667b99e667699d267299c266e99b266a99a26669992662997e65d996e659995e655994e651993e64d992a648991a644990a64098fa63c98e663798d663398c662f98b662a98a26269892622988261e986e619985e615984e611983a60c982a608981a60498065ff97f65fb97e65f797d25f297c25ee97b25e9979e5e5978e5e1977a5dc976a5d897565d397465cf97365ca97225c697125c196fe5bd96ee5b896da5b496ca5af96b65ab96a65a696925a2968259d966e599965e594964a590963658b96265879612582960257d95ee57995da57495ca56f95b656b95a65669592562957e55d956e558955a554954654f953654a9522545950e54194fa53c94ea53794d653394c252e94ae529949e524948a51f947651b9462516944e511943e50c942a507941650394024fe93ee4f993da4f493ca4ef93b64ea93a24e5938e4e0937a4db93664d793524d2933e4cd932a4c893164c393024be92ee4b992da4b492c64af92b24aa929e4a5928a4a0927649b9262495924e490923a48b9226486921248191fa47c91e647791d247291be46c91aa4679196462918245d916a4589156452914244d912e4489116443910243e90ee43890da43390c242e90ae428909a423908241e906e418905a413904240e902e408901640390023fd8fee3f88fd63f28fc23ed8faa3e88f963e28f7e3dd8f6a3d78f523d28f3e3cc8f263c78f123c18efa3bb8ee63b68ece3b08eb63ab8ea23a58e8a39f8e7239a8e5e3948e4638e8e2e3898e1a3838e0237d8dea3778dd63728dbe36c8da63668d8e3608d7635b8d623558d4a34f8d323498d1a3438d0233d8cea3378cd23318cba32b8ca63268c8e3208c7631a8c5e3148c4630e8c2e3088c163018bfa2fb8be22f58bca2ef8bb22e98b9a2e38b822dd8b6a2d78b522d18b362ca8b1e2c48b062be8aee2b88ad22b18aba2ab8aa22a58a8a29e8a6e2988a562928a3e28b8a222858a0a27f89ee27889d627289ba26b89a2265898625e896e2588952251893a24b891e244890623d88ea23788ce23088b6229889a223887e21c8866215884a20f882e208881220187fa1fa87de1f387c21ed87a61e6878a1df876e1d887521d187361ca871a1c386fe1bc86e21b586c61ae86aa1a7868e1a086721998656191863a18a861e18385fe17c85e217585c616d85aa166858a15f856e15785521508532149851614184f613a84da13284ba12b849e123847e11c8462114844210c842610584060fd83e60f583ca0ee83aa0e6838a0de836a0d6834a0cf832e0c7830e0bf82ee0b782ce0af82ae0a7828e09f826e097824e08f822e087820e07f81ea07681ca06e81aa066818a05e8166055814604d8126045810203c80e203480c202b809e023807e01a805a012803600980160007ff1ff87fcdfef7fadfe67f89fdd7f65fd57f41fcc7f1dfc37ef9fba7ed5fb17eb1fa87e8df9f7e69f967e45f8c7e21f837dfdf7a7dd5f717db1f677d8df5e7d65f557d41f4b7d19f427cf5f387ccdf2f7ca9f257c81f1b7c59f117c35f087c0defe7be5ef47bbdeea7b95ee07b6ded67b45ecc7b1dec27af5eb87acdead7aa1ea37a79e997a51e8e7a25e8479fde7979d1e6f79a5e64797de597951e4f7925e4478f9e3978d1e2e78a5e237879e18784de0d781de0277f1df777c5deb7799de07769dd4773ddc9770ddbd76dddb276b1da67681d9a7651d8e7621d8275f1d7675c1d6a7591d5e7561d527531d4574fdd3974cdd2c7499d207465d137435d067401cf973cdced7399cdf7365cd27331cc572f9cb872c5caa7291c9d7259c8f7221c8271edc7471b5c66717dc587145c4a710dc3b70d1c2d7099c1f705dc107025c016fe9bf26fadbe36f71bd46f35bc56ef5bb66eb9ba66e79b976e3db876dfdb776dbdb676d7db576d39b466cf9b366cb5b256c75b146c31b036bedaf26ba9ae16b61acf6b19abe6ad5aac6a8da9a6a45a8769f9a7569b1a626965a4f6919a3c68cda29687da166831a0267e19ee67919da673d9c566ed9b0669999b664598665ed970659995b654194464e592e648d917643190063d18e963758d163158b962b18a0625188761ed86e6185854611d83a60b581f60498045fdd7e95f6d7cd5ef97b05e897935e117755d997575d1d7385ca17185c216f85b9d6d75b196b55a916925a0566f597564b58e162558495ff57ad5d857115af566958555c155a551152e545d50053a14d052e149f521946c5145436506d3ff4f893c44e993884da13474c993044b812bc4a5d270492121f47d11c7466116844d5100432108e413d00d3f18f7a3c9cecd39a4df935e4ce230a8b37270c000
def rootFifth(j:ℕ):=(lowerFifth j:ℚ)/10000
theorem lower_ok:allN 1024 (fun j=>decide
  (lowerFifth j^5*1024≤10000^5*j∧lowerFifth j≤10000))=true:=by decide+kernel
theorem lower_sum:8526957≤ sumN 1024 lowerFifth:=by decide+kernel
theorem root_lower(j:ℕ)(hj:j<1024):(rootFifth j)^5≤ strip 1024 j∧rootFifth j≤1:=by
 have h:=of_decide_eq_true (allN_eq.mp lower_ok _ hj)
 rw[rootFifth,div_pow,strip]
 constructor
 · rw[div_le_div_iff₀ (by norm_num) (by norm_num),mul_comm (j:ℚ)]
   exact_mod_cast h.1
 rw[div_le_one (by norm_num)]
 exact_mod_cast h.2
theorem add_divs(f:ℕ→ℚ)(x:ℚ):
  (∑j∈range 1024,f j/x)=(∑j∈range 1024,f j)/x:=by
 simp only[div_eq_mul_inv,sum_mul]
theorem root_total: ∑j∈range 1024,(1-rootFifth j)≤1024*(1673/10000:ℚ):=by
 have hh:(8526957:ℚ)≤ ∑j∈range 1024,(lowerFifth j:ℚ):=by
  have h:=lower_sum
  rw[sumN_eq] at h
  exact_mod_cast h
 simp only[sum_sub_distrib,rootFifth,add_divs,sum_const,card_range,nsmul_eq_mul]
 push_cast
 linarith only[hh]
theorem fifth_integral{y:ℚ}(hz:0≤z)(hx:0≤x)(hy:0≤y)
  (h:∀i<rows.n,z<rows.level i→ ∀v:ℚ,0≤v→v≤1→v^5<rows.R i →
   (rows.level i-z)*x≤(1-v)*y):(μ-z)*x≤1673/10000*y:=by
 rcases hx.eq_or_lt with h₀|h₀
 · rw[←h₀,mul_zero];positivity
 let width:=fun j=>z+(1-rootFifth j)*y/x
 have hh:∀j<1024,rows.Width (strip 1024 j) (width j):=by
  intro j hj
  have hv:=root_lower j hj
  have hp:=div_nonneg (mul_nonneg (sub_nonneg.mpr hv.2) hy) hx
  refine⟨add_nonneg hz hp,?_⟩
  intro i hi hR
  rcases le_or_gt (rows.level i) z with he|he
  · exact he.trans (le_add_of_nonneg_right hp)
  exact sub_le_iff_le_add'.mp ((le_div_iff₀ h₀).mpr (h i hi he _ (by unfold rootFifth;positivity)
   hv.2 (hv.1.trans_lt hR)))
 have he:=rows.integrate (by decide:0<1024) hh
 simp only[width,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,add_divs] at he
 push_cast at he
 have hh':=(le_div_iff₀ h₀).mp (sub_le_iff_le_add'.mpr he)
 rw[←sum_mul] at hh'
 linarith only[hh',mul_le_mul_of_nonneg_right root_total hy]
end Atlas71.Multi
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

/- AtlasFifthTotal71 -/
section
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:Iris71.Layers μ}
variable{v₀ b₀ x₀:ℚ}
variable{y₀:ι→ℚ→ℕ→ℚ}
theorem Focus.fifth(h:Focus N π e lim Λ 5 rows)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀a>b₀, ∀i∈U,Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
   (L i) x₀ (q i) (k i) (y₀ i a))
  (hd:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→x₀≤y₀ i a (j+1))
  (hy:∀a>b₀, ∀i∈U,y₀ i a 5≤a)
  (hq:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→j<4→y₀ i a (j+1)≤b₀)
  (ha:x₀≤b₀)(hb:0≤b₀)
  (ho:∀i∈U,0≤ℓ i)
  (hg:∀a>b₀, ∀i∈U,(a-x₀)*ℓ i≤rise a x₀ (y₀ i a) (q i) (k i) 5):
  (μ-b₀) * ∑i∈U,ℓ i≤1673/10000*max 0 (1-(b₀-x₀)*∑i∈U,ℓ i):=by
 apply fifth_integral (rows:=rows) hb (sum_nonneg ho) (le_max_left _ _)
 intro i hi h₀ v hv hw hr
 obtain⟨t,d,ht,he,hs⟩:=h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
 have hp:=leak_layer h.clock ht hs he rfl hn (hh _ h₀) (hd _ h₀) (hy _ h₀)
  (hq _ h₀) ha h₀ hv hw hr.le
 have h₁:=sub_pos.mpr (ha.trans_lt h₀)
 have hq₀:=div_nonneg (sub_nonneg.mpr ha) h₁.le
 have hq₁:=(div_le_one h₁).mpr (sub_le_sub h₀.le (le_refl x₀))
 have h₂:=sub_nonneg.mpr ((mul_le_of_le_one_right hq₀ hw).trans hq₁)
 have hc:=(mul_le_mul_of_nonneg_left (sum_le_sum (hg _ h₀)) h₂).trans hp
 rw[←mul_sum,←mul_assoc] at hc
 have heq:(1-(b₀-x₀)/(rows.level i-x₀)*v)*(rows.level i-x₀) =
   rows.level i-x₀-(b₀-x₀)*v:=by
  rw[sub_mul,one_mul,mul_right_comm,div_mul_cancel₀ _ h₁.ne']
 rw[heq] at hc
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.mpr hw))
 linarith only[hc]
end Atlas71.Multi
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
section
variable{b₁ m:ℕ}
local notation "whole" => AlgHom.id Ω R

/- AtlasLate71 -/
section
def house:ℚ:=20*Dual.A*Dual.B*Dual.V
def area5(P:Ideal R)(d:ℕ):=deg P wideBox/88024^d
def normal5(b₁ G C d:ℕ):=C^b₁*G^(5-d-b₁)
def fiveCost(b₁:ℕ)(E:ℚ)(P:Ideal R)(d:ℕ):=
 area5 P d/(house*E^(5-d-b₁))
theorem house_pos:0<house:=by norm_num[house,Dual.A,Dual.B,Dual.V]
theorem area5_nn(P:Ideal R)(d:ℕ):0≤area5 P d:=
 div_nonneg (deg_nonneg (padded_good ..) _) (by positivity)
theorem fiveCost_nn(he:0<E):0≤fiveCost b₁ E P d:=
 div_nonneg (area5_nn ..) (mul_pos house_pos (pow_pos he _)).le
theorem house_eq:(spaceMass 5 limits:ℚ)=house*88024^5:=by
 norm_num[spaceMass,Nat.factorial,Fin.prod_univ_two,house,Dual.A,Dual.B,Dual.V,limits]
theorem five_mass(hs:ScaleEq G C E)(hd:d+b₁≤5):
  fiveCost b₁ E P d*(spaceMass 5 limits:ℚ)/(unitC C)^(5-d)*normal5 b₁ G C d =
   deg P wideBox:=by
 rw[fiveCost,area5,normal5,house_eq,Atlas71.Physical.factor]
 push_cast
 rw[hs.ratio,mul_pow,mul_pow]
 have hc:=hs.pos
 have he:=hs.large
 have hm:=house_pos
 have he₁:(C:ℚ)^(5-d)=C^b₁*C^(5-d-b₁):=
  by rw[←pow_add,show b₁+(5-d-b₁)=5-d by omega]
 have he₂:(88024:ℚ)^5=88024^d*88024^(5-d):=
  by rw[←pow_add,show d+(5-d)=5 by omega]
 rw[he₁,he₂]
 field_simp
def stair(τ a:ℚ):ℕ→ℚ
| 1=>lastAt
| 2=>start
| 3=>τ
| 4=>minCut
| _=>a
def markAt:ℕ→ℚ
| 0=>0
| 1=>lastAt
| _=>start
structure Late(N:Net Ω (Fin 5)) (C:ℕ) (P:Ideal R) (d:ℕ) (τ:ℚ):Prop where
 prime:P.IsPrime
 dimP:dim P=d
 lower:middle≤τ
 upper:τ≤ minCut
 top:age N C P≤ markAt d
 above:∀J:Ideal R,J.IsPrime→J<P→dim J<5→stair τ 0 (dim J)≤age N C J
theorem Late.site(hl:Late N C P d τ)(hs:ScaleEq G C E)(hd:d+b₁≤5)
  (hq:Nonempty (Probe N whole P 5 (normal5 b₁ G C d)))(a:ℚ):
  Site N whole wideBox (unitC C) (spaceMass 5 limits) 5 P (markAt d) (fiveCost b₁ E P d) d
   (stair τ a):=by
 refine⟨hl.dimP,fiveCost_nn hs.large,⟨_,hq,(five_mass hs hd).le⟩,hl.top,?_⟩
 intro J hj hJ hu
 have hv:=hl.above J hj hJ hu
 have hd':=dim_strict hj hJ hl.prime.ne_top
 have hv':1≤dim J:=by omega
 change stair τ a (dim J)≤age N C J
 have he:stair τ a (dim J)=stair τ 0 (dim J):=by interval_cases he:dim J<;>rfl
 rw[he];exact hv
theorem Late.raw(hl:Late N C P d τ)(q:Weigh N G C)(hd:d≤5):
  Nonempty (Probe N whole P 5 (normal5 0 G C d)):=by
 letI:=hl.prime.comap whole
 refine get_probe (u:=univ) (restriction_id ..) hl.prime q.valid (solves_all _ _) (fun i _=>q.high i)
  (by change dim P≤_;simp[hl.dimP,hd]) (r:=0) rfl (Fintype.card_fin _) ?_
 change normalProduct N.w univ*G^((univ:Finset (Fin 5)).card-dim P)≤_
 simp[normalProduct,hl.dimP,normal5]
theorem Late.both(hl:Late N C P d τ)(q:Weigh N G C)(hd:d≤3)
  (ht:TwoLight P):Nonempty (Probe N whole P 5 (normal5 2 G C d)):=by
 obtain⟨Q,_⟩:=q.two (restriction_id ..) hl.prime ht (hl.dimP.le.trans hd) (n:=5) (r:=0) rfl rfl
 change Probe N whole P 5 (C*C*G^(3-dim P)) at Q
 rw[normal5,pow_two,show 5-d-2=3-d by omega,←hl.dimP]
 exact⟨Q⟩
end

/- AtlasNormalFive71 -/
section
theorem scale_prod(q:Weigh N G C):normalProduct N.w ∅ = G^3*C*C:=by
 have h₀:N.w 0=G:=q.jet 0
 have h₁:N.w 1=G:=q.jet 1
 have h₂:N.w 2=G:=q.jet 2
 simp[normalProduct,Fin.prod_univ_succ,h₀,h₁,h₂,q.first,q.second]
 ring
theorem scale_one(q:Weigh N G C)(i:Fin 5):
  normalProduct N.w {i}≤normal5 1 G C 1:=by
 have he:=exp_erase N.w (show i∈({i}:Finset (Fin 5)) by simp)
 rw[erase_singleton,scale_prod q] at he
 apply le_of_mul_le_mul_right _ q.pos
 apply(Nat.mul_le_mul_left _ (q.low i)).trans
 rw[←he,normal5,show 5-1-1=3 by decide,pow_one]
 exact le_of_eq (by ring)
theorem Late.threeJets(hl:Late N C P 1 τ)(q:Weigh N G C):
  Nonempty (Probe N whole P 5 (normal5 1 G C 1)):=by
 let:=hl.prime.comap whole
 obtain⟨v,hv,hsize,_⟩:=Solves.complete p7000
  (solves_all (geomPoint (P.comap whole)) N.w) N.bound (fun i _=>q.high i)
  (by rw[ker_geomPoint];change dim P≤_;simp[hl.dimP])
 rw[ker_geomPoint] at hsize
 have hh:v.card=1:=hsize.trans hl.dimP
 obtain⟨i,he⟩:=card_eq_one.mp hh
 refine get_probe (restriction_id ..) hl.prime q.valid hv (fun i _=>q.high i) hsize.ge
  (r:=0) rfl (Fintype.card_fin _) ?_
 rw[hsize,Nat.sub_self,pow_zero,mul_one,he]
 exact scale_one q i
end

/- AtlasLadder71 -/
section
def width5(d:ℕ)(τ:ℚ):=
 match d with
 | 0=>lastAt*start*τ*minCut
 | 1=>(start-lastAt)*(τ-lastAt)*(minCut-lastAt)
 | _=>(τ-start)*(minCut-start)
theorem lastAt_pos:0<lastAt:=by norm_num[lastAt]
theorem last_lt:lastAt<start:=by norm_num[lastAt,start,Dual.val,Dual.unit,Certificate.rat]
theorem minCut_pos:0< minCut:=
 lastAt_pos.trans (last_lt.trans (start_lt.trans (middle_lt.trans stop_lt)))
theorem width5_pos(ht:middle≤τ)(d:ℕ):0<width5 d τ:=by
 have h₁:=lastAt_pos
 have h₂:=h₁.trans last_lt
 have h₃:=h₂.trans (start_lt.trans_le ht)
 have h₄:=minCut_pos
 have hv:=sub_pos.mpr last_lt
 have hw:=sub_pos.mpr (last_lt.trans (start_lt.trans_le ht))
 have hx:=sub_pos.mpr (last_lt.trans (start_lt.trans (middle_lt.trans stop_lt)))
 have hy:=sub_pos.mpr (start_lt.trans_le ht)
 have hz:=sub_pos.mpr (start_lt.trans (middle_lt.trans stop_lt))
 unfold width5;split<;>positivity
theorem mark_le(hd:d≤2):markAt d≤ minCut:=by
 have h₀:=minCut_pos.le
 have h₁:=(start_lt.trans (middle_lt.trans stop_lt)).le
 have h₂:=last_lt.le.trans h₁
 interval_cases d<;>assumption
theorem reach(hd:d≤2)(ht:middle≤τ)(ha:minCut<a)
  (j:ℕ)(hj:j<5)(hl:d≤j):markAt d≤ stair τ a (j+1):=by
 have h₀:=lastAt_pos.le
 have h₁:=last_lt.le
 have h₂:=start_lt.le.trans ht
 have h₃:=start_lt.le.trans (middle_lt.le.trans stop_lt.le)
 have h₄:=ha.le
 interval_cases d<;>interval_cases j<;>simp[markAt,stair]<;>linarith
theorem under(ht:τ≤ minCut)(j:ℕ)(hj:j<4):stair τ a (j+1)≤ minCut:=by
 have h₁:=(start_lt.trans (middle_lt.trans stop_lt)).le
 have h₂:=last_lt.le.trans h₁
 interval_cases j<;>first | exact ht | exact h₁ | exact h₂ | exact le_refl _
theorem stair_eq(hd:d≤2)(ht:τ≤ minCut)(ha:minCut<a)(x:ℚ):
  (a-markAt d)*(x*width5 d τ)=rise a (markAt d) (stair τ a) x d 5:=by
 have h₁:=(start_lt.trans (middle_lt.trans stop_lt)).le.trans ha.le
 have h₂:=last_lt.le.trans h₁
 interval_cases d <;>
  simp[width5,markAt,stair,rise,min_eq_right h₁,min_eq_right h₂,
   min_eq_right (ht.trans ha.le),min_eq_right ha.le]<;>ring
end

/- AtlasLateSum71 -/
section
theorem Survey.late_sum(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hd:d≤2)(hb:d+b₁≤5)(hn:Set.InjOn M U₀)
  (hl:∀i∈U₀,Late N C (M i) d (t i))
  (hp:∀i∈U₀,Nonempty (Probe N whole (M i) 5 (normal5 b₁ G C d))):
  (∑i∈U₀,area5 (M i) d*width5 d (t i))≤2310/1000*(house*E^(5-d-b₁)):=by
 have hh (i) (hi:i∈U₀):=mul_nonneg (fiveCost_nn (b₁:=b₁) (d:=d) (P:=M i) ss.scale.large)
  (width5_pos (hl i hi).lower d).le
 have hk:=ss.five.fifth (L:=M) (U:=U₀) (b₀:=minCut) (x₀:=markAt d)
  (q:=fun i=>fiveCost b₁ E (M i) d) (k:=fun _=>d) (y₀:=fun i=>stair (t i))
  (ℓ:=fun i=>fiveCost b₁ E (M i) d*width5 d (t i))
  (by
   intro i hi j hj h
   exact hn hi hj (prime_eq_of_dim (hl i hi).prime (hl j hj).prime.ne_top h
    (by rw[(hl i hi).dimP,(hl j hj).dimP])))
  (fun a _ i hi=>(hl i hi).site ss.scale hb (hp i hi) a)
  (fun _ ha i hi=>reach hd (hl i hi).lower ha)
  (fun _ _ _ _=>le_rfl)
  (fun _ _ i hi j _ _=>under (hl i hi).upper j)
  (mark_le hd) minCut_pos.le hh
  (fun _ ha i hi=>(stair_eq hd (hl i hi).upper ha _).le)
 have hu:=(mul_le_mul_of_nonneg_right (sub_le_sub sd.minimum (le_refl minCut))
  (sum_nonneg hh)).trans hk
 have hu':(∑i∈U₀,fiveCost b₁ E (M i) d*width5 d (t i))≤2310/1000:=by
  have he:val 12238600-minCut=6290140/100000000:=by
   norm_num[minCut,start,Dual.val,Dual.unit,Certificate.rat]
  have hx:5698460/100000000≤ minCut-markAt d:=by
   interval_cases d<;>norm_num[markAt,minCut,start,lastAt,Dual.val,Dual.unit,Certificate.rat]
  rw[he] at hu
  rcases max_choice (0:ℚ) (1-(minCut-markAt d)*∑i∈U₀,fiveCost b₁ E (M i) d*width5 d (t i)) with h|h <;>
   rw[h] at hu<;>linarith only[hu,mul_le_mul_of_nonneg_right hx (sum_nonneg hh)]
 simp only[fiveCost,div_mul_eq_mul_div,←sum_div] at hu'
 exact(div_le_iff₀ (mul_pos house_pos (pow_pos ss.scale.large _))).mp hu'
theorem Survey.late_flat(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hd:d≤2)(hb:d+b₁≤5)(hn:Set.InjOn M U₀)
  (hl:∀i∈U₀,Late N C (M i) d middle)
  (hp:∀i∈U₀,Nonempty (Probe N whole (M i) 5 (normal5 b₁ G C d))):
  (∑i∈U₀,area5 (M i) d)≤2310/1000*(house*Dual.E₁^(5-d-b₁))/width5 d middle:=by
 have h:=ss.late_sum (t:=fun _=>middle) sd hd hb hn hl hp
 rw[←sum_mul] at h
 apply(le_div_iff₀ (width5_pos le_rfl d)).mpr
 exact h.trans (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ss.scale.large.le sd.high _) house_pos.le)
  (by norm_num))
end

/- AtlasLabel71 -/
section
open Algebra
open MvPolynomial (aeval)
variable{v v':K}
def stamp(g:Decoders)(w v:K):Ideal R:=RingHom.ker (aeval (R:=Ω) (point g w v))
theorem stamp_prime(g:Decoders)(w v:K):(stamp g w v).IsPrime:=RingHom.ker_isPrime _
theorem stamp_dim(g:Decoders)(w v:K):dim (stamp g w v)=0:=by
 let φ:=(aeval (R:=Ω) (point g w v):R →ₐ[Ω] Ω)
 let J:=RingHom.ker φ
 let f:=Ideal.Quotient.liftₐ J φ (fun _ h=>h)
 have hg:Function.Injective f:=by
  apply(injective_iff_map_eq_zero f).mpr
  intro x hx
  obtain⟨a,rfl⟩:=Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
 have he:=trdeg_le_of_injective f hg
 rw[quotient_dimension (RingHom.ker_isPrime φ),show trdeg Ω Ω=0 from trdeg_eq_zero] at he
 exact Nat.eq_zero_of_le_zero (show dim J≤0 by exact_mod_cast he)
def shiftCoord(i:Fin 5)(x:Fin 5→Ω):=MvPolynomial.X i-MvPolynomial.C (x i)
theorem shiftCoord_in(x:Fin 5→Ω)(i:Fin 5):
  shiftCoord i x∈RingHom.ker (aeval (R:=Ω) x):=by
 simp[RingHom.mem_ker,shiftCoord]
theorem stamp_inj(g:Decoders)(w:K):Function.Injective (stamp g w):=by
 intro v v' he
 have hv:shiftCoord 3 (point g w v)∈stamp g w v':=by rw[←he];exact shiftCoord_in _ _
 apply seed_injective g w
 simp only[stamp,RingHom.mem_ker,shiftCoord,map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,
  Algebra.algebraMap_self_apply,sub_eq_zero] at hv
 exact hv.symm
theorem stamp_light(g:Decoders)(w v:K):TwoLight (stamp g w v):=by
 refine⟨_,shiftCoord_in (point g w v) 3,_,shiftCoord_in (point g w v) 4,?_⟩
 norm_num[stamp,shiftCoord,RingHom.mem_ker,MvPolynomial.pderiv_X_of_ne]
theorem wide_ge(hp:P.IsPrime):1≤deg P wideBox:=by
 have hh:0<deg P wideBox:=deg_positive hp.ne_top (padded_good ..) (padded_ample slots Ω limits)
 unfold deg mixed at hh ⊢
 have hcast:(0:ℤ)<symbol P (List.replicate (dim P) wideBox):=by exact_mod_cast hh
 exact_mod_cast (show(1:ℤ)≤ symbol P (List.replicate (dim P) wideBox) by omega)
theorem Survey.points(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hl:∀v∈Γ,Late N C (stamp g w₀ v) 0 middle):
  (Γ.card:ℚ)≤5802/1000*Census.scale:=by
 have hh:=ss.late_flat (M:=stamp g w₀) (d:=0) (b₁:=2) sd Dp Dp
  (stamp_inj g w₀).injOn hl (fun v hv=>(hl v hv).both ss.weights Dp (stamp_light ..))
 calc
  (Γ.card:ℚ)= ∑_∈Γ,(1:ℚ):=by simp
  _≤ ∑v∈Γ,area5 (stamp g w₀ v) 0:=sum_le_sum fun i _=>by simpa[area5] using wide_ge (stamp_prime g w₀ i)
  _≤_:=hh.trans (by norm_num[width5,house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,
   lastAt,middle,start,Dual.val,Dual.unit,Certificate.rat,Census.scale])
end

/- AtlasCurveFee71 -/
section
theorem Late.of_child(hp:Child P k)
  (ht:Later N C P k start (val p.gap) Dual.gap (τ-start))
  (sd:Schedule p c E)(hn:middle≤τ)(hm:τ≤ stopAt):
  Late N C P (k+1) τ:=by
 refine⟨hp.prime,hp.size,hn,hm.trans stop_lt.le,?_,?_⟩
 · have hh:=ht.1
   have hk:=hp.small
   interval_cases k
   · have he:baseTime start Dual.gap 0=markAt 1:=by
      norm_num[baseTime,start,Dual.gap,markAt,lastAt,Dual.val,Dual.unit,Certificate.rat]
     exact hh.trans he.le
   exact hh
 intro J hj hJ hd
 have hd':=dim_strict hj hJ hp.prime.ne_top
 rw[hp.size] at hd'
 have he:2≤dim J:=by omega
 interval_cases hj':dim J
 · exact ht.2.2.2 _ hj hJ hj'
 · apply le_trans _ (ht.2.2.1 _ hj hJ hj')
   change τ≤ start+(τ-start);linarith
 exact(add_le_add_right sd.first start).trans (ht.2.1 _ hj hJ hj')
theorem area5_line(hp:dim P=1):
  area5 P 1=lineH P+Dual.A*lineN P+Dual.B*lineR P:=by
 have h₀:ProperList ([]:List System):=by simp[ProperList]
 rw[area5,deg,hp,List.replicate_succ,List.replicate_zero,full_face,
  mixed_plus h₀ hp.le (jet_good.mul (S_good.pow _)) T_good,
  mixed_plus h₀ hp.le jet_good S_good]
 unfold lineH lineN lineR Dual.A Dual.B
 push_cast;ring
theorem curve_debit(hp:dim P=1)(hn:middle≤τ):
  curveLoss P τ≤600000000/(minCut-lastAt)*(area5 P 1*width5 1 τ):=by
 have h₁:0≤lineN P:=lineN_nn hp.le
 have h₂:0≤lineR P:=mixed_nonneg (l:=[T]) (by simpa[ProperList] using T_good) hp.le
 have he:=timeL_lo hn
 have hu:=mul_le_mul_of_nonneg_right he h₁
 have hv:=mul_le_mul_of_nonneg_right he h₂
 unfold curveLoss Census.error
 rw[area5_line hp]
 change _≤_*(_*((start-lastAt)*timeL τ*(minCut-lastAt)))
 norm_num[minCut,lastAt,start,Dual.val,Dual.unit,Certificate.rat,Dual.A,Dual.B] at *
 linarith only[hu,hv,h₁,h₂]
theorem Survey.line_total(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hn:Set.InjOn M U₀)
  (hl:∀i∈U₀,Late N C (M i) 1 (t i))
  (hp:∀i∈U₀,TwoLight (M i)):
  (∑i∈U₀,curveLoss (M i) (t i))≤2048/1000*Census.scale:=by
 have h:=ss.late_sum (d:=1) (b₁:=2) sd Dp Dp hn hl
  (fun i hi=>(hl i hi).both ss.weights Dp (hp i hi))
 have hh:=h.trans (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ss.scale.large.le sd.high _) house_pos.le)
  (by norm_num))
 apply(sum_le_sum (s:=U₀) (fun i hi=>curve_debit (hl i hi).dimP (hl i hi).lower)).trans
 rw[←mul_sum]
 have he:=last_lt.trans (start_lt.trans (middle_lt.trans stop_lt))
 exact(mul_le_mul_of_nonneg_left hh (div_nonneg (by norm_num) (sub_pos.mpr he).le)).trans
  (by norm_num[house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,lastAt,start,
    Dual.val,Dual.unit,Certificate.rat,Census.scale])
end

/- AtlasSurfaceFee71 -/
section
theorem surface_debit(he:0<E)(hl:E≤Dual.E₁)(hp:Surface P)(hn:middle≤τ):
  surfaceLoss P≤50000000000*secondPane.payment E Dual.gap (τ-start) P 1:=by
 change surfaceN P+800000*surfaceJ P≤50000000000*((τ-start)*
  ((surfaceJ P+Dual.A*surfaceN P)/(4*Dual.A*Dual.V*E)))
 rw[←mul_div_assoc,←mul_div_assoc]
 have h₀:=Dual.A_pos
 have h₁:=Dual.V_pos
 have h₂:=surfaceN_nn hp.size.le
 have h₃:=surfaceJ_nn hp.size.le
 apply(le_div_iff₀ (by positivity)).mpr
 apply le_trans (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left hl (show 0≤4*Dual.A*Dual.V by positivity)) (by positivity))
 apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (step_size hn)
  (add_nonneg h₃ (mul_nonneg h₀.le h₂))) (by norm_num))
 norm_num[Dual.A,Dual.V,Dual.E₁]
 linarith only[h₂,h₃]
theorem Survey.surface_total(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hn:Set.InjOn M U₀)(hp:∀i∈U₀,Surface (M i))
  (hl:∀i∈U₀,Later N C (M i) 1 start (val p.gap) Dual.gap (t i-start))
  (ho:∀i∈U₀,middle≤t i)(hm:∀i∈U₀,t i≤ stopAt):
  (∑i∈U₀,surfaceLoss (M i))≤3/1000*Census.scale:=by
 have h:=secondPane.pressure (d₀:=fun _=>1) (t:=fun i=>t i-start)
  (M:=M) (z:=start) (U₀:=U₀) ss.weights ss.scale ss.recipe.gap Dual.gap_pos.le ss.right
  (by
   intro i hi j hj he
   exact hn hi hj (prime_eq_of_dim (hp i hi).prime (hp j hj).prime.ne_top he
    (by rw[(hp i hi).size,(hp j hj).size])))
  (fun i hi=>Or.inr ⟨rfl,hp i hi⟩) hl
  (fun i hi=>le_trans (by norm_num) (step_size (ho i hi))) (fun i hi=>sd.upper (hm i hi))
 apply(sum_le_sum (s:=U₀) (fun i hi=>surface_debit ss.scale.large sd.high (hp i hi) (ho i hi))).trans
 rw[←mul_sum]
 exact(mul_le_mul_of_nonneg_left (sd.cap h) (by norm_num)).trans (by norm_num[Census.scale])
end
end
section
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}

/- AtlasGrove71 -/
section
def rankKid(J:Ideal R):=dim J-1
def sheetPart(I₀:Finset (Ideal R)):=I₀.filter fun J=>rankKid J=1
def curvePart(I₀:Finset (Ideal R)):=I₀.filter fun J=>rankKid J≠1
def kidPay(E τ:ℚ)(J:Ideal R):=
 firstPane.payment E Dual.gap (τ-start) J (rankKid J)
def kidLoss(τ:ℚ)(J:Ideal R):=
 if rankKid J=1 then surfaceLoss J else curveLoss J τ
def shOf(f:Ideal R→Finset K)(J:Ideal R):Sheet:=
 if q:dim J≤2 then surfaceSheet J q (f J).card else ⟨0,0,0,le_rfl,le_rfl,le_rfl⟩
def cvOf(f:Ideal R→Finset K)(τ:ℚ)(J:Ideal R):Curve:=
 if q:dim J≤1 then curveSheet J q τ (f J).card else ⟨0,0,le_rfl,le_rfl⟩
structure Terminals(N:Net Ω (Fin 5)) (C:ℕ) (p:Parameters)
  (g:Decoders)(w₀:K)(Γ:Finset K)(I₀:Finset (Ideal R))(f:Ideal R→Finset K)
  (t:Ideal R→ℚ):Prop where
 antichain:∀i∈I₀, ∀j∈I₀,i≤j→i=j
 child:∀i∈I₀,Child i (rankKid i)
 later:∀i∈I₀,Later N C i (rankKid i) start (val p.gap) Dual.gap (t i-start)
 high:∀i∈I₀,t i≤ stopAt
 low:∀i∈I₀,middle<t i
 samples:∀i∈I₀,On g w₀ i (f i)
 sub:∀i∈I₀,f i⊆Γ
variable{t₀:Ideal R→ℚ}
theorem Terminals.trim(q:Terminals N C p g w₀ Γ I₀ f t₀)(hs:J₀⊆I₀)
  {u:Ideal R→ℚ}(he:∀i∈J₀,t₀ i=u i):
  Terminals N C p g w₀ Γ J₀ f u:=by
 refine⟨fun i hi j hj=>q.antichain i (hs hi) j (hs hj),fun i hi=>q.child i (hs hi),?_,?_,?_,
  fun i hi=>q.samples i (hs hi),fun i hi=>q.sub i (hs hi)⟩
 · intro i hi;rw[←he i hi];exact q.later i (hs hi)
 · intro i hi;rw[←he i hi];exact q.high i (hs hi)
 intro i hi;rw[←he i hi];exact q.low i (hs hi)
theorem Terminals.top(q:Terminals N C p g w₀ Γ I₀ f t₀)(h:J∈sheetPart I₀):
  Surface J∧Later N C J 1 start (val p.gap) Dual.gap (t₀ J-start):=by
 obtain⟨hi,hh⟩:=mem_filter.mp h
 have ht:=q.later J hi
 have hc:=q.child J hi
 rw[hh] at hc ht
 exact⟨(hc.resolve_left (by omega)).2,ht⟩
theorem Terminals.bottom(q:Terminals N C p g w₀ Γ I₀ f t₀)(h:J∈curvePart I₀):
  Line J∧Later N C J 0 start (val p.gap) Dual.gap (t₀ J-start):=by
 obtain⟨hi,hh⟩:=mem_filter.mp h
 have ht:=q.later J hi
 have hc:=q.child J hi
 have he:=(hc.resolve_right (fun h=>hh h.1))
 rw[he.1] at ht
 exact⟨he.2,ht⟩
theorem Terminals.pay_nn(q:Terminals N C p g w₀ Γ I₀ f t₀)(he:0<E)(h:J∈I₀):
  0≤kidPay E (t₀ J) J:=
 firstPane.pay_nn he Dual.gap_pos.le (sub_nonneg.mpr (start_lt.trans (q.low J h)).le) (q.child J h)
theorem curveLoss_nn(hd:dim J=1)(hn:middle≤τ):0≤curveLoss J τ:=by
 have h₀:0≤timeL τ:=le_trans (by norm_num) (timeL_lo hn)
 have h₁:0≤lineR J:=mixed_nonneg (l:=[T]) (by simpa[ProperList] using T_good) hd.le
 have h₂:=lineN_nn hd.le
 have h₃:=lineH_nn hd.le
 unfold curveLoss Census.error
 positivity
theorem Terminals.loss_nn(q:Terminals N C p g w₀ Γ I₀ f t₀)(h:J∈I₀):
  0≤kidLoss (t₀ J) J:=by
 unfold kidLoss
 split
 next he=>exact surfaceLoss_nn (q.top (h:=mem_filter.mpr ⟨h,he⟩)).1.size.le
 next he=>exact curveLoss_nn (q.bottom (h:=mem_filter.mpr ⟨h,he⟩)).1.size (q.low J h).le
theorem Terminals.loss(q:Terminals N C p g w₀ Γ I₀ f t₀)
  (ss:Survey N G C E p tab)(sd:Schedule p c E):
  (∑i∈I₀,kidLoss (t₀ i) i)≤2051/1000*Census.scale:=by
 have hl:=ss.line_total (U₀:=curvePart I₀) (M:=id) (t:=t₀) sd Function.injective_id.injOn
  (fun i hi=>Late.of_child (k:=0) (.inl ⟨rfl,(q.bottom hi).1⟩) (q.bottom hi).2 sd
   (q.low i (mem_filter.mp hi).1).le (q.high i (mem_filter.mp hi).1))
  (fun i hi=>(q.bottom hi).1.light)
 have hs:=ss.surface_total (U₀:=sheetPart I₀) (M:=id) (t:=t₀) sd Function.injective_id.injOn
  (fun i hi=>(q.top hi).1) (fun i hi=>(q.top hi).2)
  (fun i hi=>(q.low i (mem_filter.mp hi).1).le) (fun i hi=>q.high i (mem_filter.mp hi).1)
 rw[show(∑i∈I₀,kidLoss (t₀ i) i) =
  (∑i∈sheetPart I₀,surfaceLoss i) + ∑i∈curvePart I₀,curveLoss i (t₀ i) by
   simp only[sheetPart,curvePart,kidLoss,Finset.sum_filter,←sum_add_distrib]
   exact sum_congr rfl (by intro i _;by_cases hi:rankKid i=1<;>simp[hi])]
 exact(add_le_add hs hl).trans (by norm_num[Census.scale])
theorem Terminals.pressure(q:Terminals N C p g w₀ Γ I₀ f t₀)
  (ss:Survey N G C E p tab)(sd:Schedule p c E):
  Pressure tab start (val p.gap) Dual.gap (∑i∈I₀,kidPay E (t₀ i) i):=
 firstPane.pressure (M:=id) (d₀:=rankKid) (t:=fun i=>t₀ i-start) ss.weights ss.scale
  ss.recipe.gap Dual.gap_pos.le ss.left q.antichain q.child q.later
  (fun i hi=>sub_nonneg.mpr (start_lt.trans (q.low i hi)).le)
  (fun i hi=>sd.upper (q.high i hi))
end

/- AtlasTerminalSum71 -/
section
theorem split_terminal(I:Finset (Ideal R))(F:Ideal R→ℚ):
  (∑i∈sheetPart I,F i)+(∑i∈curvePart I,F i)= ∑i∈I,F i:=
 sum_filter_add_sum_filter_not I (fun i=>rankKid i=1) F
theorem Terminals.pay(q:Terminals N C p g w₀ Γ I₀ f (fun _=>τ))(E:ℚ):
  ((∑J∈sheetPart I₀,(shOf f J).q E τ)+(∑J∈curvePart I₀,(cvOf f τ J).q E τ)) =
  ∑J∈I₀,kidPay E τ J:=by
 rw[←split_terminal I₀ (kidPay E τ)]
 congr 1
 · refine sum_congr rfl fun J h=> ?_
   rw[shOf,dite_eq_left (q.top h).1.size.le,kidPay,show rankKid J=1 from (mem_filter.mp h).2]
   change (τ-start)*(surfaceH J+Dual.B*surfaceN J)/(4*Dual.B*Dual.V*E) =
    (τ-start)*((surfaceH J+Dual.B*surfaceN J)/(4*Dual.B*Dual.V*E))
   rw[←mul_div_assoc]
 refine sum_congr rfl fun J h=> ?_
 have hp:=(q.bottom h).1.size
 rw[cvOf,dite_eq_left hp.le,kidPay,show rankKid J=0 by rw[rankKid,hp]]
 change timeL τ*Dual.gap*lineN J/(4*Dual.B*Dual.V*E*E) =
  (τ-start+Dual.gap)*Dual.gap*(lineN J/(4*Dual.B*Dual.V*E^2))
 rw[timeL_eq,←mul_div_assoc,pow_two,mul_assoc (4*Dual.B*Dual.V)]
theorem Terminals.counted(q:Terminals N C p g w₀ Γ I₀ f (fun _=>τ)):
  (∑J∈I₀,((f J).card:ℚ)) ≤
   ((∑J∈sheetPart I₀,(shOf f J).N)+(∑J∈curvePart I₀,(cvOf f τ J).N))*Census.scale +
   ∑J∈I₀,kidLoss τ J:=by
 rw[←split_terminal I₀ (kidLoss τ),←split_terminal I₀ (fun i=>((f i).card:ℚ)),add_mul,
  add_add_add_comm ( _*Census.scale),sum_mul,sum_mul,←sum_add_distrib,←sum_add_distrib]
 apply add_le_add<;>apply sum_le_sum
 · intro J h
   have hp:=(q.top h).1.size.le
   rw[shOf,dite_eq_left hp,kidLoss,ite_eq_left (show rankKid J=1 from (mem_filter.mp h).2)]
   exact sheet_count ..
 intro J h
 have hp:=(q.bottom h).1.size.le
 rw[cvOf,dite_eq_left hp,kidLoss,ite_eq_right (show rankKid J≠1 from (mem_filter.mp h).2)]
 exact curve_count ..
theorem Terminals.alloc(q:Terminals N C p g w₀ Γ I₀ f (fun _=>ρ.t))
  (ss:Survey N G C E p tab)(sd:Schedule p c E)(pk:Packet g w₀ Γ h)(ht:Tuning c h)
  (hQ:ρ.Q= ∑J∈I₀,kidPay E ρ.t J)
  (hx:middle<ρ.t→ρ.N=0 ∨
   ρ.N*Census.scale+(∑J∈I₀,kidLoss ρ.t J)≤ ∑J∈I₀,((f J).card:ℚ)):
  Allocation c E ρ (sheetPart I₀) (curvePart I₀) (shOf f) (cvOf f ρ.t):=by
 refine⟨?_,?_,?_,fun _=>((q.pay E).trans hQ.symm).le⟩
 · intro J h ha
   have hi:J∈I₀:=(mem_filter.mp h).1
   obtain⟨hs,hl⟩:=q.top h
   have hm:=q.high J hi
   obtain⟨hj,hz⟩:=ss.sizes sd hs hl hm ha.le
   rw[shOf,dite_eq_left hs.size.le]
   exact hs.cartesian (ss.reading sd hs hl hm ha) hj hz (q.samples J hi) pk ht (q.sub J hi) sd.price sd.high ha
 · intro J h ha
   have hi:J∈I₀:=(mem_filter.mp h).1
   obtain⟨hs,hl⟩:=q.bottom h
   rw[cvOf,dite_eq_left hs.size.le]
   exact ss.curve sd hs hl (q.high J hi) ha.le (q.samples J hi) pk ht (q.sub J hi)
 intro ha
 rcases hx ha with h₀|hb
 · rw[h₀]
   exact add_nonneg (sum_nonneg fun i _=>(shOf f i).samples)
    (sum_nonneg fun i _=>(cvOf f ρ.t i).samples)
 exact le_of_mul_le_mul_right (le_of_add_le_add_right (hb.trans q.counted)) Census.scale_pos
end

/- AtlasGather71 -/
section
variable{t₀:Ideal R→ℚ}
def activeTime(N:Net Ω (Fin 5))(C:ℕ)(P:Ideal R):=
 if P= ⊥ then stopAt else max start (age N C P)
def isAxis(P:Ideal R):Bool:=decide (dim (jetIdeal P)=3)
def ratedG(E:ℚ)(P:Ideal R):=
 if P= ⊥ then 0 else baseLens.bill E (isAxis P) P
def ratedH(l:Pane)(E:ℚ)(P:Ideal R):=
 if P= ⊥ then 0 else l.actual E (isAxis P) P
def directFee(E:ℚ)(P:Ideal R):=
 allowance (ratedH firstPane E P) (ratedH secondPane E P)
def retained(n loss:ℚ):=max 0 ((n-loss)/Census.scale)
def entryAt(P:Ideal R)(E τ:ℚ)(Γ':Finset K)(I₀:Finset (Ideal R)):Entry:=
 ⟨.base,τ,retained Γ'.card (directFee E P+∑i∈I₀,kidLoss τ i),
  ∑i∈I₀,kidPay E τ i,ratedG E P,ratedH firstPane E P,ratedH secondPane E P⟩
structure Gathering(N:Net Ω (Fin 5)) (C:ℕ) (p:Parameters) (g:Decoders) (w₀:K)
  (Γ:Finset K)(P:Ideal R)(τ:ℚ)(Γ':Finset K)
  (I₀:Finset (Ideal R))(f:Ideal R→Finset K):Prop where
 regular:P≠ ⊥ → Parent P (isAxis P)
 early:P≠ ⊥ → Early N C P start (val p.gap) τ
 age_eq:τ=activeTime N C P
 high:τ≤ stopAt
 ground:On g w₀ P Γ'
 sub:Γ'⊆Γ
 all:Terminals N C p g w₀ Γ I₀ f (fun _=>τ)
 through:∀i∈I₀,P≤ i
 covers:middle<τ→(Γ'.card:ℚ)≤ ∑i∈I₀,((f i).card:ℚ)
theorem Parent.axis_eq(hp:Parent P axis):isAxis P=axis:=by
 cases axis<;>simp[isAxis,hp.jets]
theorem Pane.half(l:Pane)(hs:0<E)(hp:Parent P axis):
  baseLens.bill E axis P/2≤l.actual E axis P:=by
 change multiplier axis E*degreeG P/2≤ multiplier axis E*(degreeG P/2+l.I P/(4*l.β))
 rw[mul_div_assoc]
 apply mul_le_mul_of_nonneg_left _ (mult_pos hs _).le
 have hi:0≤l.I P:=div_nonneg
  (mixed_nonneg ((repeat_pair jet_good l.gu).cons jet_good) hp.size.le) (by norm_num)
 exact le_add_of_nonneg_right (div_nonneg hi (mul_pos (by norm_num) l.β_pos).le)
theorem retained_le{x y:ℚ}(hx:0≤x)(hy:0≤y):
  retained x y*Census.scale≤x:=by
 apply(le_div_iff₀ Census.scale_pos).mp
 exact max_le (div_nonneg hx Census.scale_pos.le)
  (div_le_div_of_nonneg_right (sub_le_self _ hy) Census.scale_pos.le)
theorem retained_pos{x y:ℚ}(h:retained x y≠0):retained x y*Census.scale+y≤x:=by
 have he:0<retained x y:=lt_of_le_of_ne (le_max_left _ _) (Ne.symm h)
 have hp:0<(x-y)/Census.scale:=(lt_max_iff.mp he).resolve_left (lt_irrefl _)
 rw[retained,max_eq_right hp.le,div_mul_cancel₀ _ Census.scale_pos.ne',sub_add_cancel]
end
end
end Iris71.Geo
end
end
end
end
section
set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasGatherBase71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
namespace Gathering
variable(q:Gathering N C p g w₀ Γ P τ Γ' I₀ f)
section
include q
theorem low:start≤τ:=by
 rw[q.age_eq,activeTime];split
 · exact start_lt.le.trans middle_lt.le
 exact le_max_left _ _
theorem reaches(hne:P≠ ⊥)(ha:middle<τ):τ≤age N C P:=by
 have he:=q.age_eq
 rw[activeTime,ite_eq_right hne] at he
 rcases max_choice start (age N C P) with hm|hm
 · exact(ha.not_ge ((he.trans hm).le.trans start_lt.le)).elim
 exact(he.trans hm).le
theorem side_nn(he:0<E)(l:Pane):0≤ratedH l E P:=by
 unfold ratedH;split
 · exact le_rfl
 next hn=>exact l.actual_nn he (q.regular hn)
theorem side_half(he:0<E)(l:Pane):ratedG E P/2≤ratedH l E P:=by
 unfold ratedG ratedH;split
 · norm_num
 next hn=>exact l.half he (q.regular hn)
theorem fee_nn(he:0<E):0≤directFee E P:=
 allowance_nn (q.side_nn he _) (q.side_nn he _)
theorem loss_nn:0≤ ∑i∈I₀,kidLoss τ i:=
 sum_nonneg fun i hi=>q.all.loss_nn hi
theorem take_le(he:0<E):(entryAt P E τ Γ' I₀).N*Census.scale≤Γ'.card:=
 retained_le (Nat.cast_nonneg _) (add_nonneg (q.fee_nn he) q.loss_nn)
theorem stated(he:0<E):Stated N C E (val p.gap) P (isAxis P) (entryAt P E τ Γ' I₀):=by
 refine⟨⟨q.low,q.high,le_max_left _ _,sum_nonneg (fun i hi=>q.all.pay_nn he hi),?_,
  q.side_nn he firstPane,q.side_nn he secondPane⟩,?_,q.regular,q.early,?_,?_,?_,q.side_half he firstPane,
  fun hn=>(hn rfl).elim,Or.inl rfl⟩
 · change 0≤ratedG E P;unfold ratedG;split
   · exact le_rfl
   next hn=>exact baseLens.nn he (q.regular hn)
 · intro hh;simp[entryAt,ratedG,ratedH,hh]
 · intro hh;exact ite_eq_right hh
 · intro hh;exact ite_eq_right hh
 intro hh;exact ite_eq_right hh
theorem active(ss:Survey N G C E p tab)(sd:Schedule p c E)(pk:Packet g w₀ Γ h)
  (ht:Tuning c h):
  Allocation c E (entryAt P E τ Γ' I₀) (sheetPart I₀) (curvePart I₀) (shOf f) (cvOf f τ):=by
 refine Terminals.alloc (ρ:=entryAt P E τ Γ' I₀) q.all ss sd pk ht rfl ?_
 intro ha
 refine or_iff_not_imp_left.mpr fun h₀=>le_trans ?_ (q.covers ha)
 have hx:=retained_pos h₀
 exact(add_le_add (le_refl _) (le_add_of_nonneg_left (q.fee_nn ss.scale.large))).trans hx
end

/- AtlasGatherHost71 -/
section
include q
theorem inside(ss:Survey N G C E p tab)(sd:Schedule p c E)(hne:P≠ ⊥):
  val c.s*(entryAt P E τ Γ' I₀).Q≤(entryAt P E τ Γ' I₀).H:=by
 have hs:=q.stated ss.scale.large
 have hn:=hs.basic.charge
 obtain h₀|⟨i,hi⟩:=I₀.eq_empty_or_nonempty
 · rw[show(entryAt P E τ Γ' I₀).Q=0 by simp[entryAt,h₀],mul_zero]
   exact hs.basic.height
 have ha:=q.reaches hne (q.all.low i hi)
 have hu:=q.regular hne
 have hh:=firstPane.inside (z:=start) (r:=τ-start) (d₀:=rankKid) (M:=id) (U₀:=I₀)
  ss.weights ss.scale ss.recipe.gap.le Dual.gap_pos.le (sub_nonneg.mpr q.low)
  ss.left.clock hu (by linarith only[ha]) q.all.antichain q.all.child q.all.later q.through
 rw[hs.height hne]
 refine le_trans (mul_le_mul_of_nonneg_right sd.frame.side hn) ?_
 rw[mul_comm Dual.V,mul_comm]
 exact(le_div_iff₀ (mul_pos ss.scale.large Dual.V_pos)).mp hh
theorem charged(ss:Survey N G C E p tab)(sd:Schedule p c E)(pk:Packet g w₀ Γ h)
  (hne:P≠ ⊥):Charged c (entryAt P E τ Γ' I₀):=by
 have hs:=q.stated ss.scale.large
 refine⟨hs.basic,q.inside ss sd hne,hs.front,q.side_half ss.scale.large secondPane,?_⟩
 have hh:=(q.take_le ss.scale.large).trans (Nat.cast_le.mpr (card_le_card q.sub))
 obtain⟨_,_,_,_,_,_,_,_,hc,_⟩:=pk
 rw[←hc] at hh
 apply le_of_mul_le_mul_right _ Census.scale_pos
 exact hh.trans (by norm_num[Census.scale])
theorem host(ss:Survey N G C E p tab)(sd:Schedule p c E)(pk:Packet g w₀ Γ h)
  (ht:Tuning c h)(hne:P≠ ⊥)(hg:Grades P (entryAt P E τ Γ' I₀)):
  Host c E P (isAxis P) (entryAt P E τ Γ' I₀) g w₀ Γ Γ' h
   (sheetPart I₀) (curvePart I₀) (shOf f) (cvOf f τ):=by
 have hs:=q.stated ss.scale.large
 refine⟨q.regular hne,pk,ht,sd.frame,sd.price,sd.high,q.ground,q.sub,q.take_le ss.scale.large,
  q.charged ss sd pk hne,hs.degree hne,hs.height hne,hs.reverse hne,hg,q.active ss sd pk ht,?_⟩
 intro i h ha
 have hi:i∈I₀:=(mem_filter.mp h).1
 obtain⟨hj,hl⟩:=q.all.top h
 refine⟨i,f i,hj,ss.panel sd hj hl q.high ha (q.all.samples _ hi) pk ht (q.all.sub _ hi),
  dite_eq_left hj.size.le,q.through i hi,?_⟩
 intro r hr
 rw[hs.degree hne]
 have he:start+r≤age N C P:=(by
  have he':r≤τ-start:=hr.2.2
  linarith only[he',q.reaches hne ha])
 exact ss.surfaceN_bound (q.regular hne) hj hr.2.1.le he hl.1 (q.through i hi)
end

/- AtlasGatherResult71 -/
section
include q
theorem certify(ss:Survey N G C E p tab)(sd:Schedule p c E)(pk:Packet g w₀ Γ h)
  (ht:Tuning c h)(hd:Designed p)(hc:Invoice p.G P (entryAt P E τ Γ' I₀).N)
  (hp:ParentPrices c D₁ E g w₀ Γ h):
  ∃ρ:Entry,Stated N C E (val p.gap) P (isAxis P) ρ∧Dual.Local c D₁ ρ ∧
  ρ.N=(entryAt P E τ Γ' I₀).N∧ρ.Q=(entryAt P E τ Γ' I₀).Q∧ρ.t=τ:=by
 let ρ:=entryAt P E τ Γ' I₀
 have hs:Stated N C E (val p.gap) P (isAxis P) ρ:=q.stated ss.scale.large
 have h₀:c.Plain ρ:=(q.active ss sd pk ht).plain sd.frame
 by_cases he:P= ⊥
 · have hx:ρ.t=stopAt:=q.age_eq.trans (ite_eq_left he)
   exact⟨ρ,hs,.free hx rfl h₀,rfl,rfl,rfl⟩
 by_cases hu:ρ.N≤ smallFront*ρ.H
 · refine⟨ρ,hs,.small (.front rfl ?_) h₀,rfl,rfl,rfl⟩
   intro x _
   exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.basic.height)
 by_cases hv:ρ.N≤ smallBack*ρ.J
 · exact⟨ρ,hs,.small (.back rfl hv) h₀,rfl,rfl,rfl⟩
 have hr:=And.intro (le_of_not_ge hu) (le_of_not_ge hv)
 have hg:=hs.grades ss hd hc he hr
 have hh:=q.host ss sd pk ht he hg
 have hn:ρ.N≠0:=fun h=>hu (h.trans_le (mul_nonneg (Dual.val_nn _) hs.basic.height))
 have ha:ρ.N*Census.scale+(directFee E P + ∑i∈I₀,kidLoss τ i)≤Γ'.card:=retained_pos hn
 have hy:debit ρ≤directFee E P:=direct_limit hh.charged hg.H hg.J
 obtain⟨fam,hfam,hy'⟩:=hp hh (le_trans (add_le_add le_rfl
  (hy.trans (le_add_of_nonneg_right q.loss_nn))) ha)
 exact⟨reclass ρ fam,hs.changed he hr hfam,hy',rfl,rfl,rfl⟩
end
end Gathering
end Iris71.Geo
end
end

/- IrisAxis880 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Dual.Data
open Certificate
def a880c:ℕ→ℕ:=entry 3 0x249249249200000000000000022492492240000000
def a880G:ℕ→ℕ:=entry 34 0x3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b4d9e0c4ad3678312b6108503b56d4be178211f3003b3e3326080fa3a94a65dd5f7be9d41b59547d1d4a535b69d82666da760999d6f7526075bdd4981d6f752607c664c105f02b33bc7d1d4a535f19930417c664c10611f3003b8ceeb32ea1360fcc02ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a2ebd3c4e8baf4f13a3678312b4d9e0c4adb2277ef8e3528c940842140ed60f17072f75625576a108503b5744fd8121d13f60483e3326080f8cc9820
def a880H:ℕ→ℕ:=entry 34 0x1c42ba9e07525729a1e4ffeaf07d5a82de205d42c00858f9322226a86d12f550674c1c42ba9e07525729a1e4ffeaf07d5a82de205d42c01b49cd76c784e72db6242031446d14caa0c8137d27587b1f15ae26bf9d2369a53a8e5a00b0f06700a14749562d7ca2690965ca1cd2ee87b72080a62d3c9a1509619de9db1a526edb372080a62db1394d8d6f80aaead7c9762171865402fee5da7d9252df54138f55025853832df36ce0cb7cdb372c3d2e4c411c3ee29d602c007619a968bd5419d3089aa1b445a1a6184d1eaeecc16fd04eb053d5e330883b5daa69d98ba09e97b1449e4ecba3846abd4091fc8080d432
def a880J:ℕ→ℕ:=entry 33 0x36a080cf9b504067cda82033e6d41019f36a080cf9b504067cda82033e6d41019f43396432219cb21910ce590c88672c864433964324224c848de83451fb227be62a3e5b75ac9f5b7a67177f91d8aea5e4bf37d4599f7b6e7d81f1b73ec0f904fe0f3d827f079ec13f83cf5f23a6ed31197ffeb89de7d5a4493bf8ba249dfc5d094a1f6699afe63548ccb91b4bb962fca5dcb17e52ee58bf29772c5f94edf9bd545dcb17e52ee58bf29772c5f94bb962fca5dcb17e543396432219cb2192c93f3a751ae503e885008ed4c25287d99d79890f108932123747827b6ba3c13db4f96dd6b27cb6eb59
def a880g:ℕ→ℕ:=entry 30 0x8aa35a423989ad092ea8a4233c2ac09301914266de0b089ebbec0de37db09cd42e42850b0c0a613d2c2ad4a800938aa304f44f0d0c8773a021c818708c0677430217c106796dec266c32f0d73ddc825ff94809ec57e0281e97909431bb024e230f099fb30c28f51a009cff73c26c41190965229826a2f1f0a42364026564d3ccf2f2f80beae580acfa428485901d13708c384e0df6615e5d6e892647aa22288318f11df210378df6c22a464c0b5b40302406adf086c310029c7c4c0781643c21c8187076a0fd02ae538203f70578313dec2
def a880h:ℕ→ℕ:=entry 29 0x8fdc4804c8e44028e133e1445a5c0aeb1b085e3ac4c2b92756776d32b0a2bc87856b477c2e361b618a46300af5493905f06586e5472c22f0b6a1a8df8688aeab685dd29762d117d316b7efa8905e7784dde8021ee57d5108682c099187b04a9ac181c4514510619ff887da824444eb201e16788103b99f07733a73e7bd1467fb102d3d346d4194888f8bafdfc05dda19533b2b5fa661c9593693ed6c7f1eeb3bb69958578db1c2df2ef612464e50f000f28683df78473b1601f8a27314a3bc0071d8f58811585e26bc509
def a880j:ℕ→ℕ:=entry 29 0x8b09f404765e5824d5d1211ab1f20936e5c84d14a2c229474206f6e280c18d5b86382ce8333dda61a6e14b0b6171509eba3fc37f7056128454008c61370669411819efff0133cb260d7833604c197fc284669a163b9770a43f71051c2164268b2a4168fff90acf51088980640296681413570a60b2fe3c053aaa73368ed8405fa9660aeadfc8922507062fa66e2728a4115fc86b125c579c8917e3e78f6f360449035055821142d7748012087aa08f2bdf853a7700200870610e92fe076ca1a055e60040fe65d21ab6ec2
def a880Z:ℕ→ℕ:=entry 28 0x6e82240717e9d0751b5807057e20752db307a871206defc902c485207d02190808a7808461580888fb00759af50fcbdfa09fca8806bb59206f9d3309975cd052922e07a81b80ab91ab079276607e8e8107feabd0762026075997707abd0508296ae07d249607b99e2077d21d07b3045082d5a307a3be7a35d620025ff79089e15e0e6ac590f7ecdd0f8de7411746981d2c1f11b3a3f3300c6e602c485206e73f80000000072dd9306b6b30085365e05fb8a506bb59205e8f1b088c480032912b09d00b3
def a880R:ℕ→ℕ:=entry 36 0x2d8be05de2e27855352ee10d6502debc33a22ee4b49e02ff2211c42d6dd66391ce364bab306d0cfab3119ffa2a31d3413023299ee7692efa6d65843c441e64361fdbc112c9310ce82d5d1cf37350f4c38a2718b50822f7e3cf2b380c6ef4c2f3beee57304282d713083b4ece2ea61c6112e8be1a552f898dbaa3102b85852ffe5e9de2fb399f4a2efa37d252f9f8385d310e581512f70e6de8d996410341ac69f24a32e096abc41b466d1e4419ab04d443a94954483f0d1a15d316bd7d5a101aab3774534f051ce364bab2d88f89cb0000000002e02986912c83e1b7d317e28e012a0e0a94f2c9310ce829cd596c232236f48d1ead884a235a8838d4
def catalog880:Catalog:=
 ⟨56,fun i=>
  let f:=match a880c i with
   | 0=>Family.full
   | 1=>Family.weak
   | 2=>Family.front
   | 3=>Family.back
   | _=>Family.base
  ⟨f,a880G i,a880H i,a880J i,a880g i,a880h i,a880j i,a880Z i,a880R i,true⟩⟩
end Iris71.Dual.Data
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisAxis1080 -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Dual.Data
open Certificate
def a1080c:ℕ→ℕ:=entry 3 0x112491249249240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def a1080G:ℕ→ℕ:=entry 34 0xb104ceaf2c4133abcb104ceaf2c4133abcb104ceaf2c4133abcce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda723392f69c8ce4bda728b6819e46171e04718570df1461468f430851a3d0c1f87c708e7e1f1c239f721e86e7dc87a1b9f721e86e7d1b360b1f46cd82c76cd59331db3564cc7676b72add880548a75c9731a9bdee59096f7b96425bc93d0e86ece52321b9dec0a767d3314999df23d0560816e58d80ab3143602acc50d7f50a9225fd42a4897f50a922592fab6856364258058d9096016364258058826757d62099d5f58826757d461d19be5187466f944c2919d5130a467544c2919d4a35837ed28d60dfb4a35837ed277b85da49dee1769277b85da49dee1769277b85da49dee17692620fdba49883f6e90b8f023842e3c08e10b8f023842e3c08e10b8f023842e3c08e10a347a18428d1e8610a347a18428d1e8610a347a18428d1e8610a347a18428d1e8610a347a18428d1e86108d9f1f742367c7dd08d9f1f742367c7dd08d9f1f73b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eced6e553b3b5b954eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e6353ae4b98d4eb92e635
def a1080H:ℕ→ℕ:=entry 34 0x5c6517b0af9acf8391ac8d8a846b2362a0aa1ade9d1bf4a25aecd0ec3ef9edd932a63585e66e7dd6b838dc0f53c0a64953df8d6b7a146c522078539296c5e89438e630746b089d9146acb90850f71b2914e60809415024e0535217dfe89597ec0965375abe31685c3de956345f2194d296b7c58c7c15bd15693e8252b6cead5338b18a15a50de5a96896355a5234dba114bc276364939e4b016e0d6544612c10d1d8bc85fe8647b34f8db055129866a65c059c4a9bfd4310e123e8cb50659b31db6d508c38b04e95e221e1e5dce11d6a2e5ddcdc4b977737182b5076052d5ad9c42e328bd86142dfdc4566b3b496b6b1a83f2a89aa600aa26a980a170ccd41d6ea33bb4edfa978523813fbd48e04fef4a348845026e0c8e789b83239e26e0c8e78ae43514925bccbcd69dfa90e58b5325b69dbb41f95618e3dfdd1d505e9d226a8c5d6996a9c7c8553cc2da154f30b6625b990fd6676312145376e7710170482035acad144d6b2b4512afd4820a2fd4bf128bf52fc499c2e91ea670ba47a93345f890a2b1c5a6e06abaad57411817f1a1a5c1d455f4aad0138bd287b476295838f2ccc23f3cb3308fce34200dc3203cb9c0c80f2e702f19c75989d519aa1275466a84958c39f0246a6265c89e428e61f8f05f707a5967831e9659e0edbb249d0a28674a2e05fe66c573e6307b1a0f87dc45e8766935572567304e03f91a91cdd11fe41633bfa8f21f7e2f38a52f330d309fb6a31d87a980a469b742272915a4498c1a638224db93548554347d205c610907d8ed3cb1e6b08dcc79ac2373
def a1080J:ℕ→ℕ:=entry 33 0x1633af608b19d7b0470a9aacc2c675ec11633af608b19d7b04677243633fa6985699dc90d8cfe9a615a677243633fa6985699dc90d8cfe9a615a677243633fa6985699dc90d8e2e3913e70bdb5863918480cec2a03410a44b77b18fc8a8e718a32bdddbef75298603a80b6913b837ab892ed7c53ea0b0901e7bb87c705c1f5da769ce2404119db6e607745352f71e6ff97b8f37fcb7a58fa79c7bf6bc2dd3bb67e67f95c5eb3d15d2b5829e65b8c0a1eecc6050f76635f3e60157fe95576d7cf98055955d67dac7f9a3a96fea487ab1fe68ea58a8926d2c544936962a249b4a35ae30951ad7184a8ab67be55148b496a2ad9ef94a5bae94252dd74a1296eba50abe506614a050c8ba5028645d57ca0cc29a00d46a4a050c8ba4d73541d26b9aa0e8613d7464309eba32184f5d190c27ae8c8613d7464309eba322d753a253a8301008566933645aea744a159a4cd916ba9d128566933645aea744a159a4cd90acd266c9c943c70425ca79327250f1c109729e4c84b94f26474efd4f9f2e7229ced861aaa8e9dfa9f3e5ce4539db0c35551d3bf53e7cb9c8a73b6186aaa3a77ea7cf973914e76c30d55474efd4f9f2e7229ced861aaa8e9dfa9f3b6186aa9f2e7229ced861aaa8e9dfa9f3b6186aa9d8572514ec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a8df0b68f3b0ae4a2a37c2da3cec2b928a7615c94546f85b479d8572514ec2b928a8df0b68f3b0ae4a2a37c2da3d1be16d1e7615c945
def a1080g:ℕ→ℕ:=entry 30 0x30837e4f02d22e20620c56218a0ce84643c61b3083850c0d267e11cc5d8c480948451b649fbc7a5325621b31b1c94f1193287147ccb0a22712e534ef4c29966f08e2f04c221c6e61628e1bc4eaca1b141600ac202891e11f4308020127ae12aa8bd44a1d05c10a142785f54de113a90da8531b9e0078d2d544218e001351f26c4741e0915478afc1c56efb071036301c2ac1d069e4a881a6313309d4ac1418854d917d35a1c60e10041907ead862d8cc70a85cda416a78801844ff88641bfed05a45c4047e77d61906f39c14c9c260ca73df014b3ab718e3080c64173db07a49b442b9232810ded9bc3e46f300f9576f4604b7821902dc04640b701190470cc63b15371913f8641caa4ab091a0aa02e2ecd90e4f19c03aa5d8c1903a3503e784ee13b388dc4fc3123156fe1a85ec8c40203c1a2888fbe7d28779f8ca2d91332d2bb7e45560ab91598532c78922341e8af28ca4882b3102baf885345b6111b17220506afaa191466706ecfac01d2d20b486c5c2f22f0d878920b64b2827fff4a190ed8295a9ac8aff77422c025394c396dd4310b16a0c865fa732314248cf39b323577d1440f0443b1d2d26346b551e21e051ab4891543925d03300a4c4c552ce7aad4bb5dae233f36ab8deb27993b32257cf08e6be3d47a61cfddbdca3edfc9dd169aa78474a701d229e374494d7a3131c26664c7ad6993be1a50
def a1080h:ℕ→ℕ:=entry 29 0x654966d8598d2989ca15ed4eafa5d18148a88f52b1622db5779b142942d81ea1a616b43ff0a3670883723d4c19b129a0334f52fea84ff795cb3c193dbf68240a914114d9f41a07f8e0c6b0360631b59c16060a317c2f6f05be27bc66578ba311376b179a3bf0d3636f06d8176835c90ef0b83ae30c9c44a06bdf37235036bf1bf44f385d56074318dcd6193aab50ccf73e06e3c72c53a73721cdae26184e91e8cd8ac4c682ef06326ce741636738879984086552d2c343e61910a9f2a8f4d16dc6880d9821ec7e51a7cb730b122144684fb7a3470bec21412291147e2d46f833403d705561ebf8568d4d97c4694e91434a748a1a554e60ec42a0c66f65aa47c769425ea82814871030a6f3c603e919b419be4a4a709c0253bc0de89fcb2083f5d5cf1fe881b10c34b26847915e41465d0a0d5b4c8e96d828b477a925b4b0e6aee90f8d7c438ccbee2ac558d543bad92ef6d155dc248dc202a48ca3b9a4912be5194d2e68a1ce7f479d18ca30560ed0f42aca886cc6641c4c381d35d38ce9c651a7b748c63c4da841d2868a8d5f096a6b02d743738c3f8ba9169a8421ca4ec0252b7627bffbca8f499e58c376f0022bc76f85ed38a46a99cd6f8aae4e36cb71df4d0b5e02a399eec5eeb12cadb539d65aad2a30014c32806a47b8a2508e8f3a8bdd2093c02c92a3269a4
def a1080j:ℕ→ℕ:=entry 29 0x615aab780b5273e3e66fd818b60c38c925aa0c2b571e06981cc2382a5d901e7598873adae3d56d6529973ef12abea68c7a67fe58926fc392c4ea98652d6423957ca111314e182a4a289d8662457a2312101926a13ac4b7040386c84c85f9a289d548123c3808bee3e7450b6caa2dc72e9078f9c3091b59a4553437e277cfd81795a9d838c15641d0d38c0e1a3ea06a0b96034d99d027623da0c4784817dccee8da2d06464478c637a6e670a8a4e782d6286c647fc6a322380305a6cb18900cfe86446fa00a69bee0d196488297acdc6762e3c322325b07a889985751370439e1c4243aaf70f9d8448c0fa728746681434247ca19115de8c7ca2586483f320e5d530091f3c305c924f8395d0fe1d63ebc1912580082d16005d1b07227f8687167210f0bdfe408870155644a53bf2a5f0171466cf10b5167f8327993315a4c5f91d1fbe47a72370527381a1377b820af5920c46f363630683641a67c838de2e2788c7ffba46f2c2e23075c695fa47e4a91d99a50fc85031c916f97289518b07abde75bbdd5312ab0f9a5fb984c94668c7cbcf51359a45881e1bfe475003b840abc951e188f594a62f8497a2d2863472d82d04c511c393090d05457c862e84c3b5882ba43c5038f5bd7487f403154bc463b22e9e6e11de2902af1b274497cfbeae0eaae970a6b129e572ea
def a1080Z:ℕ→ℕ:=entry 28 0xa35d620025ff7914a2ad514bbb2f15188ba28d75e202c48521838ef61b0fb07170f93219bea931c5eb9c1f58bdd220be7b252cb8926ffc1128f4b0b0000000072dd9312a7b69108ed8810e8caf06c4a570f1d4ce06bfff50fb6d130f991ba0dfff8e14104e9108d12f117db7b065b71c0de93541043be50eff3ab11ea03005f6e4305f23e005ed97e0592569058db070846a8d052922e140ebcb1463ada151280b14cdb5708dbc6f04c4955146e68f1511bac04bfef20f2215a1511b09046007b0aa6f46045b61914f37341510ba9066f2b1092b8a00e33d290d1b6430d1e8781444351150e3ea150e3ea150f93614fb479151ca6406086f307a98b609b84160c0bc7a0c57d9a150ee670d25c791095e5c10c9726120bf8813f2d221b230761cd479c22113ea2245fb92606e9611f801e122e04a196029519b660b22a0b640d9cfe2118693a0ee51cb10ecc8f151d02e1752541188fe1e1c5d52d1d6a36f1ebca4021ce36c2200eb922d05432508cb9250c8d7292a08d29497f02a2d2332a4124c2b9cf7a2d03157032912b188fe671696e671945b3b1cd9d001fd545922ad77625cd9f8276ef8e2bbc1be2ede8fc31d583232a0c8d3396a42356d80634ee3bb3aa2bcb3c041fc3d2a06f3db5b5b4059d1740626ff427b2d8
def a1080R:ℕ→ℕ:=entry 36 0xd003c84541aa2ffa334d4aee1384d789c5904e21223276bad443fb1cbca572f5392e2fbe58345af245198cac915617328fc5a40b1f845ebb78dc4629a97a7766e3fdbce694d563da6bd2934a40000000002e09c64244993bd1eb4568dc9c5462055d332cb823afb4260df8d12ca8fab4f43a7bb7524368fdbeb3feee87064c3d68db345653a3cc474bc98c92b5bcc4fe3fbbde1eb44ce1b1b542200f9714822492b72a03df04229f3b13ad29e37d2b228a01def8288f5ced331611ce64271dde2b04c3a7f4f14cd769a8a4e16364b94d996b80c330f98b78259dabff34ceb246c94e14d06db258b85ff8426b291034e14be025240cea55837e86c42f23f9f365d4dddfca7d4e13013502b9df813633efdf4d2406289a053de67aad83dedbf09e4c9d6eaec4e0e8326e4e0e8326e4e10eb69a4dec2de044e288c2362a40b17b62f8a49f8b357226a2c3b63857653c1a75d2a4e0fb2a873dfe85f90457751a1f45e09fb6e4865008004c06a131a5852fb64a5af5edb9b62a2155dc62ebf0b9868065f5f9483dd01a448a7a280d557cda7995609b7318636a738103f0fbc7c0475d6f8bc41e78e33946286ea194e29336d8520b8d1f1542470d5a5a3e872085bda3367d5dd56a9ba6243ddda1628b2c7c163ac924d366b3d6eb466b8e14b46c164e2e86c3e2a6316d5cb34736d75ba1186f24ee60470d96def41eb0b15cd54247871c50c796f0055516d01e5afe1b4235f714d7fc637c2e27267ba77fa169de0fe446f4b2f3627311dccfd76849e399776c364217881b84807a8d8372f7a00e96ba8025c53588195b7d4582c43e28d8352f0c4685fc1f7bc8604b520488168c7d6
def catalog1080:Catalog:=
 ⟨135,fun i=>
  let f:=match a1080c i with
   | 0=>Family.full
   | 1=>Family.weak
   | 2=>Family.front
   | 3=>Family.back
   | _=>Family.base
  ⟨f,a1080G i,a1080H i,a1080J i,a1080g i,a1080h i,a1080j i,a1080Z i,a1080R i,false⟩⟩
end Iris71.Dual.Data
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000

/- AtlasFifthTotal71 -/
section
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→JetTest τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{μ:ℚ}{rows:Iris71.Layers μ}
variable{v₀ b₀ x₀:ℚ}
variable{y₀:ι→ℚ→ℕ→ℚ}

/-- Use the common ratio b / a.  The local ceiling z may be different
    at each prime, provided that its height is nonnegative. -/
theorem Balance.commonDrop(ha:b₀<a)(hb:x₀≤b₀)(hz:0≤x₀)
  (hq:∀j<5,l≤j→j<4→y (j+1)≤b₀):
  Balance 5 a x₀ y l (dropScale (b₀/a)) (dropScale (b₀/a)):=by
 have h₀:=hz.trans hb
 have hp:=h₀.trans_lt ha
 refine⟨hb.trans_lt ha,?_,fun _ _ _ _=>le_rfl⟩
 intro j hj hl
 rcases (show j≤4 by omega).eq_or_lt with hh|hh
 · subst j
   simp[dropScale]
 rw[dropScale,dropScale,show 4-j=4-(j+1)+1 by omega,pow_succ,mul_assoc]
 apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg h₀ hp.le) _)
 have h₁:=(min_le_right a _).trans (hq j hj hl hh)
 have h₂:=mul_le_mul_of_nonneg_right ((div_le_one hp).mpr ha.le) hz
 rw[mul_sub,div_mul_cancel₀ _ hp.ne']
 linarith only[h₁,h₂]

theorem Focus.sharedFifth(h:Focus N π e lim Λ 5 rows)
  (hn:∀i∈U, ∀j∈U,L i≤L j→i=j)
  (hh:∀a>b₀, ∀i∈U,Site N π (paddedBox e F lim) Λ (spaceMass 5 lim) 5
   (L i) (z i) (q i) (k i) (y₀ i a))
  (hd:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→z i≤y₀ i a (j+1))
  (hy:∀a>b₀, ∀i∈U,y₀ i a 5≤a)
  (hq:∀a>b₀, ∀i∈U, ∀j<5,k i≤j→j<4→y₀ i a (j+1)≤b₀)
  (ha:∀i∈U,0≤z i∧z i≤b₀)(hb:0≤b₀)
  (ho:∀i∈U,0≤ℓ i)
  (hg:∀a>b₀, ∀i∈U,a*ℓ i≤rise a (z i) (y₀ i a) (q i) (k i) 5):
  (μ-b₀) * ∑i∈U,ℓ i≤1673/10000*max 0 (1-b₀*∑i∈U,ℓ i):=by
 apply fifth_integral (rows:=rows) hb (sum_nonneg ho) (le_max_left _ _)
 intro i hi h₀ v hv hw hr
 obtain⟨t,d,ht,he,hs⟩:=h.layer _ hi ((pow_nonneg hv 5).trans_lt hr)
 have hp:=hb.trans_lt h₀
 have hu:=div_nonneg hb hp.le
 have hl:=(div_le_one hp).mpr h₀.le
 have hx:=h.clock.sum (z:=z) (q:=q) (k:=k) (low:=fun j=>y₀ j (rows.level i))
  ht hs.stage he hn (by rw[hs.volume];exact hh _ h₀) (hd _ h₀) (hy _ h₀) (Factors.drop hu)
  (fun j hj=>Balance.commonDrop h₀ (ha _ hj).2 (ha _ hj).1 (hq _ h₀ j hj))
 have ht':=sub_nonneg.mpr ((mul_le_of_le_one_right hu hw).trans hl)
 have hc:=(mul_le_mul_of_nonneg_left ((sum_le_sum (hg _ h₀)).trans hx) ht').trans
  (hs.leak hu hl hv hw hr.le)
 rw[←mul_sum,←mul_assoc] at hc
 have heq:(1-b₀/rows.level i*v)*rows.level i=rows.level i-b₀*v:=by
  rw[sub_mul,one_mul,mul_right_comm,div_mul_cancel₀ _ hp.ne']
 rw[heq] at hc
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 0 _) (sub_nonneg.mpr hw))
 linarith only[hc]
end Atlas71.Multi
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
section
variable{b₁ m:ℕ}
local notation "whole" => AlgHom.id Ω R

variable{U:Finset (Ideal R)}{ω:Ideal R→ℚ}

/-- A point pays for the full interval above zero.  The curve starts at
    lastAt; half its available interval suffices to pay its error term. -/
def jointShare(E:ℚ)(P:Ideal R)(d:ℕ)(x:ℚ):=
 (if d=0 then 1 else 1/2:ℚ)*(fiveCost 2 E P d*width5 d x)

theorem joint_nonneg(he:0<E)(ht:middle≤τ):0≤jointShare E P d τ:=by
 have hh:=mul_nonneg (fiveCost_nn (b₁:=2) (P:=P) (d:=d) he) (width5_pos ht d).le
 unfold jointShare
 split<;>exact mul_nonneg (by norm_num) hh

theorem joint_le(he:0<E)(hd:d≤1)(ht:middle≤τ)(hu:τ≤ minCut)
  (ha:minCut<a):a*jointShare E P d τ ≤
   rise a (markAt d) (stair τ a) (fiveCost 2 E P d) d 5:=by
 rw[←stair_eq (by omega) hu ha,jointShare, ←mul_assoc]
 refine mul_le_mul_of_nonneg_right ?_
  (mul_nonneg (fiveCost_nn he) (width5_pos ht _).le)
 have hx:2*lastAt≤ minCut:=by
  norm_num[lastAt,minCut,start,Dual.val,Dual.unit,Certificate.rat]
 interval_cases d<;>simp[markAt]<;>linarith

theorem Survey.common(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hn:∀i∈U, ∀j∈U,i≤j→i=j)
  (hd:∀i∈U,dim i≤1)
  (hl:∀i∈U,Late N C i (dim i) (ω i))
  (hp:∀i∈U,TwoLight i):
  (∑i∈U,jointShare E i (dim i) (ω i))≤2297/1000:=by
 have hh (i) (hi:i∈U):=joint_nonneg (E:=E) (P:=i) (d:=dim i)
  ss.scale.large (hl i hi).lower
 have hk:=ss.five.sharedFifth (L:=id) (U:=U) (b₀:=minCut) (z:=fun i=>markAt (dim i))
  (q:=fun i=>fiveCost 2 E i (dim i)) (k:=dim) (y₀:=fun i=>stair (ω i))
  (ℓ:=fun i=>jointShare E i (dim i) (ω i)) hn
  (fun a _ i hi=>(hl i hi).site ss.scale (by have:=hd i hi;omega)
   ((hl i hi).both ss.weights (by have:=hd i hi;omega) (hp i hi)) a)
  (fun _ ha i hi=>reach ((hd i hi).trans (by decide)) (hl i hi).lower ha)
  (fun _ _ _ _=>le_rfl)
  (fun _ _ i hi j _ _=>under (hl i hi).upper j)
  (fun i hi=>by
   refine⟨?_,mark_le ((hd i hi).trans (by decide))⟩
   rcases (hd i hi).eq_or_lt with h|h
   · rw[h];exact lastAt_pos.le
   rw[show dim i=0 by omega];exact le_rfl)
  minCut_pos.le hh
  (fun _ ha i hi=>joint_le ss.scale.large (hd i hi) (hl i hi).lower (hl i hi).upper ha)
 have hu:=(mul_le_mul_of_nonneg_right (sub_le_sub sd.minimum (le_refl minCut))
  (sum_nonneg hh)).trans hk
 rcases max_choice (0:ℚ) (1-minCut*∑i∈U,jointShare E i (dim i) (ω i)) with h|h <;>
  rw[h] at hu<;>norm_num[minCut,start,Dual.val,Dual.unit,Certificate.rat] at hu <;>
  linarith only[hu]

def jointPrice:ℚ:=251140095/100000000*Census.scale
theorem joint_point(ss:Survey N G C E p tab)(sd:Schedule p c E)(hP:P.IsPrime):
  1≤jointPrice*jointShare E P 0 middle:=by
 have hh:1≤area5 P 0:=by simpa[area5] using wide_ge hP
 have hn:=house_pos
 have he:=ss.scale.large
 have hp:0<jointPrice:=by norm_num[jointPrice,Census.scale]
 have hd:0<width5 0 middle:=width5_pos le_rfl 0
 rw[jointShare,ite_eq_left rfl,one_mul,fiveCost,div_mul_eq_mul_div,←mul_div_assoc,
  le_div_iff₀ (by positivity),one_mul]
 refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le sd.high _) hn.le) ?_
 apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hd.le) hp.le)
 norm_num[width5,house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,jointPrice,
  lastAt,middle,start,Dual.val,Dual.unit,Certificate.rat,Census.scale]

theorem joint_line(ss:Survey N G C E p tab)(sd:Schedule p c E)
  (hP:dim P=1)(ht:middle≤τ):
  curveLoss P τ≤jointPrice*jointShare E P 1 τ:=by
 apply(curve_debit hP ht).trans
 have hn:=house_pos
 have he:=ss.scale.large
 rw[jointShare,ite_eq_right (by decide:¬(1:ℕ)=0),fiveCost,div_mul_eq_mul_div (area5 P 1),
  ←mul_div_assoc,←mul_div_assoc,le_div_iff₀ (by positivity),mul_right_comm,
  ←mul_assoc jointPrice]
 apply mul_le_mul_of_nonneg_right _ (mul_nonneg (area5_nn _ _) (width5_pos ht _).le)
 have hh:=last_lt.trans (start_lt.trans (middle_lt.trans stop_lt))
 apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ he.le sd.high _) hn.le) (div_nonneg (by norm_num) (sub_pos.mpr hh).le))
 norm_num[house,Dual.A,Dual.B,Dual.E₁,Dual.V,minCut,jointPrice,
  lastAt,start,Dual.val,Dual.unit,Certificate.rat,Census.scale]
end
section
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
def curveBill(I:Finset (Ideal R))(t:Ideal R→ℚ):=
 ∑J∈curvePart I,curveLoss J (t J)

end
end Iris71.Geo
end
end
end
end
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisRadialSmall -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def tinyFee:ℕ→ℕ→ℕ
 | 2,2=>19
 | 3,2=>57
 | 3,3=>40
 | 4,3=>168
 | 4,4=>172
 | 5,3=>6515
 | 5,4=>3275
 | _,_=>0
def TinyPrice:Prop:=
 ∀{P:Ideal R} {c:Phase} {z:Entry} {E:ℚ} {F:R} {H:Raw}
  {g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}
  {ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
  {k:ℕ},
  Host c E P true z g s t Γ h I D sh cv →
  ((c=Dual.first∧E=E₁)∨(c=Dual.second∧E=E₂)) →
  dim (planeIdeal P)=3→ PlaneLaw P F 1→InGraph P F H →
  1≤planeA F→1≤planeB F→planeA F≤11000→planeB F≤2000 →
  k∈([1,2,3,4,6,10,16,26,44,70]:List ℕ) →
  planeA F≤500*k→planeB F≤20*k →
  0<tinyFee (planeX F) (planeY F) →
  Γ.card≤tinyFee (planeX F) (planeY F)*k^2*10^12
end Iris71.Geo.Radial
end
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:Decoders}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:Catalog}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→ Sheet}{cv:κ→ Curve}
namespace Radial

/- IrisAxisVote -/
section
def family(x y b:ℕ):Family:=
 if y≥2∨x≥6 then .full
 else if x=5 then .weak
 else if b≥6 then .front else .base
def floorG(E:ℚ)(x y:ℕ):=E*Plane.fee θ x y
def floorH(E:ℚ)(x y b:ℕ):=
 floorG E x y/2+E*Plane.a θ*b/(2*Dual.B)
def floorJ(E:ℚ)(x y a:ℕ):=
 floorG E x y/2+E*Plane.a θ*a/(2*Dual.A)
structure Vote(row:Axis) (E:ℚ) (x y a b:ℕ) (N:ℚ):Prop where
 cls:row.family=family x y b
 G:val row.G≤floorG E x y
 H:val row.H≤floorH E x y b
 J:val row.J≤floorJ E x y a
 g:val row.g*N≤floorG E x y
 h:val row.h*N≤floorH E x y b
 j:val row.j*N≤floorJ E x y a
 paid:row.z=0∨(Plane.fee θ x y/θ+1≤row.tick∧val row.z*N≤Dual.B*Plane.fee θ x y)
def Voting(D₁:Catalog)(E:ℚ)(lo hi:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {g:Decoders} {s:K}
  {t Γ:Finset K}{h:ℕ}{N:ℚ},
  Packet g s t h→lo≤h→h≤hi→Γ⊆t→On g s P Γ →
  PlaneLaw P F 1→InGraph P F H→TwoLight P →
  1≤planeY F→(planeY F≤2→4≤planeX F) →
  1≤planeA F→1≤planeB F→planeA F≤11000→planeB F≤2000 →
  0≤N→N≤251→N*Census.scale≤Γ.card →
  (planeX F=4→planeY F=1→planeB F≤30 →
    Γ.card≤342500*(2130706433*planeB F+30100)) →
  (3≤planeY F→0<tinyFee (planeX F) (planeY F) →
    Γ.card≤402820*(2130706433*planeB F+30100)) →
  ∃i<D₁.size,Vote (D₁.item i) E (planeX F) (planeY F) (planeA F) (planeB F) N
def FirstVote:=Voting Dual.Data.catalog880 E₁ 980 1514
def SecondVote:=Voting Dual.Data.catalog1080 E₂ 1515 5433
end

/- IrisAxisTicket -/
section
structure Ticket where
 x:ℕ
 y:ℕ
 al:ℕ
 ah:ℕ
 bl:ℕ
 bh:ℕ
 rate:ℕ
def Ticket.Valid(r:Ticket)(lo hi:ℕ):Prop:=
 ∀{P:Ideal R} {F:R} {H:Raw} {g:Decoders} {s:K}
  {t Γ:Finset K}{h:ℕ}{N:ℚ},
  Packet g s t h→lo≤h→h≤hi→Γ⊆t→On g s P Γ →
  PlaneLaw P F 1→InGraph P F H→TwoLight P →
  planeX F=r.x→planeY F=r.y →
  r.al≤planeA F→planeA F≤r.ah→ r.bl≤planeB F→planeB F≤r.bh →
  0≤N→N≤251→N*Census.scale≤Γ.card →
  (planeX F=4→planeY F=1→planeB F≤30 →
    Γ.card≤342500*(2130706433*planeB F+30100)) →
  (3≤planeY F→0<tinyFee (planeX F) (planeY F) →
    Γ.card≤402820*(2130706433*planeB F+30100)) →
  N≤val r.rate
structure Book where
 size:ℕ
 row:ℕ→Ticket
def Book.Valid(b:Book)(lo hi:ℕ):Prop:= ∀i<b.size,(b.row i).Valid lo hi
end
end Radial
end Iris71.Geo
end
end
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable{u v:Ticket}{b:Book}{x y a k m n d i j:ℕ}
variable{E N:ℚ}{r:Axis}{C:Catalog}

/- AtlasVoteLink71 -/
section
def firstColumn(y:ℕ):ℕ:=if y≤2 then 4 else y
structure Site(x y a k:ℕ):Prop where
 x0:firstColumn y≤x
 x1:x+2*y≤18
 y0:1≤y
 y1:y≤5
 a0:1≤a
 a1:a≤11000
 k0:1≤k
 k1:k≤2000
def Ticket.nextTo(u v:Ticket):Bool:=
 decide ((u.y=v.y∧u.x=v.x∧u.al=v.al∧u.ah=v.ah∧v.bl=u.bh+1) ∨
  (u.bh=2000∧v.bl=1 ∧
   ((u.y=v.y∧u.x=v.x∧v.al=u.ah+1) ∨
    (u.ah=11000∧v.al=1 ∧
     ((u.y=v.y∧v.x=u.x+1) ∨
     (u.x+2*u.y=18∧v.y=u.y+1∧v.x=firstColumn v.y))))))
def Ticket.beginAt(u:Ticket):Bool:=
 decide (u.y=1∧u.x=4∧u.al=1∧u.bl=1)
def Ticket.endAt(u:Ticket):Bool:=
 decide (u.y=5∧u.x+2*u.y=18∧u.ah=11000∧u.bh=2000)
def Ticket.pending(u:Ticket)(x y a k:ℕ):Prop:=
 u.y<y∨(u.y=y∧(u.x<x∨(u.x=x∧u.al≤a∧(u.ah<a∨u.bl≤k))))
def Ticket.covers(u:Ticket)(x y a k:ℕ):Prop:=
 x=u.x∧y=u.y∧u.al≤a∧a≤u.ah∧u.bl≤k∧k≤u.bh
theorem Site.start(p:Site x y a k)(h:u.beginAt=true):u.pending x y a k:=by
 obtain⟨r,s,t,w⟩:=of_decide_eq_true h
 have hx:=p.x0
 have ha:=p.a0
 have hk:=p.k0
 have hy:=p.y0
 unfold firstColumn at hx
 unfold Ticket.pending
 split at hx<;>omega
theorem Site.stop(p:Site x y a k)(h:u.endAt=true)(he:u.pending x y a k):
  u.covers x y a k:=by
 obtain⟨r,s,t,w⟩:=of_decide_eq_true h
 have hx:=p.x1
 have ha:=p.a1
 have hk:=p.k1
 have hy:=p.y1
 unfold Ticket.pending at he
 unfold Ticket.covers
 omega
theorem Site.step(p:Site x y a k)(h:u.nextTo v=true)(he:u.pending x y a k)
  (hn:¬ u.covers x y a k):v.pending x y a k:=by
 have ha:=p.a0
 have ha':=p.a1
 have hk:=p.k0
 have hk':=p.k1
 unfold Ticket.pending at he ⊢
 unfold Ticket.covers at hn
 rcases of_decide_eq_true h with h|⟨h₁,h₂,h|⟨h₃,h₄,h|⟨a₀,b₀,c₀⟩⟩⟩
 · omega
 · omega
 · omega
 have hx:=p.x1
 by_cases h':v.y=y
 · rw[h'] at c₀
   have:=p.x0
   omega
 omega
end

/- AtlasVoteCover71 -/
section
def Book.linked(b:Book):Bool:=
 decide (0<b.size) && (b.row 0).beginAt && (b.row (b.size-1)).endAt &&
  allN (b.size-1) (fun i=>(b.row i).nextTo (b.row (i+1)))
theorem Book.cover(h:b.linked=true)(p:Site x y a k):
  ∃i<b.size,(b.row i).covers x y a k:=by
 simp only[linked,Bool.and_eq_true,decide_eq_true_eq,allN_eq] at h
 obtain⟨⟨⟨hn,h₀⟩,hf⟩,hs⟩:=h
 by_contra! he
 have hu:∀i<b.size,(b.row i).pending x y a k:=by
  intro i hi
  induction i with
  | zero=>exact p.start h₀
  | succ i ih=>
   exact p.step (hs i (by omega)) (ih (by omega)) (he i (by omega))
 exact he _ (by show b.size-1<b.size;omega) (p.stop hf (hu _ (by omega)))
theorem Ticket.covers.cls(hc:u.covers x y a k)
  (hf:family u.x u.y u.bl=family u.x u.y u.bh):
  family x y k=family u.x u.y u.bl:=by
 obtain⟨rfl,rfl,_,_,hk,hk'⟩:=hc
 unfold family at *
 by_cases h:u.y≥2∨u.x≥6
 · simp[h]
 simp only[ite_eq_right h] at *
 by_cases h₅:u.x=5
 · simp[h₅]
 simp only[ite_eq_right h₅] at *
 split_ifs at *<;>first | rfl | contradiction | omega
end

/- AtlasVoteRat71 -/
section
def entryOK(fixed unitCost rate top bottom:ℕ):Bool:=
 decide (max (fixed*Dual.unit) (unitCost*rate)*bottom≤top*Dual.unit^2)
theorem entryOK_spec{f z:ℕ}(hc:entryOK f z n m d=true)(hd:0<d):
  val f≤(m:ℚ)/d∧val z*val n≤(m:ℚ)/d:=by
 have hu:=Dual.unit_pos
 have h₀:=of_decide_eq_true hc
 have h₁:=(Nat.mul_le_mul_right d (le_max_left ..)).trans h₀
 have h₂:=(Nat.mul_le_mul_right d (le_max_right ..)).trans h₀
 have ha:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.le_of_mul_le_mul_right
  (show f*d*Dual.unit≤ m*Dual.unit*Dual.unit by
   rw[mul_right_comm,mul_assoc m,←sq]
   exact h₁) hu)
 have hb:=Nat.cast_le (α:=ℚ) |>.mpr h₂
 push_cast at ha hb
 unfold val rat
 constructor
 · exact(div_le_div_iff₀ (by positivity) (by positivity)).mpr ha
 rw[div_mul_div_comm]
 exact(div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rw[←sq];exact hb)
def numeratorF(x y:ℕ):=28896*x+59128*y
def numeratorSide(x y s b:ℕ):=2*s*numeratorF x y+28896*147152*b
def denominatorSide(s:ℕ):=4*88024*s
theorem fee_num(x y:ℕ):Plane.fee θ x y=(numeratorF x y:ℚ)/88024:=by
 unfold Plane.fee θ numeratorF
 push_cast
 ring
theorem g_num(n d x y:ℕ):
  floorG ((n:ℚ)/d) x y=(↑(n*numeratorF x y):ℚ)/↑(d*88024):=by
 rw[floorG,fee_num,div_mul_div_comm]
 push_cast
 rfl
theorem h_num(n d x y k:ℕ):
  floorH ((n:ℚ)/d) x y k =
   (↑(n*numeratorSide x y 277200 k):ℚ)/↑(d*denominatorSide 277200):=by
 unfold floorH floorG Plane.fee Plane.a θ B numeratorSide numeratorF denominatorSide
 push_cast
 ring
theorem j_num(n d x y a:ℕ):
  floorJ ((n:ℚ)/d) x y a =
   (↑(n*numeratorSide x y 3612000 a):ℚ)/↑(d*denominatorSide 3612000):=by
 unfold floorJ floorG Plane.fee Plane.a θ A numeratorSide numeratorF denominatorSide
 push_cast
 ring
end

/- AtlasVoteVerify71 -/
section
def rowValid(r:Axis)(u:Ticket)(n d:ℕ):Bool:=
 decide (r.family=family u.x u.y u.bl∧family u.x u.y u.bl=family u.x u.y u.bh) &&
 entryOK r.G r.g u.rate (n*numeratorF u.x u.y) (d*88024) &&
 entryOK r.H r.h u.rate (n*numeratorSide u.x u.y 277200 u.bl) (d*denominatorSide 277200) &&
 entryOK r.J r.j u.rate (n*numeratorSide u.x u.y 3612000 u.al) (d*denominatorSide 3612000) &&
 (decide (r.z=0) ||
  (decide (numeratorF u.x u.y+28896≤r.tick*28896) &&
   entryOK 0 r.z u.rate (277200*numeratorF u.x u.y) (88024*88024)))
theorem rowValid_vote(h:rowValid r u n d=true)(hd:0<d):
  Vote r (↑n/d) u.x u.y u.al u.bl (val u.rate) ∧
  family u.x u.y u.bl=family u.x u.y u.bh:=by
 simp only[rowValid,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨⟨hc,hf⟩,hg⟩,hh⟩,hj⟩,hz⟩:=h
 have hg':=entryOK_spec hg (by positivity)
 have hh':=entryOK_spec hh (by unfold denominatorSide;positivity)
 have hj':=entryOK_spec hj (by unfold denominatorSide;positivity)
 rw[←g_num] at hg'
 rw[←h_num] at hh'
 rw[←j_num] at hj'
 refine⟨⟨hc,hg'.1,hh'.1,hj'.1,hg'.2,hh'.2,hj'.2,?_⟩,hf⟩
 rcases hz with hz|⟨hz,hk⟩
 · exact .inl hz
 refine .inr ⟨?_,?_⟩
 · rw[fee_num]
   have h₀:=Nat.cast_le (α:=ℚ) |>.mpr hz
   norm_num[θ] at h₀ ⊢
   linarith only[h₀]
 have he:=(entryOK_spec hk (by decide)).2
 rw[fee_num,B,div_mul_div_comm]
 push_cast at he
 norm_num
 exact he
end

/- AtlasVoteCertified71 -/
section
def Book.certified(b:Book)(C:Catalog)(n d:ℕ)(idx:ℕ→ℕ):Bool:=
 b.linked && allN b.size (fun i=>
  decide (idx i<C.size) && rowValid (C.item (idx i)) (b.row i) n d)
/-- At degree six on both axes, the usual width argument still gives a
payment. On the wider phase this payment extends through weighted degree 22. -/
def smallEdgeRow:Ticket:=⟨6,6,1,1,1,1,25100000000⟩
def smallGuardRow(wide:Bool):Ticket:=⟨if wide then 21 else 17,1,1,1,1,1,25100000000⟩
def edgeRow:Ticket:=⟨6,6,1,1,1,1,26500000000⟩
def guardRow(wide:Bool):Ticket:=⟨if wide then 21 else 17,1,1,1,1,1,26500000000⟩
def Outside(C:Catalog)(n d j e:ℕ):Bool:=
 decide (j<C.size) && rowValid (C.item j) (smallGuardRow (C.item e).wide) n d && decide ((C.item j).z=0) &&
 decide (e<C.size) && rowValid (C.item e) smallEdgeRow n d
theorem Book.gather{idx:ℕ→ℕ}(hc:b.certified C n d idx=true)(hd:0<d)
  (p:Site x y a k):
  ∃i<b.size, ∃j<C.size,(b.row i).covers x y a k ∧
   Vote (C.item j) ((n:ℚ)/d) (b.row i).x (b.row i).y
    (b.row i).al (b.row i).bl (val (b.row i).rate) ∧
   (C.item j).family=family x y k:=by
 simp only[certified,Bool.and_eq_true,allN_eq] at hc
 obtain⟨hl,hu⟩:=hc
 obtain⟨i,hi,hs⟩:=Book.cover hl p
 obtain⟨hq,hr⟩:=hu i hi
 obtain⟨hv,hf⟩:=rowValid_vote hr hd
 exact⟨i,hi,_,of_decide_eq_true hq,hs,hv,hv.cls.trans (hs.cls hf).symm⟩
end

/- AtlasVoteWide71 -/
section
variable{x' y' a' k':ℕ}{N':ℚ}
theorem Vote.relax(h:Vote r E x' y' a' k' N')(he:0≤E)
  (hp:r.family=family x y k)
  (hf:Plane.fee θ x' y'≤Plane.fee θ x y)(ha:a'≤a)(hk:k'≤k)(hn:N≤N')
  (hz:r.z=0∨Plane.fee θ x y≤Plane.fee θ x' y'∨Plane.fee θ x y/θ+1≤r.tick):Vote r E x y a k N:=by
 have hg:floorG E x' y'≤floorG E x y:=mul_le_mul_of_nonneg_left hf he
 have hq:=div_le_div_of_nonneg_right hg (by norm_num:(0:ℚ)≤2)
 have hu:=mul_nonneg he Dual.slope.ap.le
 have hh:floorH E x' y' k'≤floorH E x y k:=
  add_le_add hq (div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hu)
   (mul_pos (by norm_num) Dual.B_pos).le)
 have hj:floorJ E x' y' a'≤floorJ E x y a:=
  add_le_add hq (div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) hu)
   (mul_pos (by norm_num) Dual.A_pos).le)
 refine⟨hp,h.G.trans hg,h.H.trans hh,h.J.trans hj,
  (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.g.trans hg),
  (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.h.trans hh),
  (mul_le_mul_of_nonneg_left hn (val_nn _)).trans (h.j.trans hj),?_⟩
 rcases h.paid with hz'|⟨h₁,h₂⟩
 · exact .inl hz'
 rcases hz with hz'|hz'
 · exact .inl hz'
 have hb:Plane.fee θ x y/θ+1≤r.tick:=by
  rcases hz' with hz'|hz'
  · exact(add_le_add_left (div_le_div_of_nonneg_right hz' Dual.slope.pos.le) _).trans h₁
  exact hz'
 exact .inr ⟨hb,(mul_le_mul_of_nonneg_left hn (val_nn _)).trans
  (h₂.trans (mul_le_mul_of_nonneg_left hf Dual.B_pos.le))⟩
end
end Iris71.Geo.Radial
end
end
end
section
set_option autoImplicit false
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
/- IrisVerticalSweep -/
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical
open scoped Classical
variable{D N F Q J:R}{G:Root F}
variable{i j k m n s u A B d w:ℕ}
def verticalLimits(x y a b d w A B j τ:ℕ):=
 widths x y a b (d-j+(x-1)*(τ-j)) (w-2*j+(y-1)*(τ-j))
  (A+a*(τ-j)) (B+b*(τ-j))
theorem Law.vertical_sweep(p:Law F J N D G)(h:Dims Q d w A B)(hn:¬F∣Q)
  (hsmall:w/2<p7000)
  (hj:(vertical F Q).rootMultiplicity G=j)(hu:s≤u)
  (hm:s*(i+j)+u*(m-1)<n):
  ∃f:MvPolynomial (Fin 3) Ω,f≠0 ∧
   (∀l,degreeOf l f≤verticalLimits (planeX F) (planeY F) (planeA F) (planeB F) d w A B j (vertical F Q).natDegree l) ∧
   ∀z,Regular F J D z→ WOrd (loadWeights u s) z (F^i*Q) n →
    f∈thick (basePoint z) m:=by
 let _:Fact (Irreducible (plane F)):=⟨p.irred⟩
 have hv:vertical F Q≠0:=fun h=>hn (vertical_dvd p.prime p.free p.balance.positive h)
 have hd:degreeOf 2 Q≤d:=MvPolynomial.degreeOf_le_iff.mpr fun e he=>by
  have:=(h e he).1
  omega
 have hk:(vertical F Q).natDegree≤ min (w/2) d:=
  Polynomial.natDegree_map_le.trans ((unpack_degree 2 Q).trans (le_min h.bound hd))
 obtain⟨q,hq,he,hq'⟩:=normal_coeff hv (le_refl _) hj
 have hr:=p.balance.cap h hq (by omega) (by omega)
  (show q.natDegree≤j+((vertical F Q).natDegree-j) by omega)
 have hc:=sweep_bound p.irred.ne_zero (plane_degree p.free) p.balance.ordered (plane_cap p.free) hr
 obtain⟨f,hf,hd,ho⟩:=hc.eliminate (sweep_ne _ p.irred
  (mul_ne_zero (pow_ne_zero _ p.bottom_ne) he))
 refine⟨f,hf,hd,?_⟩
 intro z hz hl
 exact ho _ _ (sweep_order p.irred.ne_zero (plane_cap p.free) hr
  (p.visit hz h.bound hq (by omega) (factorial_ne (by omega))
   (hz.order p.prime.ne_zero hu hl hm _) _))
end Iris71.Geo.Radial
end
end

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasVoteResult71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Iris71.Dual Iris71.Certificate
variable{u v:Ticket}{b:Book}{x y a k m n d i j:ℕ}
variable{E N:ℚ}{r:Axis}{C:Catalog}
variable{lo hi:ℕ}
end Iris71.Geo.Radial
end
end
section
set_option maxHeartbeats 1250000
section
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}

/- IrisRadialSpace -/
section
structure Tray where
 x:ℕ
 y:ℕ
 a:ℕ
 b:ℕ
 A:ℕ
 B:ℕ
def tray(F:R)(A B:ℕ):Tray:=
 ⟨planeX F,planeY F,planeA F,planeB F,A,B⟩
abbrev Vector5:=Fin 5 →₀ ℕ
def allowed(q:Tray)(i j:ℕ)(e:Vector5):Prop:=
 e 0+e 1+e 2+q.x*i+j≤88021 ∧
 e 1+2*e 2+q.y*i+2*j≤28892 ∧
 e 3+q.a*i<q.a*q.A∧e 4+q.b*i<q.b*q.B
def bin(q:Tray)(i j:ℕ):System:=
 restrictSupport Ω {e | allowed q i j e}
variable{q:Tray}{e:Vector5}
theorem mem_bin:Q∈bin q i j↔ ∀e∈Q.support,allowed q i j e:=by
 rw[bin,mem_restrictSupport_iff]
 exact⟨fun h e he=>h he,fun h _ he=>h _ he⟩
instance bin_finite (q:Tray) (i j:ℕ):Module.Finite Ω (bin q i j):=by
 have:=(box_good slots Ω 88021 28892 ![q.a*q.A,q.b*q.B]).2
 apply Submodule.finiteDimensional_of_le (S₂:=boxSpace slots Ω 88021 28892 ![q.a*q.A,q.b*q.B])
 intro Q hQ
 rw[boxSpace,mem_restrictSupport_iff]
 intro e he
 obtain⟨h₁,h₂,h₃,h₄⟩:=mem_bin.mp hQ _ he
 refine⟨show e 0+e 1+e 2≤88021 by omega,show e 1+2*e 2≤28892 by omega,?_⟩
 intro k;fin_cases k
 · exact(Nat.le_add_right (e 3) _).trans h₃.le
 exact(Nat.le_add_right (e 4) _).trans h₄.le
theorem mem_bin_weight(hn:Q≠0):
  Q∈bin q i j↔wt (jetF slots) Q+q.x*i+j≤88021 ∧
   wt (idxF slots) Q+q.y*i+2*j≤28892 ∧
   degreeOf 3 Q+q.a*i<q.a*q.A∧degreeOf 4 Q+q.b*i<q.b*q.B:=by
 rw[mem_bin]
 constructor
 · intro h
   have he:=support_nonempty.mpr hn
   obtain⟨u,hu,eu⟩:=exists_mem_eq_sup _ he (jetF slots)
   obtain⟨v,hv,ev⟩:=exists_mem_eq_sup _ he (idxF slots)
   obtain⟨s,hs,es⟩:=exists_mem_eq_sup _ he (fun e:Vector5=>e 3)
   obtain⟨t,ht,et⟩:=exists_mem_eq_sup _ he (fun e:Vector5=>e 4)
   rw[wt,eu,wt,ev,degreeOf_eq_sup,es,degreeOf_eq_sup,et]
   exact⟨(h u hu).1,(h v hv).2.1,(h s hs).2.2.1,(h t ht).2.2.2⟩
 rintro ⟨hx,hy,ha,hb⟩ e he
 exact⟨le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=jetF slots) he) _) _) hx,
  le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_sup (f:=idxF slots) he) _) _) hy,
  lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 3 he) _) ha,
  lt_of_le_of_lt (Nat.add_le_add_right (monomial_le_degreeOf 4 he) _) hb⟩
theorem mul_bin(p:PlaneLaw P F d):
  F*Q∈bin (tray F A B) i j↔Q∈bin (tray F A B) (i+1) j:=by
 by_cases h:Q=0
 · simp[h]
 rw[mem_bin_weight (mul_ne_zero p.prime.ne_zero h),mem_bin_weight h,wt,wt,
  sup_weight_mul_field _ (jetF_add slots) p.prime.ne_zero h,
  sup_weight_mul_field _ (idxF_add slots) p.prime.ne_zero h,
  degreeOf_mul_eq p.prime.ne_zero h,degreeOf_mul_eq p.prime.ne_zero h]
 simp only[tray,planeX,planeA,planeB,wt,Nat.mul_succ]
 have hi:=p.index
 unfold wt at hi
 omega
end
section
variable{q:Tray}{e:Vector5}{U:System}

/- IrisRadialSplit -/
section
def fringe(q:Tray)(i j:ℕ):System:=
 bin q i 0⊓restrictSupport Ω {e | e 2<j}
def times(Q:R)(U:System):System:=U.map (LinearMap.mulLeft Ω Q)
instance fringe_finite (q:Tray) (i j:ℕ):Module.Finite Ω (fringe q i j):=
 Submodule.finiteDimensional_of_le (show fringe q i j≤bin q i 0 from inf_le_left)
instance times_finite (Q:R) (U:System) [Module.Finite Ω U]:Module.Finite Ω (times Q U):=
 inferInstanceAs (Module.Finite Ω (U.map (LinearMap.mulLeft Ω Q)))
theorem rank_times(h:Q≠0)(U:System):finrank Ω (times Q U)=finrank Ω U:=
 (Submodule.equivMapOfInjective (LinearMap.mulLeft Ω Q)
  (fun _ _ he=>mul_left_cancel₀ h he) U).finrank_eq.symm
theorem low_degree(hn:Q≠0)(h:Q∈fringe q i j):degreeOf 2 Q<j:=by
 rw[degreeOf_eq_sup]
 obtain⟨u,hu,eu⟩:=exists_mem_eq_sup _ (support_nonempty.mpr hn) (fun e:Vector5=>e 2)
 rw[eu]
 exact(mem_restrictSupport_iff Ω).mp h.2 hu
theorem cut_disjoint(q:Tray)(i j:ℕ)(U:System):
  fringe q i j⊓times (MvPolynomial.X 2^j) U= ⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨h,Q,hQ,rfl⟩
 by_cases hn:MvPolynomial.X 2^j*Q=0
 · exact hn
 have he:=low_degree hn h
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
  degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X,ite_eq_left rfl,mul_one] at he
 omega
theorem allowed_step:
  allowed q i 0 (e+Finsupp.single 2 j)↔allowed q i j e:=by
 simp[allowed]
 omega
theorem mono_bin(h:allowed q i j e)(c:Ω):monomial e c∈bin q i j:=by
 intro d hd
 have:=support_monomial_subset hd
 rwa[mem_singleton.mp this]
theorem split_jet(q:Tray)(i j:ℕ):
  fringe q i j⊔times (MvPolynomial.X 2^j) (bin q i j)=bin q i 0:=by
 apply le_antisymm
 · refine sup_le inf_le_left ?_
   rintro _ ⟨Q,hQ,rfl⟩
   rw[LinearMap.mulLeft_apply,as_sum Q,Finset.mul_sum]
   apply Submodule.sum_mem
   intro e he
   rw[mul_comm,←monomial_add_single]
   exact mono_bin (allowed_step.mpr (mem_bin.mp hQ e he)) _
 intro Q hQ
 rw[as_sum Q]
 apply Submodule.sum_mem
 intro e he
 have ha:=mem_bin.mp hQ e he
 by_cases hl:e 2<j
 · refine Submodule.mem_sup_left ⟨mono_bin ha _,(mem_restrictSupport_iff Ω).mpr ?_⟩
   intro d hd
   rwa[mem_singleton.mp (support_monomial_subset hd)]
 apply Submodule.mem_sup_right
 let e':=e-Finsupp.single 2 j
 have hd:e'+Finsupp.single 2 j=e:=tsub_add_cancel_of_le
  (Finsupp.single_le_iff.mpr (le_of_not_gt hl))
 have h':allowed q i j e':=allowed_step.mp (by rwa[hd])
 refine⟨_,mono_bin h' (Q.coeff e),?_⟩
 rw[LinearMap.mulLeft_apply,mul_comm,←monomial_add_single,hd]
end

/- IrisRadialRank -/
section
def successive(U:System)(F:R)(i:ℕ):=U.comap (LinearMap.mulLeft Ω (F^i))
theorem success_zero(U:System)(F:R):successive U F 0=U:=by
 ext x;change F^0*x∈U↔x∈U;simp
theorem success_step:
  Q∈successive U F (i+1)↔F*Q∈successive U F i:=by
 change F^(i+1)*Q∈U↔F^i*(F*Q)∈U
 rw[pow_succ,mul_assoc]
theorem success_le(p:PlaneLaw P F d)(hu:U≤bin (tray F A B) 0 0)(i:ℕ):
  successive U F i≤bin (tray F A B) i 0:=by
 induction i with
 | zero=>rwa[success_zero]
 | succ i ih=>exact fun _ h=>(mul_bin p).mp (ih (success_step.mp h))
theorem Law.root_le(p:Law F J N D G)(h:¬F∣Q):
  (vertical F Q).rootMultiplicity G≤degreeOf 2 Q:=by
 let _:Fact (Irreducible (plane F)):=⟨p.irred⟩
 have hn:vertical F Q≠0:=fun he=>h (vertical_dvd p.prime p.free p.balance.positive he)
 obtain⟨q,_,_,hl⟩:=normal_coeff (v:=G) hn
  (Polynomial.natDegree_map_le.trans (unpack_degree 2 Q)) rfl
 exact(Nat.le_add_right _ _).trans hl
theorem Law.root_degree(p:Law F J N D G)(h:¬F∣Q):
  (vertical F Q).rootMultiplicity G≤(vertical F Q).natDegree:=by
 let _:Fact (Irreducible (plane F)):=⟨p.irred⟩
 have hn:vertical F Q≠0:=fun he=>h (vertical_dvd p.prime p.free p.balance.positive he)
 obtain⟨q,_,_,hl⟩:=normal_coeff (v:=G) hn (le_refl _) rfl
 exact(Nat.le_add_right _ _).trans hl

/- The low-degree fringe is taken modulo F. It suffices to control the degree
of the image in the vertical polynomial ring, before evaluating at the root. -/
theorem Law.success_inter(p:Law F J N D G)(V:System)
  (hj:∀Q∈successive U F i, ¬F∣Q→j≤(vertical F Q).natDegree):
  (fringe q i j⊔times F V)⊓successive U F i≤times F (successive U F (i+1)):=by
 rintro Q ⟨h,hq⟩
 suffices F∣Q by
  obtain⟨Q,rfl⟩:=this
  exact⟨Q,success_step.mpr hq,rfl⟩
 by_contra hn
 obtain⟨L,hl,_,⟨Q',_,rfl⟩,he⟩:=Submodule.mem_sup.mp h
 change L+F*Q'=Q at he
 have hd:¬F∣L:=fun h=>hn (he ▸ dvd_add h (dvd_mul_right ..))
 have hv:vertical F F=0:=by
  have hr:residue F F=0:=AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  rw[vertical_free F p.free,hr,map_zero]
 have ht:=hj Q hq hn
 rw[←he,map_add,map_mul,hv,zero_mul,add_zero] at ht
 exact(low_degree (show L≠0 by rintro rfl;exact hd (dvd_zero _)) hl).not_ge (ht.trans (Polynomial.natDegree_map_le.trans (unpack_degree 2 L)))
theorem Law.success_rank(p:Law F J N D G)(l:PlaneLaw P F d)
  (hu:U≤bin (tray F A B) 0 0)
  (hj:∀Q∈successive U F i, ¬F∣Q→j≤(vertical F Q).natDegree):
  finrank Ω (successive U F i)+finrank Ω (bin (tray F A B) (i+1) j) ≤
   finrank Ω (successive U F (i+1))+finrank Ω (bin (tray F A B) i j):=by
 let q:=tray F A B
 let V:=times (MvPolynomial.X 2^j) (bin q (i+1) j)
 let T:=fringe q i j⊔times F V
 let L:=bin q i 0
 have hi:=success_le l hu i
 have hu₀:=Submodule.finiteDimensional_of_le hi
 have hu₁:=Submodule.finiteDimensional_of_le (success_le l hu (i+1))
 have h₀:times F V≤times (MvPolynomial.X 2^j) (bin q i j):=by
  rintro _ ⟨_,⟨Q,hQ,rfl⟩,rfl⟩
  exact⟨F*Q,(mul_bin l).mpr hQ,mul_left_comm ..⟩
 have h₁:T⊔successive U F i≤L:=sup_le
  ((sup_le_sup_left h₀ _).trans_eq (split_jet q i j)) hi
 have h₂:=Submodule.finrank_mono h₁
 have h₃:=Submodule.finrank_mono (p.success_inter (q:=q) V hj)
 have h₄:=Submodule.finrank_sup_add_finrank_inf_eq T (successive U F i)
 have h₅:=Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j) (times F V)
 have h₆:=Submodule.finrank_sup_add_finrank_inf_eq (fringe q i j)
  (times (MvPolynomial.X 2^j) (bin q i j))
 have h₇:=le_antisymm ((inf_le_inf_left (fringe q i j) h₀).trans_eq
  (cut_disjoint _ _ _ _)) bot_le
 rw[h₇,finrank_bot,add_zero,rank_times p.prime.ne_zero] at h₅
 have hw:(MvPolynomial.X 2:R)^j≠0:=pow_ne_zero _ (X_ne_zero _)
 rw[cut_disjoint,finrank_bot,add_zero,split_jet,rank_times hw] at h₆
 rw[rank_times p.prime.ne_zero] at h₃
 dsimp only[T,V,L,q] at *
 rw[rank_times hw] at h₅
 omega
end

/- IrisRadialEnvelope -/
section
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit

def knee134:ℚ:=13661/100000
def weight134(h:ℕ):ℚ:=(9920+h)/((134/1000)*p7000:ℚ)
def NarrowValue:Prop:=
 ∀{g:Decoders} {w:K} {t Γ:Finset K} {h d e m:ℕ}
  {f:MvPolynomial (Fin 2) Ω},
 Packet g w t h→980≤h→h≤5433→Γ⊆t →
 0< m→weight134 h*d≤(1/2:ℚ)*m→f≠0→degreeOf 0 f≤e→degreeOf 1 f≤d →
 (∀z∈Γ,f∈thick ![point g w z 3,point g w z 0] m) →
 (Γ.card:ℚ)*m^2≤cost (max knee134 (weight134 h*d/m))*d*e+(e+(d:ℚ))*m
structure Tangent where
 μ:ℚ
 α:ℚ
 β:ℚ
 L:ℚ
 c:ℚ
 t:ℚ
 e:ℚ
structure Fits(r:Tangent) (q:Tray) (h:ℕ):Prop where
 a:0<q.a
 b:0<q.b
 A:0<q.A
 B:0<q.B
 first:q.a*(q.y*q.A+28892+(2*q.y-1)*14446)<p7000
 second:q.b*q.B<p7000
 Lpos:0<r.L
 Lbound:(9920+h:ℚ)≤r.L*((129/1000)*p7000) ∨
  ((9920+h:ℚ)≤r.L*((134/1000)*p7000)∧r.L≤r.α ∧
   10000001≤4000000*(r.μ*r.β-1)*(r.α+r.L))
 ebound:(47294+h:ℚ)≤r.e*(3*h)
 α:0≤r.α
 β:0<r.β
 c:0≤r.c
 t:0≤r.t
 leading:1≤r.μ*r.β
 square:r.c-2*(r.μ*r.β-1)*r.t≤(r.μ*r.L-1/(p7000:ℚ))*r.β+r.α-8001/1000
 linear:(r.μ*r.β-1)*r.t^2-2*r.c*r.t≤8001/1000*r.α-4*r.L
 base:r.c*r.t^2≤4*r.L*r.α
 disc:89≤40*(r.μ*r.β-1)*(r.α+r.L)
 pole:r.β/p7000≤r.α+r.L
def envelope(r:Tangent)(q:Tray)(i j τ:ℕ):ℚ:=
 let x:ℚ:=q.x
 let y:ℚ:=q.y
 let k:=(τ:ℚ)-j
 let d:=y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*k
 let v:=y*q.B+28892+1-2*y*i-2*j+(2*y-1)*k
 i+(j:ℚ)+r.e*((r.L+r.α)*d+r.β*v)
def OrderPrice:Prop:=
 ∀{g:Decoders} {s:K} {t Γ:Finset K} {h n i A B d:ℕ}
  {P:Ideal R}{F Q:R}{G:Root F}{H:Raw}{r:Tangent},
  Packet g s t h→980≤h→h≤5433→Γ⊆t →
  PlaneLaw P F d→InGraph P F H→ Law F (jetH H) (topH H) (botH H) G →
  Fits r (tray F A B) h →
  (∀z∈Γ,Regular F (jetH H) (botH H) (point g s z)) →
  r.μ*p7000*planeB F<(Γ.card:ℚ) →
  Q∈successive (layers g s t h (planeA F*A) (planeB F*B) n) F i →
  ¬F∣Q→(n+1:ℚ)≤(3*h:ℚ)*envelope r (tray F A B) i ((vertical F Q).rootMultiplicity G) ((vertical F Q).natDegree)
def BadPrice:Prop:=
 ∀{g:Decoders} {s:K} {t Γ:Finset K} {h d:ℕ}
  {P:Ideal R}{F:R}{G:Root F}{H:Raw}{L:ℚ},
  Packet g s t h→980≤h→h≤5433→Γ⊆t →
  PlaneLaw P F d→InGraph P F H→ Law F (jetH H) (topH H) (botH H) G →
  TwoLight P→On g s P Γ→(∀z∈Γ, ¬Regular F (jetH H) (botH H) (point g s z)) →
  6*planeY F*planeA F<p7000→(9920+h:ℚ)≤L*((129/1000)*p7000) →
  L*badDegree (planeX F) (planeY F)<1 →
  let m:ℚ:=badDegree (planeX F) (planeY F)
  let k:ℚ:=badHeight (planeY F) (planeA F) (planeB F)
  (Γ.card:ℚ)≤(cost (L*m)*m+1)*k+m
end
end
end Iris71.Geo.Radial
end
end

/- AtlasRadCurve71 -/
section
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable{f q:MvPolynomial (Fin 2) Ω}
variable{m i j k n h d e:ℕ}{Δ Γ:Finset K}
variable{X₀:K→Fin 2→Ω}{z:K}{x:Fin 2→Ω}
variable{g:Decoders}{w:K}
variable{a b u v r c:ℚ}
theorem cost_eq{u:ℚ}(hu:u<1):
  cost u*(1-u)^2=max (89/10*(1-u)^2) (4+4001/1000*(1-u)):=by
 have hx:=sub_pos.mpr hu
 rw[cost,max_mul_of_nonneg _ _ (sq_nonneg _)]
 congr 1
 field_simp
<;>ring
theorem cost_pos(hu:u<1):0<cost u:=by
 exact lt_of_lt_of_le (by norm_num:(0:ℚ)<89/10) (le_max_left _ _)
theorem cost_lower(hu:0≤u)(hl:u<1):89/10≤cost u:=
 le_max_left _ _
theorem cost_curve(hu:u<1):
  4+4001/1000*(1-u)≤cost u*(1-u)^2:=by
 rw[cost_eq hu]
 exact le_max_right _ _
theorem cost_legacy(hn:0≤u)(hu:u<1):
  cost u*(1-u)^2≤4+5*(1-u):=by
 rw[cost_eq hu]
 apply max_le
 · nlinarith only[mul_nonneg hn (sub_nonneg.mpr hu.le),hn]
 · linarith only[hu]
structure Band(u c:ℚ):Prop where
 lower:0≤u
 upper:u<1
 openL:u<c
 base:2/3≤c
 peak:c<1
 ratio:(1-c)*cost u=2
 slope:(1-c)*(2+2*(u/(1-u)))≤c
theorem band(hu:0≤u)(hl:u<1):∃c,Band u c:=by
 have hp:=cost_pos hl
 have hq:=cost_lower hu hl
 have ht:=sub_pos.mpr hl
 let c:=1-2/cost u
 have hr:(1-c)*cost u=2:=by
  unfold c
  rw[sub_sub_cancel,div_mul_cancel₀ _ hp.ne']
 have ha:2/3≤c:=by nlinarith
 have hb:c<1:=by nlinarith
 have hh:(1-c)*2≤c*(1-u):=by
  have hk:=cost_curve hl
  have hs:2*(1-u)^2+4*(1-u)≤cost u*(1-u)^2:=by
   nlinarith only[hk,hu,hl,mul_nonneg hu ht.le]
  apply le_of_mul_le_mul_right _ (mul_pos hp ht)
  linarith only[hs,congrArg (fun z:ℚ=>z*(1-u)) hr,
   congrArg (fun z:ℚ=>z*(1-u)^2) hr]
 refine⟨c,hu,hl,?_,ha,hb,hr,?_⟩
 · nlinarith
 apply le_of_mul_le_mul_right _ ht
 rw[mul_assoc,add_mul,mul_assoc,div_mul_cancel₀ _ ht.ne']
 linarith only[hh]
theorem Band.pos(h₀:Band u c):0<c:=by linarith only[h₀.base]
theorem Band.under(h₀:Band u c)(hr:1≤r)(hi:c*r<1):u*r<1:=
 (mul_lt_mul_of_pos_right h₀.openL (by linarith:0<r)).trans hi
theorem Band.progression(h₀:Band u c)(hr:1≤r)(hi:c*r<1):
  (1-c*r)*cost (u*r)+2*r*(r-1)≤2:=by
 have hp:0<r:=by linarith
 have he:0<1-u:=sub_pos.mpr h₀.upper
 have hm:=h₀.under hr hi
 have hy:0≤r-1:=sub_nonneg.mpr hr
 have hd:0≤1-2*(r-1):=by linarith only[mul_le_mul_of_nonneg_right h₀.base hp.le,hi]
 let t:=(u/(1-u))*(r-1)
 have ht:0≤t:=mul_nonneg (div_nonneg h₀.lower he.le) hy
 have ht₁:(1-t)*(1-u)=1-u*r:=by
  unfold t
  field_simp
 <;>ring
 have hx:1-c*r≤(1-2*(r-1))*(1-c)*(1-t)^2:=by
  have hq:1-c*r≤(1-2*(r-1))*(1-c)*(1-2*t):=by
   have h':=mul_le_mul_of_nonneg_right h₀.slope hy
   have hk:=mul_nonneg (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hy) ht
   unfold t at hk ⊢
   linarith only[h',hk]
  exact hq.trans (mul_le_mul_of_nonneg_left (by nlinarith)
   (mul_nonneg hd (sub_nonneg.mpr h₀.peak.le)))
 have hh:(1-t)^2*cost (u*r)≤cost u:=by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos he)
  rw[mul_right_comm,←mul_pow,ht₁,mul_comm,cost_eq hm,cost_eq h₀.upper]
  have hz:1-u*r≤1-u:=by linarith only[mul_nonneg h₀.lower hy]
  exact max_le_max (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hm.le) hz 2)
   (by norm_num)) (by linarith only[hz])
 have hl:=mul_le_mul_of_nonneg_right hx (cost_pos hm).le
 rw[mul_assoc ((1-2*(r-1))*(1-c))] at hl
 have hk:=hl.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hd (sub_nonneg.mpr h₀.peak.le)))
 rw[mul_assoc,h₀.ratio] at hk
 nlinarith
theorem Band.power(h₀:Band u c)(hb:0<b)(hk:a≤b)(hl:c*b<a)
  (hv:v*a≤u*b):
  v<1∧a*(a-c*b)*cost v+2*b*(b-a)≤2*a^2:=by
 have ha:0<a:=(mul_pos h₀.pos hb).trans hl
 have he:1≤b/a:=(one_le_div ha).mpr hk
 have hc:c*(b/a)<1:=by
  rw[←mul_div_assoc,div_lt_one ha]
  exact hl
 have hm:v≤u*(b/a):=by
  rw[←mul_div_assoc]
  exact(le_div_iff₀ ha).mpr hv
 have hh:=h₀.under he hc
 have hq:=h₀.progression he hc
 have hv':=mul_le_mul_of_nonneg_left (cost_mono hm hh) (sub_nonneg.mpr hc.le)
 refine⟨hm.trans_lt hh,?_⟩
 have hx:=(add_le_add_left hv' _).trans hq
 field_simp at hx
 linarith only[hx]
end Iris71.Geo.Radial
end
end
section
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{g:Decoders}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}

/- AtlasRayCubic71 -/
section
variable{x y v:ℚ}
theorem Fits.flat_bound(p:Fits r q h)(hy:0≤y)(hx:0<x)
  (he:(r.μ*x-y/p7000)*x≤(89/10*y+x)*v):
  x≤(r.L+r.α)*y+r.β*v:=by
 have ha:=add_pos_of_pos_of_nonneg p.Lpos p.α
 have hd:89/10≤4*(r.μ*r.β-1)*(r.L+r.α):=by
  linarith only[p.disc]
 have hb:89/10*x*y≤(r.μ*r.β-1)*x^2+89/10*(r.L+r.α)*y^2:=by
  apply le_of_mul_le_mul_left _ ha
  linarith only[sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
 have hq:=mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
 have he':=mul_le_mul_of_nonneg_right he p.β.le
 apply le_of_mul_le_mul_left _ (show 0<89/10*y+x by positivity)
 simp only[div_eq_mul_inv] at hq he' hb ⊢
 linarith only[hb,hq,he']
theorem Fits.flat_balanced(p:Fits r q h)
  (hp:10000001≤4000000*(r.μ*r.β-1)*(r.α+r.L))(hy:0≤y)(hx:0<x)
  (he:(r.μ*x-y/p7000)*x≤(10000001/1000000*y+x)*v):
  x≤(r.L+r.α)*y+r.β*v:=by
 have ha:=add_pos_of_pos_of_nonneg p.Lpos p.α
 have hd:10000001/1000000≤4*(r.μ*r.β-1)*(r.L+r.α):=by
  linarith only[hp]
 have hb:10000001/1000000*x*y≤(r.μ*r.β-1)*x^2+10000001/1000000*(r.L+r.α)*y^2:=by
  apply le_of_mul_le_mul_left _ ha
  linarith only[sq_nonneg (x-2*(r.L+r.α)*y),mul_le_mul_of_nonneg_right hd (sq_nonneg x)]
 have hq:=mul_le_mul_of_nonneg_right p.pole (mul_nonneg hx.le hy)
 have he':=mul_le_mul_of_nonneg_right he p.β.le
 apply le_of_mul_le_mul_left _ (show 0<10000001/1000000*y+x by positivity)
 simp only[div_eq_mul_inv] at hq he' hb ⊢
 linarith only[hb,hq,he']
theorem Fits.cubic(p:Fits r q h)(hy:0≤y)(hx:0<x):
  0≤(r.μ*(x+r.L*y)-y/p7000)*x^2*r.β -
   ((8001/1000*x+4*r.L*y)*y+x^2)*(x-r.α*y):=by
 have ha:0≤((r.μ*r.β-1)*x+r.c*y)*(x-r.t*y)^2:=
  mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr p.leading) hx.le)
   (mul_nonneg p.c hy)) (sq_nonneg _)
 have hb:=mul_le_mul_of_nonneg_right p.square (show 0≤y*x^2 by positivity)
 have hc:=mul_le_mul_of_nonneg_right p.linear (show 0≤y^2*x by positivity)
 have hd:=mul_le_mul_of_nonneg_right p.base (show 0≤y^3 by positivity)
 simp only[div_eq_mul_inv] at hb ⊢
 linarith only[ha,hb,hc,hd]
theorem Fits.ceiling(p:Fits r q h)(hy:0≤y)(hx:0<x)
  (he:(r.μ*(x+r.L*y)-y/p7000)*x^2≤((8001/1000*x+4*r.L*y)*y+x^2)*v):
  x≤r.α*y+r.β*v:=by
 have hu:0<(8001/1000*x+4*r.L*y)*y+x^2:=by have:=p.Lpos;positivity
 apply le_of_mul_le_mul_left _ hu
 linarith only[p.cubic hy hx,mul_le_mul_of_nonneg_right he p.β.le]
end

/- AtlasRayBad71 -/
section
theorem radius_cap{u:ℚ}(hp:0< m)
  (hu:(9920+h:ℚ)≤u*((129/1000)*p7000)):
  radius h d m≤u*d/m:=by
 have h₀:0<(129/1000:ℚ)*p7000:=by unfold p7000;norm_num
 have h₁:0<(m:ℚ):=by positivity
 rw[radius,div_le_div_iff₀ (mul_pos h₀ h₁) h₁]
 linarith only[mul_le_mul_of_nonneg_right hu
  (show 0≤(d:ℚ)*m by positivity)]
theorem bad_price(v:ValuePrice):BadPrice:=by
 intro g s t Γ h d P F G H u pk hl hh hs p ig l ht on₀ nz ha hu hm
 obtain⟨f,hf,he,hd,hz⟩:=exception_bound p ig ht l ha
 have hr:radius h (badDegree (planeX F) (planeY F)) 1 ≤
   u*badDegree (planeX F) (planeY F):=by
  simpa using radius_cap (d:=badDegree (planeX F) (planeY F)) (m:=1) (by decide) hu
 have hc:=v pk hl hh hs (by decide:0<1) (hr.trans_lt hm) hf he hd
  (fun z he=>hz _ (seeds_eq g s z) (on₀ z he F p.mem) (on₀ z he (jetH H) ig.graph.law) (nz z he))
 simp only[Nat.cast_one,one_pow,mul_one] at hc
 dsimp only
 have hk:=mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (cost_mono hr hm)
   (Nat.cast_nonneg (α:=ℚ) (badDegree (planeX F) (planeY F))))
  (Nat.cast_nonneg (α:=ℚ) (badHeight (planeY F) (planeA F) (planeB F)))
 linarith only[hc,hk]
end
end Iris71.Geo.Radial
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
def SupplyPrice7101:Prop:=
 ∀{g:Decoders} {w:K} {t:Finset K} {h A B:ℕ},
 Packet g w t h→980≤h→h≤5433→0<A→ A<p7000→0<B→B<p7000 →
 ((57711357/100000000:ℚ)-162749920/(1000000*h) -
  (12814346/100000000)*(88021/A+88021/B))*(h*88021)*(A*B*15356474362984) ≤
  ∑i∈Finset.range (horizon h),(Module.finrank Ω (layers g w t h A B i):ℚ)
end Iris71.Geo.Radial
end
/- AtlasRayScale71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n τ:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}
open Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{g:Decoders}{s:K}{t Γ:Finset K}{h m:ℕ}
variable{H:Raw}{r:Tangent}
section
variable{M C v μ D E b l x:ℚ}
theorem cost_scale(hM:0<M)(hx:0<x)(he:M=x+l*D):
  (4/(1-l*D/M)^2+(4001/1000)/(1-l*D/M))*x^2=(8001/1000*x+4*l*D)*M:=by
 have h:1-l*D/M=x/M:=by
  field_simp
  linarith
 rw[h]
 field_simp
 linarith only[he]
theorem adjust(hd:0≤D)(hb:1≤b)(hM:0<M)(he:E≤p7000*b*v)
  (ht:μ*p7000*b*M^2≤C*D*E+(E+D)*M)(hc:0≤C):
  (μ*M-D/p7000)*M≤(C*D+M)*v:=by
 have hp:(0:ℚ)<p7000:=by unfold p7000;norm_num
 have hp':0<(p7000:ℚ)*b:=mul_pos hp (by linarith)
 have hv:C*D*E+(E+D)*M≤C*D*(p7000*b*v)+(p7000*b*v+D*b)*M:=
  add_le_add (mul_le_mul_of_nonneg_left he (mul_nonneg hc hd))
   (mul_le_mul_of_nonneg_right (add_le_add he (le_mul_of_one_le_right hd hb)) hM.le)
 apply le_of_mul_le_mul_left _ hp'
 have hq:(p7000:ℚ)*(D/p7000)=D:=by field_simp
 calc
  _=μ*p7000*b*M^2-(p7000:ℚ)*(D/p7000)*b*M:=by ring
  _≤C*D*(p7000*b*v)+(p7000*b*v+D*b)*M-D*b*M:=by
   rw[hq]
   exact sub_le_sub (ht.trans hv) le_rfl
  _=_:=by ring
theorem unscale(hM:0<M)(hx:0<x)(he:M=x+l*D)
  (ht:(μ*M-D/p7000)*M≤((4/(1-l*D/M)^2+(4001/1000)/(1-l*D/M))*D+M)*v):
  (μ*(x+l*D)-D/p7000)*x^2≤((8001/1000*x+4*l*D)*D+x^2)*v:=by
 apply le_of_mul_le_mul_right _ hM
 rw[←he]
 have hh:=cost_scale hM hx he
 linarith only[mul_le_mul_of_nonneg_right ht (sq_nonneg x),
  congrArg (fun z:ℚ=>z*D*v) hh]
end

/- AtlasRayLimit71 -/
section
variable{f:MvPolynomial (Fin 2) Ω}{E b:ℕ}{v:ℚ}
theorem Fits.measure(p: Fits r q h)(v₀: ValuePrice)(v₁: NarrowValue)
    (pk: Packet g s t h)(hl: 980≤ h)(hh: h≤ 5433)(hs: Γ ⊆ t)
    (hp: 0 < m)(hf: f≠ 0)(he: degreeOf 0 f≤ E)(hd: degreeOf 1 f≤ d)
    (hc:∀z∈ Γ, f∈ thick ![point g s z 3,point g s z 0] m)
    (hb: 0 < b)(ht: r.μ*p7000*b < (Γ.card:ℚ))(hk: (E:ℚ)≤ p7000*b*v):
    (m:ℚ)≤ (r.L+r.α)*d+r.β*v:= by
  have hb': (1:ℚ)≤ b:= by exact_mod_cast hb
  have hv: 0≤ v:= nonneg_of_mul_nonneg_right (le_trans (Nat.cast_nonneg E) hk)
    (by have h₁: 0 < (p7000:ℚ):= by norm_num[p7000]
        positivity)
  have hm: (0:ℚ) < m:= by positivity
  by_cases ha: (m:ℚ)≤ r.L*d
  · linarith only[ha,mul_nonneg p.α (Nat.cast_nonneg (α:=ℚ) d),mul_nonneg p.β.le hv]
  have hx: 0 < (m:ℚ)-r.L*d:= sub_pos.mpr (lt_of_not_ge ha)
  have hu: r.L*d/m < 1:= (div_lt_one hm).mpr (lt_of_not_ge ha)
  rcases p.Lbound with hOld | ⟨hNew,hα,hdisc⟩
  case inr=>
    by_cases hbnd: (m:ℚ)≤ (r.L+r.α)*d
    · exact hbnd.trans (le_add_of_nonneg_right (mul_nonneg p.β.le hv))
    have hq: weight134 h≤ r.L:=
      (div_le_iff₀ (by unfold p7000;norm_num: (0:ℚ) < 134/1000*p7000)).mpr hNew
    have hd₀: (0:ℚ)≤ d:= Nat.cast_nonneg _
    have hlim: weight134 h*d≤ 1/2 * (m:ℚ):= by
      linarith only[mul_le_mul_of_nonneg_right hq hd₀,mul_le_mul_of_nonneg_right hα hd₀,hbnd]
    have hmd: weight134 h*d/m≤ r.L*d/m:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq hd₀) hm.le
    have hz:= v₁ pk hl hh hs hp hlim hf he hd hc
    have hm₁:= mul_le_mul_of_nonneg_right ht.le (sq_nonneg (m:ℚ))
    have hknee: cost knee134≤ 10000001/1000000:= by norm_num[cost,knee134]
    have hc': cost (max knee134 (weight134 h*d/m)) ≤
        max (10000001/1000000) (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)):= by
      rcases le_total (weight134 h*d/m) knee134 with h₀|h₀
      · rw[max_eq_left h₀]
        exact hknee.trans (le_max_left ..)
      rw[max_eq_right h₀]
      apply(cost_mono hmd hu).trans
      exact max_le_max (by norm_num: (89/10:ℚ)≤ 10000001/1000000) le_rfl
    have h₁:= mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hd₀) (Nat.cast_nonneg (α:=ℚ) E)
    have h₂:= (hm₁.trans hz).trans (add_le_add h₁ le_rfl)
    have hnn:= (cost_pos ((max_lt (by norm_num[knee134]) (hmd.trans_lt hu)):
      max knee134 (weight134 h*d/m) < 1)).le.trans hc'
    have h₃:= adjust hd₀ hb' hm hk h₂ hnn
    rcases le_total (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) (10000001/1000000:ℚ) with hflat|hcurve
    · rw[max_eq_left hflat] at h₃
      exact p.flat_balanced hdisc hd₀ hm h₃
    rw[max_eq_right hcurve] at h₃
    have h₄:= unscale hm hx (by ring) h₃
    have h₅:= p.ceiling hd₀ hx h₄
    linarith only[h₅]
  have hr:= radius_cap (d:=d) hp hOld
  have hz:= v₀ pk hl hh hs hp (hr.trans_lt hu) hf he hd hc
  have h₀:= mul_le_mul_of_nonneg_right ht.le (sq_nonneg (m:ℚ))
  have h₁:= mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_mono hr hu) (Nat.cast_nonneg (α:=ℚ) d))
    (Nat.cast_nonneg (α:=ℚ) E)
  have h₂:= (h₀.trans hz).trans (add_le_add h₁ le_rfl)
  have h₃:= adjust (Nat.cast_nonneg d) hb' hm hk h₂ (cost_pos hu).le
  rcases le_total (4/(1-r.L*d/m)^2+(4001/1000)/(1-r.L*d/m)) (89/10:ℚ) with hflat|hcurve
  · rw[cost,max_eq_left hflat] at h₃
    have h₄:= p.flat_bound (Nat.cast_nonneg d) hm h₃
    linarith only[h₄]
  rw[cost,max_eq_right hcurve] at h₃
  have h₄:= unscale hm hx (by ring) h₃
  have h₅:= p.ceiling (Nat.cast_nonneg d) hx h₄
  linarith only[h₅]
end

/- AtlasRayLayer71 -/
section
theorem Fits.layers_le(u:Fits r q h):
  layers g s t h (q.a*q.A) (q.b*q.B) n≤bin q 0 0:=by
 intro Q hQ
 have hu:=sections_le _ _ _ _ _ hQ
 rw[boxSpace,mem_restrictSupport_iff] at hu
 apply mem_bin.mpr
 intro e he
 obtain⟨hd,hw,hs⟩:=hu he
 change e 0+e 1+e 2≤88021 at hd
 change e 1+2*e 2≤28892 at hw
 have ha:e 3≤q.a*q.A-1:=hs 0
 have hb:e 4≤q.b*q.B-1:=hs 1
 have hp:=Nat.mul_pos u.a u.A
 have hp':=Nat.mul_pos u.b u.B
 simp only[allowed,mul_zero,add_zero]
 omega
structure LayerCaps(q:Tray) (i j d w A B τ:ℕ):Prop where
 rank_le:j≤τ
 degree_le:τ≤w/2
 pos:0<q.y
 le:q.y≤q.x
 jd:j≤d
 jw:2*j≤w
 total:d+q.x*i=88021
 index:w+q.y*i=28892
 left:A+q.a*i<q.a*q.A
 right:B+q.b*i<q.b*q.B
variable{A₀ B₀:ℕ}
theorem Law.sizes(l:Law F J N D G)(hn:¬F∣Q)
  (hj:(vertical F Q).rootMultiplicity G=j)(hq:Q∈bin (tray F A₀ B₀) i 0):
  ∃d w A B,LayerCaps (tray F A₀ B₀) i j d w A B (vertical F Q).natDegree∧Dims Q d w A B:=by
 have hn':Q≠0:=by rintro rfl;exact hn (dvd_zero _)
 let q:=tray F A₀ B₀
 have hd:=mem_bin.mp hq
 obtain⟨e,he⟩:=support_nonempty.mpr hn'
 have hu:allowed q i 0 e:=hd e he
 unfold allowed at hu
 let d:=88021-q.x*i
 let w:=28892-q.y*i
 let A:=q.a*q.A-q.a*i-1
 let B:=q.b*q.B-q.b*i-1
 have hD:Dims Q d w A B:=by
  intro a ha
  have h₀:allowed q i 0 a:=hd a ha
  unfold allowed at h₀
  unfold d w A B
  omega
 have hj':j≤degreeOf 2 Q:=hj ▸ l.root_le hn
 have h₂:degreeOf 2 Q≤d:=degreeOf_le_iff.mpr fun a ha=>by
  have:=(hD a ha).1
  omega
 have h₃:degreeOf 2 Q≤w/2:=hD.bound
 refine⟨d,w,A,B,?_,hD⟩
 change LayerCaps q i j d w A B (vertical F Q).natDegree
 have hs:j≤(vertical F Q).natDegree:=hj ▸ l.root_degree hn
 have hc:(vertical F Q).natDegree≤degreeOf 2 Q:=
  Polynomial.natDegree_map_le.trans (unpack_degree 2 Q)
 refine⟨hs,hc.trans h₃,l.balance.positive,l.balance.ordered,by omega,by omega,?_,?_,?_,?_⟩ <;>
  dsimp only[d,w,A,B]<;>omega
end

/- AtlasRayCaps71 -/
section
def boundK(q:Tray)(i j τ:ℕ):ℚ:=
 (τ:ℚ)-j
def boundX(q:Tray)(i j τ:ℕ):ℚ:=
 let x:ℚ:=q.x
 let y:ℚ:=q.y
 y*88021+(x-y)*28892-(2*x*y-y^2)*i-(2*x-y)*j+(2*x*y-y^2-x)*boundK q i j τ
def boundV(q:Tray)(i j τ:ℕ):ℚ:=
 let y:ℚ:=q.y
 y*q.B+28892+1-2*y*i-2*j+(2*y-1)*boundK q i j τ
def sizesAt(q:Tray)(d w A B j τ:ℕ):Fin 3→ℕ:=
 verticalLimits q.x q.y q.a q.b d w A B j τ
theorem LayerCaps.k(a:LayerCaps q i j d w A B τ):
  ((τ-j:ℕ):ℚ)≤boundK q i j τ:=by
 rw[boundK,Nat.cast_sub a.rank_le]
theorem LayerCaps.first_bound(a:LayerCaps q i j d w A B τ)(p:Fits r q h):
  sizesAt q d w A B j τ 1<p7000:=by
 have hw:w≤28892:=by have:=a.index;omega
 have hs:(τ-j)≤14446:=by have:=a.degree_le;omega
 have ht:A≤q.a*q.A:=by have:=a.left;omega
 have hy:1≤q.y:=a.pos
 change q.y*(A+q.a*(τ-j))+q.a*(w-2*j+(q.y-1)*(τ-j))<p7000
 refine lt_of_le_of_lt ?_ p.first
 calc
  _≤q.y*(q.a*q.A+q.a*14446)+q.a*(28892+(q.y-1)*14446):=
   Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add ht (Nat.mul_le_mul_left _ hs)))
    (Nat.mul_le_mul_left _ (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ hs)))
  _=_:=by
   rw[show 2*q.y-1=q.y+(q.y-1) by omega]
   ring
end

/- AtlasRayWidth71 -/
section
theorem LayerCaps.width(a:LayerCaps q i j d w A B τ):
  (sizesAt q d w A B j τ 0:ℚ)≤boundX q i j τ:=by
 have ht:(d:ℚ)+q.x*i=88021:=by exact_mod_cast a.total
 have hw:(w:ℚ)+q.y*i=28892:=by exact_mod_cast a.index
 have hx:1≤q.x:=a.pos.trans_le a.le
 have hy:1≤q.y:=a.pos
 have h₀:0≤(q.x:ℚ)-q.y:=sub_nonneg.mpr (by exact_mod_cast a.le)
 have h₁:0≤(q.x:ℚ)-1:=sub_nonneg.mpr (by exact_mod_cast hx)
 have h₂:0≤(q.y:ℚ)-1:=sub_nonneg.mpr (by exact_mod_cast hy)
 have h₃:0≤(2:ℚ)*q.x*q.y-(q.y:ℚ)^2-q.x:=by
  linarith only[mul_nonneg h₀ h₂,mul_nonneg (Nat.cast_nonneg (α:=ℚ) q.y) h₁]
 change ((q.y*(d-j+(q.x-1)*(τ-j))+(q.x-q.y)*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)≤_
 dsimp only[boundX]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
  Nat.cast_sub a.jd,Nat.cast_sub hx,Nat.cast_sub a.le,Nat.cast_sub a.jw,Nat.cast_sub hy]
 have he:=mul_le_mul_of_nonneg_left a.k h₃
 linarith only[he,congrArg (fun z:ℚ=>q.y*z) ht,congrArg (fun z:ℚ=>((q.x:ℚ)-q.y)*z) hw]
theorem LayerCaps.height(a:LayerCaps q i j d w A B τ)(p:Fits r q h):
  (sizesAt q d w A B j τ 2:ℚ)+1≤q.b*boundV q i j τ:=by
 have hw:(w:ℚ)+q.y*i=28892:=by exact_mod_cast a.index
 have hB:(B:ℚ)+q.b*i≤q.b*q.B:=by exact_mod_cast a.right.le
 have hy:1≤q.y:=a.pos
 have h₁:1≤(q.b:ℚ):=by exact_mod_cast p.b
 have h₂:1≤(q.y:ℚ):=by exact_mod_cast hy
 have h₃:0≤(q.b:ℚ)*(2*q.y-1):=mul_nonneg (by positivity) (by linarith)
 change ((q.y*(B+q.b*(τ-j))+q.b*(w-2*j+(q.y-1)*(τ-j)):ℕ):ℚ)+1≤_
 dsimp only[boundV]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
  Nat.cast_sub a.jw,Nat.cast_sub hy]
 have he:=mul_le_mul_of_nonneg_left a.k h₃
 linarith only[he,h₁,congrArg (fun z:ℚ=>q.b*z) hw,
  mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg q.y)]
theorem LayerCaps.combined(a:LayerCaps q i j d w A B τ)(p:Fits r q h):
  ((sizesAt q d w A B j τ 1+p7000*sizesAt q d w A B j τ 2:ℕ):ℚ)≤p7000*q.b*boundV q i j τ:=by
 have hp:0<(p7000:ℚ):=by norm_num[p7000]
 have ht:(sizesAt q d w A B j τ 1:ℚ)≤p7000:=by exact_mod_cast (a.first_bound p).le
 rw[Nat.cast_add,Nat.cast_mul]
 linarith only[ht,mul_le_mul_of_nonneg_left (a.height p) hp.le]
end

/- AtlasRayMean71 -/
section
theorem cover_steps(h n i j:ℕ):
  ∃m:ℕ,n+1≤3*h*(i+j)+(47294+h)*m ∧
   (0< m→3*h*(i+j)+(47294+h)*(m-1)<n+1):=by
 have ex:∃m:ℕ,n+1≤3*h*(i+j)+(47294+h)*m:=by
  exact⟨n+1,le_trans (Nat.le_mul_of_pos_left _ (show 0<47294+h by omega))
   (Nat.le_add_left ..)⟩
 refine⟨Nat.find ex,Nat.find_spec ex,?_⟩
 intro h₀
 exact lt_of_not_ge (Nat.find_min ex (show Nat.find ex-1<Nat.find ex by omega))
theorem LayerCaps.vpos(a:LayerCaps q i j d w A B τ)(p:Fits r q h):
  0≤boundV q i j τ:=by
 have hp:0<(q.b:ℚ):=by exact_mod_cast p.b
 exact nonneg_of_mul_nonneg_right (le_trans (by positivity) (a.height p)) hp
theorem LayerCaps.finish(a:LayerCaps q i j d w A B τ)(p:Fits r q h)
  (hc:n+1≤3*h*(i+j)+(47294+h)*m)
  (hm:0< m→(m:ℚ)≤(r.L+r.α)*sizesAt q d w A B j τ 0+r.β*boundV q i j τ):
  (n+1:ℚ)≤(3*h:ℚ)*envelope r q i j τ:=by
 have h₀:(n+1:ℚ)≤(3*h:ℚ)*(i+j)+(47294+h:ℚ)*m:=by exact_mod_cast hc
 have hp:=a.vpos p
 have hs:0≤r.L+r.α:=add_nonneg p.Lpos.le p.α
 have h₁:(m:ℚ)≤(r.L+r.α)*boundX q i j τ+r.β*boundV q i j τ:=by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left a.width hs) le_rfl)
  rcases Nat.eq_zero_or_pos m with h|h
  · rw[h,Nat.cast_zero]
    exact add_nonneg (mul_nonneg hs (by positivity)) (mul_nonneg p.β.le hp)
  exact hm h
 have h₂:=mul_le_mul_of_nonneg_right p.ebound (Nat.cast_nonneg (α:=ℚ) m)
 have h₃:=mul_le_mul_of_nonneg_left h₁
  (show 0≤r.e*(3*h) by exact(le_trans (by positivity) p.ebound))
 change (n+1:ℚ)≤(3*h:ℚ)*(i+(j:ℚ)+r.e*((r.L+r.α)*boundX q i j τ+r.β*boundV q i j τ))
 linarith only[h₀,h₂,h₃]
end

/- AtlasRayOrder71 -/
section
theorem order_price(v:ValuePrice)(v₁:NarrowValue):OrderPrice:=by
 intro g s t Γ h n i A B d P F Q G H r pk hl hh hs p _ig l u hz ht hq hn
 let j:=(vertical F Q).rootMultiplicity G
 obtain⟨d',w,A',B',c,hD⟩:=l.sizes hn (show(vertical F Q).rootMultiplicity G=j from rfl)
  (success_le p u.layers_le i hq)
 obtain⟨m,hm,hstep⟩:=cover_steps h n i j
 apply c.finish u hm
 intro hpos
 have hw:w/2<p7000:=by have:=c.index;unfold p7000;omega
 obtain⟨f,hf,hb,hV⟩:=l.vertical_sweep hD hn hw (show(vertical F Q).rootMultiplicity G=j from rfl)
  (show 3*h≤47294+h by omega) (hstep hpos)
 have h₀:∀k,degreeOf k f≤ sizesAt (tray F A B) d' w A' B' j (vertical F Q).natDegree k:=hb
 obtain⟨hc,he,hd⟩:=collapse_bounds hf ((h₀ 1).trans_lt (c.first_bound u))
 refine u.measure v v₁ pk hl hh hs hpos hc
  (he.trans (Nat.add_le_add (h₀ 1) (Nat.mul_le_mul_left _ (h₀ 2))))
  (hd.trans (h₀ 0)) ?_ u.b ht (c.combined u)
 intro z he'
 apply collapse_order (seeds_eq g s z)
 apply hV _ (hz z he')
 change F^i*Q∈layers g s t h (planeA F*A) (planeB F*B) n at hq
 exact hq.2 _ ⟨z,hs he',rfl⟩
end
end Iris71.Geo.Radial
end
end

/- AtlasWide71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Free
open Koala7000.Plucker
open Koala6971.Order2 (Source2)
open Koala7000.FloorBeforeFrob (Poly5 sourceToPoly5)
open Koala7000.IsolatedJet22J (BaseField)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Module Finset
variable{h i j:ℕ}{U:Submodule L Source2}
variable{A₀ B₀:ℕ}
def layer(A₀ B₀:ℕ)(U:Submodule L Source2)(h i:ℕ):Submodule L Source2:=
 TriWeightedAmbient 88021 28892 28892 (28892/2) A₀ B₀ (131071+h) (horizon h-i)⊓U
instance finite_layer (A₀ B₀:ℕ) (U:Submodule L Source2) (h i:ℕ):Module.Finite L (layer A₀ B₀ U h i):=by
 unfold layer
 have hf:Module.Finite L (TriWeightedAmbient 88021 28892 28892 (28892/2) A₀
  B₀ (131071+h) (horizon h-i)):=(triWeightedAmbient_finite_and_finrank 88021 28892 28892 (28892/2) A₀
  B₀ (131071+h) (horizon h-i)).1
 exact Submodule.finiteDimensional_of_le (K:=L) (V:=Source2)
  (S₂:=TriWeightedAmbient 88021 28892 28892 (28892/2) A₀ B₀ (131071+h) (horizon h-i)) inf_le_left
theorem layer_le(hij:i≤j):layer A₀ B₀ U h j≤layer A₀ B₀ U h i:=by
 exact inf_le_inf_right _ (down_amb (Nat.sub_le_sub_left hij _))
theorem vanish(U:Submodule L Source2)(h:ℕ):layer A₀ B₀ U h (horizon h)= ⊥ := by
 apply le_bot_iff.mp
 intro P hp
 apply(Submodule.mem_bot _).mpr
 have ht:=hp.1
 rw[Nat.sub_self] at ht
 exact empty_amb (by omega) ht
def drop(A₀ B₀:ℕ)(U:Submodule L Source2)(h i:ℕ):=
 finrank L (layer A₀ B₀ U h i)-finrank L (layer A₀ B₀ U h (i+1))
theorem drops(U:Submodule L Source2)(h n:ℕ):
  (∑i∈range n,drop A₀ B₀ U h i)+finrank L (layer A₀ B₀ U h n)=finrank L (layer A₀ B₀ U h 0):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,add_assoc,drop,Nat.sub_add_cancel,ih]
  exact Submodule.finrank_mono (layer_le (Nat.le_succ _))
theorem full_sum(U:Submodule L Source2)(h:ℕ):
  ∑i∈range (horizon h),drop A₀ B₀ U h i=finrank L (layer A₀ B₀ U h 0):=by
 have hx:=drops (A₀:=A₀) (B₀:=B₀) U h (horizon h)
 rw[vanish,finrank_bot,add_zero] at hx
 exact hx
theorem choose_layer(hi:i<horizon h):
  ∃f:Fin (drop A₀ B₀ U h i)→ Source2,(∀a,f a∈layer A₀ B₀ U h i) ∧
   LinearIndependent BaseField (fun a (j l:ℕ)=>slice (f a) j l):=by
 let W:=horizon h-(i+1)
 let T:=Amb 88021 28892 A₀ B₀ (131071+h)
 have le:layer A₀ B₀ U h i≤T (W+1):=by
  rw[show W+1=horizon h-i by unfold W;omega]
  exact inf_le_left
 obtain⟨n,f,hn,hf,ht⟩:=split_basis (E:=L) (M:=Source2) (layer A₀ B₀ U h i) (T W)
 have li:=free_layer (fun a=>le (hf a)) ht
 have eq:layer A₀ B₀ U h i⊓T W=layer A₀ B₀ U h (i+1):=by
  apply le_antisymm
  · exact fun _ h=>⟨h.2,h.1.2⟩
  · exact le_inf (layer_le (Nat.le_succ _)) inf_le_left
 rw[eq] at hn
 rw[show drop A₀ B₀ U h i=n by unfold drop;omega]
 exact⟨f,hf,li⟩
open MvPolynomial (mem_restrictSupport_iff)
open Iris71.Geo (slots)
open Koala7000.FloorBeforeFrob (sourceToPoly5_caps)
variable{P:Source2}
theorem entry_box(hp:P∈layer A₀ B₀ U h i):
  entry P∈boxSpace slots BaseField 88021 28892 ![A₀,B₀]:=by
 have hh:=sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hp.1)
 apply(mem_restrictSupport_iff _).mpr
 intro r hr
 obtain⟨hd,_,hw,ha,hb⟩:=box5 (d:=88021) (w:=28892) (t:=28892)
  (u:=28892/2) (a:=A₀) (b:=B₀) hh hr
 refine⟨hd,hw,?_⟩
 intro j;fin_cases j
 · exact ha
 · exact hb
end Atlas71.Physical.Free
end
end

/- AtlasWideSupply71 -/
section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Free
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (two_order specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}
variable{a h:ℕ}{w:K}{U:Submodule L Source2}
variable{A₀ B₀:ℕ}
-- Include the gain from omitting terms near the boundary of the ambient support.
def fund(A₀ B₀ h:ℕ):ℤ:=
 balance h 64489 178363 (131071+h) 88021 28892 28892 (28892/2) 0 0 A₀ B₀ +
  ((A₀:ℤ)+1)*(B₀+1)*(6844299300705246703-3055804369439330*h)
structure Donor(A₀ B₀:ℕ) (g:Decoders) (w:K) (t:Finset K) (h:ℕ) (U:Submodule L Source2):Prop where
 lo:980≤h
 hi:h≤5433
 rank:fund A₀ B₀ h≤(finrank L (layer A₀ B₀ U h 0):ℤ)
 contact:∀i<horizon h, ∀P∈layer A₀ B₀ U h i, ∀z∈t,
  ∀a b m:ℕ,(47294+h)*m+3*h*(a+b)≤ i →
   OrderAt (specialize (mixed a b P) (z-w)) (liftPoly (g z)) (m+1)
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7000.IsolatedJet22J (BaseField p7000)
open Iris71.Geo (physicalPoint slots Ω)
open scoped Classical
variable{i m b:ℕ}{P:Source2}{z:K}{d:Fin 5 →₀ ℕ}
theorem Donor.tag_support(s:Donor A₀ B₀ g w t h U)(hi:i<horizon h)(hp:P∈layer A₀ B₀ U h i)
  (hz:z∈t)(ht:tailSize d=m)
  (hm:(47294+h)*headSize d+3*h*(m+a+b)≤ i)
  (hd:d∈(around (physicalPoint g w z) (entry (mixed a b P))).support):False:=by
 have hx:i<6*p7000:=hi.trans (small_height s.hi)
 have hh:6≤3*h:=by have:=s.lo;omega
 induction m generalizing a b d with
 | zero=>
  have hm':headSize d<p7000:=by
   have h₀:=Nat.mul_le_mul_right (headSize d) (by omega:6≤47294+h)
   omega
  exact jet_support ht rfl hm' (s.contact i hi P hp z hz a b _ (by simpa using hm)) hd
 | succ m ih=>
  have hc:m+1<p7000:=by
   have h₀:=Nat.mul_le_mul_left (3*h) (by omega:m+1≤ m+1+a+b)
   have h₁:=Nat.mul_le_mul_right (m+1) hh
   omega
  unfold tailSize at ht
  by_cases hz₃:0<d 3
  · have hd':=remove_support hd hz₃ (by omega)
    rw[z_mixed] at hd'
    refine ih ?_ ?_ hd'
    · simp[tailSize];omega
    · simp[headSize] at hm ⊢
      rw[show m+(a+1)=m+1+a by omega];exact hm
  · have hd':=remove_support hd (by omega:0<d 4) (by omega)
    rw[v_mixed] at hd'
    refine ih ?_ ?_ hd'
    · simp[tailSize];omega
    · simp[headSize] at hm ⊢
      rw[show m+a+(b+1)=m+1+a+b by omega];exact hm
theorem Donor.level_order(s:Donor A₀ B₀ g w t h U)(hi:i<horizon h)(hp:P∈layer A₀ B₀ U h i)
  (hz:z∈t):
  WOrd (loadWeights (47294+h) (3*h)) (physicalPoint g w z) (entry P) (i+1):=by
 intro d hd
 rw[weight_formula]
 by_contra! hc
 exact s.tag_support (a:=0) (b:=0) hi hp hz rfl (by simpa using Nat.le_of_lt_succ hc) hd
end Atlas71.Physical.Free
end
end

/- AtlasWideTotal71 -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Free
open Atlas71.Multi Iris71.Geo
open Koala7054.Columns Koala7000.Plucker
open Koala6971.Order2 (Source2)
open K1 (I K p)
open K1_14 (L)
open Koala73.Slices Koala73.Slices.Orbit
open Module Finset
open scoped Classical
variable{A B h i:ℕ}{U:Submodule L Source2}
variable{g:Decoders}{w:K}{t:Finset K}
def estimate(h A B:ℕ):ℤ:=
 A*(B:ℤ)*(780079934180017378*h-219987801041508516925) -
  ((A:ℤ)+B)*h*15246162770275635472367
theorem earned(h A B:ℕ):
  estimate h (A+1) (B+1)≤fund A B h:=by
 have hc:Fintype.card I=262144:=Fintype.card_fin _
 unfold estimate fund balance
 rw[units,count,degree,income,rank,hc]
 push_cast
 linarith only[mul_le_mul_of_nonneg_left loss
  (show 0≤((A:ℤ)+1+(B+1))*h by positivity)]
theorem Donor.grade(s:Donor (A-1) (B-1) g w t h U)(hi:i<horizon h):
  drop (A-1) (B-1) U h i≤finrank Ω (Radial.layers g w t h A B i):=by
 obtain⟨p,hp,li⟩:=choose_layer (A₀:=A-1) (B₀:=B-1) (U:=U) hi
 refine sections_rank slots ![A-1,B-1] (marks5 g w t) MonomialOrder.lex _ (entry ∘ p)
  (entry_independent li) (fun j=>entry_box (hp j)) ?_
 rintro j _ ⟨z,hz,rfl⟩
 exact⟨physicalPoint g w z,rfl,s.level_order hi (hp j) hz⟩
end Atlas71.Physical.Free
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial
open Atlas71 Atlas71.Multi Koala73.Geometry Finset Module
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval pderiv degreeOf eval)
local notation "W₂" => MvPolynomial (Fin 2) Ω
local notation "S₂" => Submodule Ω W₂
variable{f q:MvPolynomial (Fin 2) Ω}
variable{m i j k n h d e:ℕ}{Δ Γ:Finset K}
variable{X₀:K→Fin 2→Ω}{z:K}{x:Fin 2→Ω}
variable{g:Decoders}{w:K}

/- AtlasRadClip71 -/
section
variable{a b u v r c:ℚ}
def meter(c b x:ℚ):=min b x*(min b x-c*b)
theorem Band.meter_upper(h₀:Band u c)(hb:0≤b)(r:ℚ):
  meter c b r≤r*(r-c*b):=by
 unfold meter
 rcases le_total r b with h|h
 · rw[min_eq_right h]
 rw[min_eq_left h]
 have hc:0≤b-c*b:=by nlinarith only[mul_le_mul_of_nonneg_right h₀.peak.le hb]
 exact mul_le_mul h (by linarith) hc (hb.trans h)
theorem Band.combine(h₀:Band u c)(hb:0≤b)(hv:0≤v)(hr:0≤r):
  meter c b (v+r)≤ meter c b v+meter c b r+2*v*r:=by
 have hx:min b (v+r)=min b (min b v+min b r):=by
  rcases le_total v b with a|a
  · rw[min_eq_right a]
    rcases le_total r b with h|h
    · rw[min_eq_right h]
    rw[min_eq_left h,min_eq_left (by linarith:b≤v+r),min_eq_left (by linarith:b≤v+b)]
  rw[min_eq_left a,min_eq_left (by linarith:b≤v+r),
   min_eq_left (le_add_of_nonneg_right (le_min hb hr))]
 have hm:meter c b (v+r)=meter c b (min b v+min b r):=by unfold meter;rw[hx]
 rw[hm]
 refine(h₀.meter_upper hb _).trans ?_
 unfold meter
 linarith only[mul_le_mul (min_le_right b v) (min_le_right b r) (le_min hb hr) hv]
theorem Band.light(h₀:Band u c)(hb:0≤b)(ha:0≤a)(hv:0≤v)
  (hl:a≤c*b):
  meter c b (a*v)≤a^2*(v*(v-1)):=by
 refine(h₀.meter_upper hb _).trans ?_
 linarith only[mul_le_mul_of_nonneg_right hl (mul_nonneg ha hv)]
theorem Band.heavy(h₀:Band u c)(hb:0<b)(hk:a≤b)(hl:c*b<a)(n:ℕ):
  meter c b (a*(n:ℚ))≤(if 0<n then a*(a-c*b) else 0) +
   b*(b-a)*((n:ℚ)*(n-1)):=by
 rcases Nat.eq_zero_or_pos n with rfl|hn
 · simp[meter,min_eq_right hb.le]
 rw[ite_eq_left hn]
 rcases (show 1≤n from hn).eq_or_lt with h|h
 · rw[←h,Nat.cast_one,mul_one,meter,min_eq_right hk]
   simp
 have ha:=(mul_pos h₀.pos hb).trans hl
 have ht:2≤(n:ℚ):=by exact_mod_cast h
 have hx:b≤a*n:=by
  linarith only[mul_le_mul_of_nonneg_right h₀.base hb.le,hl,
   mul_le_mul_of_nonneg_left ht ha.le,hb]
 rw[meter,min_eq_left hx]
 have hh:2≤(n:ℚ)*(n-1):=by nlinarith
 have hv:0≤c*b:=(mul_pos h₀.pos hb).le
 have he:=mul_le_mul_of_nonneg_left hh (mul_nonneg hb.le (sub_nonneg.mpr hk))
 linarith only[he,mul_nonneg (sub_nonneg.mpr hk) (show 0≤b-a+c*b by linarith)]
theorem reduce_power(hb:0<b)(ha:0≤a)(c:ℚ)(n:ℕ):
  meter c b (a*n)=meter c b (min b a*n):=by
 rcases le_total a b with h|h
 · rw[min_eq_right h]
 rw[min_eq_left h]
 rcases Nat.eq_zero_or_pos n with rfl|hn
 · simp
 have hh:1≤(n:ℚ):=by exact_mod_cast hn
 have hn₁:=le_mul_of_one_le_right ha hh
 have hn₂:=le_mul_of_one_le_right hb.le hh
 unfold meter
 rw[min_eq_left (h.trans hn₁),min_eq_left hn₂]
end

/- AtlasRadOrd71 -/
section
open MvPolynomial (mem_support_iff degreeOf_le_iff)
def ord(x:Fin 2→Ω)(f:W₂):=lowest (fun _=>1) (around x f)
theorem thick_ord(hf:f≠0):f∈thick x i↔i≤ord x f:=by
 rw[in_thick,ord,←WOrd.iff_lowest hf]
 unfold WOrd
 simp only[←Finsupp.degree_eq_weight_one]
 constructor
 · exact fun h a ha=>le_of_not_gt fun hh=>mem_support_iff.mp ha (h a hh)
 exact fun h a ha=>Classical.byContradiction fun hh=>ha.not_ge (h a (mem_support_iff.mpr hh))
theorem ord_pos(hf:f≠0):0<ord x f↔aeval x f=0:=by
 rw[←thick_one,thick_ord hf]
 rfl
theorem ord_prod(hf:f≠0)(hq:q≠0)(x:Fin 2→Ω):
  ord x (f*q)= ord x f+ord x q:=by
 unfold ord
 rw[map_mul]
 exact lowest_mul _ ((map_ne_zero_iff _ (around_injective x)).mpr hf)
  ((map_ne_zero_iff _ (around_injective x)).mpr hq)
theorem ord_pow(hf:f≠0)(x:Fin 2→Ω)(k:ℕ):
  ord x (f^k)=k*ord x f:=by
 induction k with
 | zero=>
  rw[pow_zero,zero_mul]
  exact Nat.eq_zero_of_not_pos fun h=>one_ne_zero
   ((map_one _).symm.trans ((ord_pos one_ne_zero).mp h))
 | succ k ih=>rw[pow_succ,ord_prod (pow_ne_zero _ hf) hf,ih,Nat.succ_mul]
def entry(f:W₂):G (Fin 2):=fun i=>degreeOf i f
theorem rectangle(f:W₂):f∈cube Ω (entry f):=
 (MvPolynomial.mem_restrictSupport_iff Ω).mpr fun _ hv i=>degreeOf_le_iff.mp le_rfl _ hv
def length(f:W₂):ℚ:=degreeOf 0 f
def depth(f:W₂):ℚ:=degreeOf 1 f
def area(f:W₂):ℚ:=length f*depth f
theorem cross(hi:Set.InjOn X₀ (Δ:Set K))(hf:f≠0)(hh:q≠0)(hq:IsRelPrime f q):
  ∑z∈Δ,(ord (X₀ z) f:ℚ)*ord (X₀ z) q≤length f*depth q+depth f*length q:=by
 have hx:=box_intersection (r:=fun z=>ord (X₀ z) f) (s:=fun z=>ord (X₀ z) q) hi hf hq (rectangle f) (rectangle q)
  (fun _ _=>(thick_ord hf).mpr le_rfl)
  (fun _ _=>(thick_ord hh).mpr le_rfl)
 simpa only[entry,length,depth] using hx
theorem has_deriv(hf:Prime f):∃i,pderiv i f≠0:=by
 by_contra! hv
 obtain⟨q,hq⟩:=extract_power (p:=p7000) hv
 exact not_irreducible_pow (by decide:p7000≠1) (hq.symm ▸ hf.irreducible:Irreducible (q^p7000))
theorem diagonal(hi:Set.InjOn X₀ (Δ:Set K))(hf:Prime f):
  ∑z∈Δ,(ord (X₀ z) f:ℚ)*((ord (X₀ z) f:ℚ)-1)≤2*area f:=by
 obtain⟨i,hi'⟩:=has_deriv hf
 have hn:¬ f∣pderiv i f:=fun h=>
  (partial_smaller hi').not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain h hi')
 have he:pderiv i f∈cube Ω (entry f):=by
  apply(MvPolynomial.mem_restrictSupport_iff Ω).mpr
  intro m hm j
  exact(show m j≤(m+Finsupp.single i 1:Fin 2 →₀ ℕ) j by simp).trans
   (degreeOf_le_iff.mp le_rfl _ (support_partial hm))
 have hd (x:Fin 2→Ω):pderiv i f∈thick x (ord x f-1):=by
  rw[thick_ord hi']
  unfold ord
  rw[←WOrd.iff_lowest hi']
  exact((WOrd.iff_lowest (x:=x) (w:=fun _=>1) hf.ne_zero).mpr le_rfl).partial i
 have hh:=box_intersection hi hf.ne_zero (hf.irreducible.isRelPrime_iff_not_dvd.mpr hn) (rectangle f) he (r:=fun z=>ord (X₀ z) f)
  (s:=fun z=>ord (X₀ z) f-1) (fun _ _=>(thick_ord hf.ne_zero).mpr le_rfl) (fun z _=>hd _)
 refine le_trans (sum_le_sum fun z hz=> ?_) (hh.trans_eq ?_)
 · exact mul_le_mul_of_nonneg_left (by
    rw[sub_le_iff_le_add]
    exact_mod_cast (show ord (X₀ z) f≤ord (X₀ z) f-1+1 by omega)) (Nat.cast_nonneg _)
 unfold area length depth entry
 ring
end
section
variable{a b u v r c:ℚ}
variable{μ:ℚ}

/- AtlasRadScore71 -/
section
theorem length_nn(f:W₂):0≤length f:=Nat.cast_nonneg _
theorem depth_nn(f:W₂):0≤depth f:=Nat.cast_nonneg _
theorem area_nn(f:W₂):0≤area f:=mul_nonneg (length_nn f) (depth_nn f)
theorem length_mul(hf:f≠0)(hq:q≠0):length (f*q)=length f+length q:=by
 rw[length,MvPolynomial.degreeOf_mul_eq hf hq,Nat.cast_add];rfl
theorem depth_mul(hf:f≠0)(hq:q≠0):depth (f*q)=depth f+depth q:=by
 rw[depth,MvPolynomial.degreeOf_mul_eq hf hq,Nat.cast_add];rfl
theorem power_size(hf:f≠0)(k:ℕ):
  length (f^k)=k*length f∧depth (f^k)=k*depth f:=by
 induction k with
 | zero=>simp[length,depth]
 | succ k ih=>
  rw[pow_succ,length_mul (pow_ne_zero _ hf) hf,depth_mul (pow_ne_zero _ hf) hf,ih.1,ih.2]
  push_cast
  constructor<;>ring
def PointPrice(X₀:K→Fin 2→Ω)(Δ:Finset K)(μ:ℚ):=
 ∀f:W₂,Prime f→μ*depth f<1 →
  ∑z∈Δ,(if 0<ord (X₀ z) f then (1:ℚ) else 0) ≤
   cost (μ*depth f)*area f+(length f+depth f)
def score(X₀:K→Fin 2→Ω)(Δ:Finset K)(c b:ℚ)(f:W₂):=
 ∑z∈Δ,meter c b (ord (X₀ z) f)
def bill(c b:ℚ)(f:W₂):=2*area f+(1-c)*b*(length f+depth f)
theorem score_unit(h₀:Band u c)(hb:0≤b)(hf:IsUnit f):
  score X₀ Δ c b f≤bill c b f:=by
 have he (z:K):ord (X₀ z) f=0:=by
  apply Nat.eq_zero_of_not_pos
  rw[ord_pos hf.ne_zero]
  exact(hf.map (aeval (X₀ z))).ne_zero
 simp only[score,he,Nat.cast_zero,meter,min_eq_right hb,zero_mul,sum_const_zero]
 exact add_nonneg (mul_nonneg (by norm_num) (area_nn f)) (mul_nonneg
  (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hb) (add_nonneg (length_nn f) (depth_nn f)))
theorem score_product(hi:Set.InjOn X₀ (Δ:Set K))(h₀:Band u c)
  (hb:0≤b)(hf:f≠0)(hq:q≠0)(hn:IsRelPrime f q)
  (h₁:score X₀ Δ c b f≤bill c b f)(h₂:score X₀ Δ c b q≤bill c b q):
  score X₀ Δ c b (f*q)≤bill c b (f*q):=by
 have hx:=cross hi hf hq hn
 have hu (z:K) (_:z∈Δ):
   meter c b (ord (X₀ z) (f*q))≤ meter c b (ord (X₀ z) f) +
    meter c b (ord (X₀ z) q)+2*((ord (X₀ z) f:ℚ)*ord (X₀ z) q):=by
  rw[ord_prod hf hq,Nat.cast_add,←mul_assoc]
  exact h₀.combine hb (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 refine(sum_le_sum hu).trans ?_
 simp only[sum_add_distrib,←mul_sum]
 unfold score bill area at *
 rw[length_mul hf hq,depth_mul hf hq]
 linarith only[h₁,h₂,hx]
end

/- AtlasRadPower71 -/
section
def allowance(c b a:ℚ)(f:W₂):=2*a^2*area f+(1-c)*b*a*(length f+depth f)
theorem allowance_mono(h₀:Band u c)(hb:0<b)(ha:0≤a)(hk:a≤r)(f:W₂):
  allowance c b a f≤allowance c b r f:=by
 have:=area_nn f
 have:=length_nn f
 have:=depth_nn f
 have:=sub_nonneg.mpr h₀.peak.le
 unfold allowance
 gcongr
theorem allowance_of_power(hf:f≠0)(k:ℕ):
  allowance c b k f=bill c b (f^k):=by
 unfold allowance bill area
 rw[(power_size hf k).1,(power_size hf k).2]
 ring
theorem prime_meter(hi:Set.InjOn X₀ (Δ:Set K))(h₀:Band u c)
  (hb:0<b)(hc:PointPrice X₀ Δ μ)(hf:Prime f)
  (ha:0≤a)(hk:a≤b)(hd:μ*depth f*a≤u*b):
  (∑z∈Δ,meter c b (a*(ord (X₀ z) f:ℚ)))≤allowance c b a f:=by
 have hL:=add_nonneg (length_nn f) (depth_nn f)
 have hD:=diagonal hi hf
 have hA:=area_nn f
 rcases le_or_gt a (c*b) with hl|hl
 · refine(sum_le_sum (fun z (_:z∈Δ)=>h₀.light hb.le ha
    (Nat.cast_nonneg (α:=ℚ) (ord (X₀ z) f)) hl)).trans ?_
   rw[←mul_sum]
   refine(mul_le_mul_of_nonneg_left hD (sq_nonneg a)).trans ?_
   unfold allowance
   linarith only[mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hb.le) ha) hL]
 obtain⟨hu,he⟩:=h₀.power hb hk hl hd
 have hp:=hc _ hf hu
 have h₁ (z:K) (_:z∈Δ):=h₀.heavy hb hk hl (ord (X₀ z) f)
 refine(sum_le_sum h₁).trans ?_
 rw[sum_add_distrib,←mul_sum]
 have hs: ∑z∈Δ,(if 0<ord (X₀ z) f then a*(a-c*b) else 0) =
   a*(a-c*b) * ∑z∈Δ,(if 0<ord (X₀ z) f then (1:ℚ) else 0):=by
  rw[mul_sum]
  simp
 rw[hs]
 refine(add_le_add (mul_le_mul_of_nonneg_left hp (mul_nonneg ha (sub_nonneg.mpr hl.le)))
  (mul_le_mul_of_nonneg_left hD (mul_nonneg hb.le (sub_nonneg.mpr hk)))).trans ?_
 unfold allowance
 linarith only[mul_le_mul_of_nonneg_right he hA,
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk ha) hL]
theorem power_meter(hi:Set.InjOn X₀ (Δ:Set K))(h₀:Band u c)
  (hb:0<b)(hc:PointPrice X₀ Δ μ)(hf:Prime f)(hm:0≤μ)
  (hd:μ*depth (f^k)≤u*b):score X₀ Δ c b (f^k)≤bill c b (f^k):=by
 rw[←allowance_of_power hf.ne_zero]
 let a:=min b (k:ℚ)
 have ha:0≤a:=le_min hb.le (Nat.cast_nonneg _)
 have hk:a≤k:=min_le_right _ _
 rw[(power_size hf.ne_zero k).2,←mul_assoc,mul_right_comm] at hd
 have he:=(mul_le_mul_of_nonneg_left hk (mul_nonneg hm (depth_nn f))).trans hd
 refine le_trans ?_ (allowance_mono h₀ hb ha hk f)
 refine le_trans (le_of_eq ?_) (prime_meter hi h₀ hb hc hf ha (min_le_left _ _) he)
 apply sum_congr rfl
 intro z _
 rw[ord_pow hf.ne_zero,Nat.cast_mul]
 exact reduce_power hb (Nat.cast_nonneg _) _ _
end

/- AtlasRadBill71 -/
section
theorem score_bound(hi:Set.InjOn X₀ (Δ:Set K))(h₀:Band u c)
  (hb:0<b)(hc:PointPrice X₀ Δ μ)(hm:0≤μ)
  (hf:f≠0)(hd:μ*depth f≤u*b):score X₀ Δ c b f≤bill c b f:=by
 induction f using UniqueFactorizationMonoid.induction_on_coprime with
 | h0=>exact(hf rfl).elim
 | h1 hx=>exact score_unit h₀ hb.le hx
 | hpr i hp=>exact power_meter hi h₀ hb hc hp hm hd
 | @hcp x y hq hx hy=>
  have h₁:=left_ne_zero_of_mul hf
  have h₂:=right_ne_zero_of_mul hf
  rw[depth_mul h₁ h₂,mul_add] at hd
  exact score_product hi h₀ hb.le h₁ h₂ hq
   (hx h₁ (le_trans (le_add_of_nonneg_right (mul_nonneg hm (depth_nn y))) hd))
   (hy h₂ (le_trans (le_add_of_nonneg_left (mul_nonneg hm (depth_nn x))) hd))
theorem repeat_bound(hi:Set.InjOn X₀ (Δ:Set K))(hc:PointPrice X₀ Δ μ)
  (hm:0≤μ)(hp:0< m)(hl:u<1)(hu:μ*d≤u*m)
  (hf:f≠0)(ha:degreeOf 0 f≤e)(hd:degreeOf 1 f≤d)
  (hq:∀z∈Δ,f∈thick (X₀ z) m):
  (Δ.card:ℚ)*m^2≤cost u*d*e+(e+(d:ℚ))*m:=by
 have hb:(0:ℚ)< m:=by exact_mod_cast hp
 obtain⟨c,h₀⟩:=band (nonneg_of_mul_nonneg_left
  ((mul_nonneg hm (Nat.cast_nonneg _)).trans hu) hb) hl
 have hh:length f≤(e:ℚ):=Nat.cast_le.mpr ha
 have hv:depth f≤(d:ℚ):=Nat.cast_le.mpr hd
 have hz:=score_bound hi h₀ hb hc hm hf ((mul_le_mul_of_nonneg_left hv hm).trans hu)
 have he:score X₀ Δ c m f=Δ.card*((1-c)*(m:ℚ)^2):=by
  unfold score
  rw[←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro z hz
  simp only[meter,min_eq_left (Nat.cast_le (α:=ℚ) |>.mpr ((thick_ord hf).mp (hq z hz)))]
  ring
 rw[he] at hz
 have hr:area f≤(d:ℚ)*e:=by
  rw[mul_comm];exact mul_le_mul hh hv (depth_nn f) (Nat.cast_nonneg _)
 apply le_of_mul_le_mul_left _ (sub_pos.mpr h₀.peak)
 unfold bill at hz
 linarith only[hz,hr,congrArg (fun t=>t*(d:ℚ)*e) h₀.ratio,
  mul_le_mul_of_nonneg_left (add_le_add hh hv) (mul_nonneg (sub_nonneg.mpr h₀.peak.le) hb.le)]
end

/- AtlasRadCeil71 -/
section
open Koala7014.IsolatedJet22J (Kcost1 lamMode1 n7014)
def weight(h:ℕ):ℚ:=(9920+h)/((129/1000)*p7000:ℚ)
theorem weight_nn(h:ℕ):0≤weight h:=by unfold weight;positivity
theorem radius_eq(h d m:ℕ):radius h d m=weight h*d/m:=by
 rw[radius,weight,div_mul_eq_mul_div,div_div_eq_mul_div]
 ring
theorem lam_d(lo:980≤h)(hi:h≤5433)(d:ℕ):
  lamMode1 178363 (131071+h) (d,0,0,0)≤ max 18720360 ((9920+h)*d):=by
 simpa using Koala7014.IsolatedJet22J.lam_upper (s:=(d,0,0,0)) (Nat.zero_le d) lo hi
theorem weight_eps(hl:weight h*d<1):
  1000*((9920+h)*d)<129*p7000:=by
 rw[weight,div_mul_eq_mul_div] at hl
 have hp:(0:ℚ)<p7000:=by norm_num[p7000]
 have hr:(1000:ℚ)*((9920+h)*d)<129*p7000:=by
  have hv:=(div_lt_iff₀ (by positivity)).mp hl
  norm_num[p7000] at hv ⊢
  linarith
 exact_mod_cast hr
theorem eps(lo:980≤h)(hi:h≤5433)(hl:weight h*d<1):
  1000*lamMode1 178363 (131071+h) (d,0,0,0)<129*p7000:=by
 have ha:=lam_d lo hi d
 have hb:=weight_eps hl
 unfold p7000 at *
 omega
theorem ceil_price{D N:ℕ}(hn:0<N)(hd:N≤D)(hu:u<1)
  (he:(N:ℚ)=(1-u)*D):
  (((40000*D*(D+N)+N*N-1)/(N*N):ℕ):ℚ)≤10000*cost u:=by
 let A:=(40000*D*(D+N)+N*N-1)/(N*N)
 have ha:A*(N*N)≤40000*D*(D+N)+N*N:=
  le_trans (Nat.div_mul_le_self _ _) (Nat.sub_le _ _)
 have hb:(A:ℚ)*((N:ℚ)*N)≤40000*(D:ℚ)*(D+N)+N*N:=by exact_mod_cast ha
 have hc:(N:ℚ)*N≤(D:ℚ)*N:=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _)
 have hj:4*D^2+4001/1000*(D:ℚ)*N≤cost u*((N:ℚ)*N):=by
  rw[he,←sq,mul_pow,←mul_assoc]
  linarith only[mul_le_mul_of_nonneg_right (cost_curve hu) (sq_nonneg (D:ℚ))]
 have hx:(0:ℚ)<N:=Nat.cast_pos.mpr hn
 apply le_of_mul_le_mul_right _ (mul_pos hx hx)
 change (A:ℚ)*_≤_
 linarith only[hb,hc,hj,mul_nonneg (Nat.cast_nonneg (α:=ℚ) D) hx.le]
theorem ceil_price_of{D l:ℕ}(hx:1000*l<D)(hu:u<1)
  (hval:(1000:ℚ)*l≤u*D):
  let N:=D-1000*l
  (((40000*D*(D+N)+N*N-1)/(N*N):ℕ):ℚ)≤10000*cost u:=by
 have hp:(0:ℚ)<D:=by exact_mod_cast Nat.zero_lt_of_lt hx
 have he:(1000:ℚ)*l/D≤u:=(div_le_iff₀ hp).mpr hval
 apply le_trans _ (mul_le_mul_of_nonneg_left (cost_mono he hu) (by norm_num:(0:ℚ)≤10000))
 refine ceil_price (Nat.sub_pos_of_lt hx) (Nat.sub_le _ _) (he.trans_lt hu) ?_
 rw[Nat.cast_sub hx.le]
 push_cast
 field_simp
<;>ring
theorem val_price(lo:980≤h)(hi:h≤5433)(hl:weight h*d<1):
  (Kcost1 178363 (131071+h) (d,0,0,0):ℚ)≤10000*cost (weight h*d):=by
 have hx:=eps lo hi hl
 have hm:=cost_lower (mul_nonneg (weight_nn h) (Nat.cast_nonneg d)) hl
 have hr:=lam_d lo hi d
 rcases le_max_iff.mp hr with hd|hd
 · have hc:=(Quartz71.Curve.cost_low hd).2
   exact(Nat.cast_le.mpr hc).trans (by push_cast;linarith only[hm])
 unfold Kcost1
 dsimp only
 rw[Nat.cast_max]
 refine max_le ?_ (ceil_price_of hx hl ?_)
 · push_cast
   linarith only[hm]
 · have hd':=Nat.cast_le (α:=ℚ) |>.mpr hd
   rw[weight]
   push_cast at hd' ⊢
   norm_num[p7000]
   linarith only[hd']
end

/- AtlasRadExtract71 -/
section
open MvPolynomial
local notation "Raw" => MvPolynomial (Fin 2) BaseField
local notation "Poly" => MvPolynomial (Fin 4) BaseField
def extract(l:Ω →ₗ[BaseField] BaseField)(F:W₂):Raw:=
 ∑m∈F.support,monomial m (l (F.coeff m))
theorem extract_support(l:Ω →ₗ[BaseField] BaseField)(F:W₂)(m:Fin 2 →₀ ℕ):
  (extract l F).coeff m=l (F.coeff m):=by
 classical
 rw[extract,coeff_sum,Finset.sum_eq_single m,coeff_monomial,ite_eq_left rfl]
 · intro n _ h
   simp[coeff_monomial,h]
 · intro h
   simp[notMem_support_iff.mp h]
theorem extract_eval(l:Ω →ₗ[BaseField] BaseField)(F:W₂)(y:Fin 2→BaseField):
  eval (y) (extract l F)=l (aeval ((algebraMap BaseField Ω) ∘ y) F):=by
 rw[extract,map_sum,aeval_eq_eval,eval_eq,map_sum]
 apply Finset.sum_congr rfl
 intro m hm
 have hh:=map_smul l
  (∏i∈m.support,y i^m i) (F.coeff m)
 rw[Algebra.smul_def,smul_eq_mul,map_prod] at hh
 simp only[map_pow] at hh
 rw[eval_monomial,mul_comm (F.coeff m),mul_comm (l (F.coeff m))]
 exact hh.symm
def vmap:Fin 2→Fin 4:= ![3,0]
theorem vmap_inj:Function.Injective vmap:=by
 intro i j h
 fin_cases i<;>fin_cases j<;>first | rfl | exact False.elim ((by decide:vmap _≠vmap _) h)
theorem descend(hf:f≠0):∃F:Poly,F≠0∧degreeOf 1 F=0 ∧
  degreeOf 2 F=0∧degreeOf 0 F≤degreeOf 1 f∧degreeOf 3 F≤degreeOf 0 f ∧
  ∀y:Fin 4→BaseField,aeval ((algebraMap BaseField Ω) ∘ y ∘ vmap) f=0 →
   eval y F=0:=by
 obtain⟨a,ha⟩:=support_nonempty.mpr hf
 obtain⟨l,hl⟩:=Module.Projective.exists_dual_ne_zero BaseField (MvPolynomial.mem_support_iff.mp ha)
 have hn:extract l f≠0:=by
  intro hz
  exact hl (by rw[←extract_support,hz];rfl)
 have he (i:Fin 2):degreeOf (vmap i) (rename vmap (extract l f))≤degreeOf i f:=by
  rw[degreeOf_rename_of_injective vmap_inj]
  apply degreeOf_le_iff.mpr
  intro b hb
  rw[MvPolynomial.mem_support_iff,extract_support] at hb
  exact le_degreeOf_of_mem_support i (MvPolynomial.mem_support_iff.mpr
   (fun h=>hb (by rw[h,map_zero])))
 have ho (i:Fin 4) (hi:∀j,vmap j≠i):
   degreeOf i (rename vmap (extract l f))=0:=by
  by_contra hh
  obtain⟨j,_,hj⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hh)
  exact hi j hj
 refine⟨rename vmap (extract l f),(map_ne_zero_iff _ (rename_injective vmap vmap_inj)).mpr hn,
  ho 1 (by intro j;fin_cases j<;>decide),
  ho 2 (by intro j;fin_cases j<;>decide),he 1,he 0,?_⟩
 intro y hy
 rw[←aeval_eq_eval,aeval_rename,aeval_eq_eval,extract_eval,hy,map_zero]
end

/- AtlasRadLabel71 -/
section
def pair(g:Decoders)(w z:K):Fin 2→Ω:= ![point g w z 3,point g w z 0]
theorem pair_injective(g:Decoders)(w:K):Function.Injective (pair g w):=by
 intro a b h
 have hx:point g w a 3=point g w b 3:=congrFun h 0
 rw[third,third] at hx
 exact label_injective (sub_left_inj.mp hx)
open MvPolynomial
theorem horizontal(hf:f≠0)(hd:degreeOf 1 f=0)
  (hs:∀z∈Δ,aeval (pair g w z) f=0):(Δ.card:ℚ)≤length f:=by
 let j:K→Fin 2→Ω:=fun z=> ![point g w z 3,0]
 have hi:Set.InjOn j (Δ:Set K):=by
  intro a _ b _ h
  have hx:point g w a 3=point g w b 3:=congrFun h 0
  rw[third,third] at hx
  exact label_injective (sub_left_inj.mp hx)
 have hz (z:K) (hz:z∈Δ):aeval (j z) f=0:=by
  rw[←hs z hz,aeval_eq_eval,aeval_eq_eval,eval_eq',eval_eq']
  apply sum_congr rfl
  intro a ha
  have he:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support 1 ha).trans hd.le)
  simp[Fin.prod_univ_two,he,pair,j]
 have hn:¬ MvPolynomial.X 1∣f:=by
  intro he
  have:=var_dvd 1 he hf
  simp[hd] at this
 have ht:=cross hi (X_ne_zero 1) hf (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr hn)
 have hl (z:K) (hz':z∈Δ):(1:ℚ) ≤
   (ord (j z) (MvPolynomial.X 1):ℚ)*ord (j z) f:=by
  have ha:1≤ord (j z) (MvPolynomial.X 1):=
   (ord_pos (X_ne_zero 1)).mpr (by rw[aeval_X];rfl)
  have hb:1≤ord (j z) f:=(ord_pos hf).mpr (hz z hz')
  exact_mod_cast (show 1≤ord (j z) (MvPolynomial.X 1)*ord (j z) f from Nat.mul_pos ha hb)
 simpa[length,depth,hd] using (sum_le_sum hl).trans ht
end

/- AtlasRadSimple71 -/
section
open Quartz71.Curve (Model Family selectedJet value)
open Koala7014.IsolatedJet22J (Kcost1 lamMode1)
theorem num_bound(lo:980≤h)(hi:h≤5433)(hl:weight h*d<1)
  (h₀:10000*Δ.card≤10000*d+10000*e+Kcost1 178363 (131071+h) (d,0,0,0)*d*e):
  (Δ.card:ℚ)≤cost (weight h*d)*(e*(d:ℚ))+(e+(d:ℚ)):=by
 have hn:10000*(Δ.card:ℚ)≤10000*d+10000*e +
   (Kcost1 178363 (131071+h) (d,0,0,0):ℚ)*d*e:=by exact_mod_cast h₀
 have hd:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (val_price lo hi hl)
  (Nat.cast_nonneg d)) (Nat.cast_nonneg e)
 linarith only[hd,hn]
end
end
end Iris71.Geo.Radial
end
end
end
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- IrisAxisCue -/
noncomputable section
namespace Iris71.Geo.Radial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
section
open Finset
open scoped Classical
open Iris71.Certificate
structure Cue where
 A:ℕ
 B:ℕ
 μ:ℕ
 α:ℕ
 β:ℕ
 c:ℕ
 t:ℕ
 step:ℕ
 num:ℕ
 alt:Bool:=false
def scale12:ℕ:=1000000000000
def capL(hi:ℕ):=(9920+hi)*1000*scale12/(129*p7000)+1
def cap134(hi:ℕ):=(9920+hi)*1000*scale12/(134*p7000)+1
def Cue.slope(u:Cue)(hi:ℕ):=if u.alt then cap134 hi else capL hi
def capE(lo:ℕ):=(47294+lo)*scale12/(3*lo)+1
def Cue.tangent(u:Cue)(lo hi:ℕ):Tangent:=
 ⟨u.μ,rat scale12 u.α,rat scale12 u.β,rat scale12 (u.slope hi),
  rat scale12 u.c,rat scale12 u.t,rat scale12 (capE lo)⟩
def Cue.box(u:Cue)(r:Ticket)(a b:ℕ):Tray:=⟨r.x,r.y,a,b,u.A,u.B⟩
def Cue.basic(u:Cue)(r:Ticket)(lo hi:ℕ):Bool:=
 decide (980≤lo∧hi≤5433∧0<r.y∧r.y≤r.x∧0<r.al∧0<r.bl ∧
  0<u.A∧0<u.B∧0<u.β∧6*r.y*r.ah<p7000 ∧
  r.ah*(r.y*u.A+28892+(2*r.y-1)*14446)<p7000∧r.bh*u.B<p7000)
def Cue.cubic(u:Cue)(hi:ℕ):Bool:=
 let lead:=u.μ*u.β-scale12
 decide (scale12≤u.μ*u.β ∧
  1000*(u.c*p7000*scale12+u.β*scale12)+8001*p7000*scale12^2 ≤
   1000*(2*lead*u.t*p7000+u.μ*(u.slope hi)*u.β*p7000+u.α*scale12*p7000) ∧
  1000*(lead*u.t^2+4*(u.slope hi)*scale12^2)≤8001*u.α*scale12^2+2000*u.c*u.t*scale12 ∧
  u.c*u.t^2≤4*(u.slope hi)*u.α*scale12 ∧
  89*scale12^2≤40*lead*(u.α+u.slope hi) ∧
  u.β≤p7000*(u.α+u.slope hi) ∧
  (u.alt=true→u.slope hi≤u.α ∧
    10000001*scale12^2≤4000000*lead*(u.α+u.slope hi)))
def Cue.fees(u:Cue)(r:Ticket)(hi:ℕ):Bool:=
 let d:=badDegree r.x r.y
 let k:=badHeight r.y r.ah r.bh
 let v:=scale12-(capL hi)*d
 decide ((capL hi)*d<scale12 ∧
  ((4*scale12^2+5*scale12*v)*d+v^2)*k+(d+u.μ*p7000*r.bh)*v^2
   ≤ r.rate*10000000*v^2)
def Cue.pre(u:Cue)(r:Ticket)(lo hi:ℕ):Bool:=
 u.basic r lo hi && u.cubic hi && u.fees r hi
def Covered(r:Ticket)(a b:ℕ):Prop:=r.al≤a∧a≤r.ah∧r.bl≤b∧b≤r.bh
def Coherent(u:Cue)(r:Ticket)(lo hi:ℕ):Prop:=
 980≤lo∧hi≤5433∧0<r.y∧r.y≤r.x∧0<r.al∧0<r.bl∧0<u.A∧0<u.B ∧
 ∀a b h,Covered r a b→lo≤h→h≤hi →
  Fits (u.tangent lo hi) (u.box r a b) h∧a*u.A<p7000∧6*r.y*a<p7000 ∧
  (let d:ℚ:=badDegree r.x r.y
   let k:ℚ:=badHeight r.y a b
   let t:=u.tangent lo hi
   rat scale12 (capL hi)*d<1 ∧
   t.μ*p7000*b+((cost (rat scale12 (capL hi)*d)*d+1)*k+d)≤Dual.val r.rate*Census.scale)
end
section
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}

/- IrisRadialCount -/
section
def Shelf(d w:ℕ):=
 Σ z:Fin d,Σ v:Fin (min (d-z.val) (w-2*z.val)),Fin (d-z.val-v.val)
instance (d w:ℕ):Fintype (Shelf d w):=by unfold Shelf;infer_instance
def triRow(d w:ℕ):= ∑v∈range (min d w),(d-v)
def jets(d w:ℕ):= ∑z∈range d,triRow (d-z) (w-2*z)
theorem shelf_card(d w:ℕ):Fintype.card (Shelf d w)=jets d w:=by
 unfold Shelf jets triRow
 simp only[Fintype.card_sigma,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun z=> ∑v:Fin (min (d-z) (w-2*z)),(d-z-v.val))]
 apply sum_congr rfl
 intro z _
 rw[Fin.sum_univ_eq_sum_range (fun v=>d-z-v)]
theorem triRow_formula(d w:ℕ):
  2*triRow d w=min d w*(2*d+1-min d w):=by
 set n:=min d w
 have hh:triRow d w + ∑v∈range n,v=n*d:=by
  unfold triRow;rw[←sum_add_distrib]
  trans ∑_∈range n,d
  · exact sum_congr rfl fun v hv=>Nat.sub_add_cancel
     ((mem_range.mp hv).le.trans (min_le_left _ _))
  simp
 by_cases hn:n=0
 · simp[triRow,←show n=min d w from rfl,hn]
 have he:=sum_range_id_mul_two n
 have hx:2*d+1-min d w+(n-1)=2*d:=by omega
 change 2*triRow d w=n*(2*d+1-min d w)
 have:2*triRow d w+n*(n-1)=n*(2*d+1-min d w)+n*(n-1):=by
  rw[←mul_add,hx,←he];nlinarith
 exact Nat.add_right_cancel this
theorem jets_next(d w:ℕ):
  jets (d+1) w=triRow (d+1) w+jets d (w-2):=by
 unfold jets
 rw[sum_range_succ',add_comm]
 simp only[Nat.sub_zero,Nat.mul_zero]
 congr 1
 exact sum_congr rfl fun z _=>by
  rw[show d+1-(z+1)=d-z by omega,show w-2*(z+1)=w-2-2*z by omega]
def three(d:ℕ):=d*(d+1)*(d+2)
def jets6(d w:ℕ):=
 if 2*d≤w then three d
 else 3*((w+1)/2)*((w+2)/2)*(2*d+1-w)+three (w-d-1)
theorem three_step(n:ℕ):three n=three (n-1)+3*n*(n+1):=by
 cases n with
 | zero=>rfl
 | succ n=>rw[Nat.add_sub_cancel];unfold three;ring
def triBody(d w:ℕ):=3*((w+1)/2)*((w+2)/2)*(2*d+1-w)
theorem body_step(d w:ℕ):triBody (d+1) w =
  triBody d (w-2)+3*w*(2*(d+1)+1-w):=by
 unfold triBody
 by_cases h:w≤1
 · interval_cases w<;>simp<;>ring
 obtain⟨u,hu⟩:∃u,(w+1)/2=u+1:=⟨(w+1)/2-1,by omega⟩
 obtain⟨v,hv⟩:∃v,(w+2)/2=v+1:=⟨(w+2)/2-1,by omega⟩
 rw[hu,hv,show(w-2+1)/2=u by omega,show(w-2+2)/2=v by omega,
  show 2*d+1-(w-2)=2*(d+1)+1-w by omega,show w=u+v+1 by omega]
 ring
theorem jets6_formula(d w:ℕ):jets6 d w=6*jets d w:=by
 induction d generalizing w with
 | zero=>simp[jets6,three,jets]
 | succ d ih=>
  rw[jets_next,Nat.mul_add,show 6*triRow (d+1) w=3*(2*triRow (d+1) w) by ring,
   triRow_formula,←ih]
  unfold jets6
  by_cases h:2*(d+1)≤w
  · rw[ite_eq_left h,ite_eq_left (show 2*d≤w-2 by omega),min_eq_left (by omega),
     show 2*(d+1)+1-(d+1)=d+2 by omega]
    unfold three;ring
  rw[ite_eq_right h]
  by_cases hd:d=0
  · subst d;interval_cases w<;>decide
  rw[ite_eq_right (show ¬2*d≤w-2 by omega)]
  change triBody (d+1) w+three _=_+(triBody d (w-2)+three _)
  rw[body_step]
  by_cases hw:w≤d+1
  · rw[min_eq_right hw,show w-(d+1)-1=0 by omega,show w-2-d-1=0 by omega]
    ring
  rw[min_eq_left (by omega)]
  obtain⟨r,hr⟩:∃r,w=d+r+2:=⟨w-2-d,by omega⟩
  obtain⟨t,ht⟩:∃t,d=r+t:=⟨d-r,by omega⟩
  rw[show w-(d+1)-1=r by omega,show w-2-d-1=r-1 by omega,three_step r,
   show 2*(d+1)+1-w=t+1 by omega,show 2*(d+1)+1-(d+1)=d+2 by omega,hr,ht]
  ring
end

/- IrisRadialMass -/
section
def rawMass(x y A B i j:ℕ):=
 jets6 (88022-x*i-j) (28893-y*i-2*j)*(A-i)*(B-i)
def mass(q:Tray)(i j:ℕ):ℚ:=rawMass q.x q.y q.A q.B i j
def ShelfBox(q:Tray)(i j:ℕ):=
 Shelf (88022-q.x*i-j) (28893-q.y*i-2*j)×Fin (q.a*(q.A-i))×Fin (q.b*(q.B-i))
instance (q:Tray) (i j:ℕ):Fintype (ShelfBox q i j):=by
 unfold ShelfBox;infer_instance
def toShelf(q:Tray)(i j:ℕ)(e: ↥({e | allowed q i j e}:Set Vector5)):ShelfBox q i j:=by
 have h:allowed q i j e.val:=e.property
 unfold allowed at h
 refine⟨⟨⟨e.val 2,by omega⟩,⟨e.val 1,by dsimp only;omega⟩,⟨e.val 0,by dsimp only;omega⟩⟩,
  ⟨e.val 3,?_⟩,⟨e.val 4,?_⟩⟩
 · rw[Nat.mul_sub];omega
 rw[Nat.mul_sub];omega
def ofShelf(q:Tray)(i j:ℕ)(z:ShelfBox q i j): ↥({e | allowed q i j e}:Set Vector5):=by
 rcases z with ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
 refine⟨Finsupp.equivFunOnFinite.symm ![u,v,w,a,b],?_⟩
 change u+v+w+q.x*i+j≤88021∧v+2*w+q.y*i+2*j≤28892 ∧
  a+q.a*i<q.a*q.A∧b+q.b*i<q.b*q.B
 rw[Nat.mul_sub] at ha hb
 dsimp only at hv hu
 omega
def shelfEquiv(q:Tray)(i j:ℕ):
  ↥({e | allowed q i j e}:Set Vector5) ≃ ShelfBox q i j where
 toFun:=toShelf q i j
 invFun:=ofShelf q i j
 left_inv:=by
  intro e
  apply Subtype.ext
  ext k
  fin_cases k<;>rfl
 right_inv:=by
  rintro ⟨⟨⟨w,hw⟩,⟨v,hv⟩,⟨u,hu⟩⟩,⟨a,ha⟩,⟨b,hb⟩⟩
  rfl
theorem bin_six(q:Tray)(i j:ℕ):
  6*finrank Ω (bin q i j)=rawMass q.x q.y q.A q.B i j*q.a*q.b:=by
 let:=Fintype.ofEquiv _ (shelfEquiv q i j).symm
 rw[bin,finrank_eq_card_basis (basisRestrictSupport Ω _),
  Fintype.card_congr (shelfEquiv q i j)]
 unfold ShelfBox
 rw[Fintype.card_prod,shelf_card,
  Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,rawMass,jets6_formula]
 ring
theorem mass_six(q:Tray)(i j:ℕ):
  6*(finrank Ω (bin q i j):ℚ)=mass q i j*q.a*q.b:=by
 unfold mass
 exact_mod_cast bin_six q i j
end

/- IrisRadialGrid -/
section
variable{k l:ℕ}
def first(m:ℕ→ℕ→ℚ)(i j:ℕ):=m i j-m (i+1) j
def second(m:ℕ→ℕ→ℚ)(i j:ℕ):=m i j-m i (j+1)
def cellMass(m:ℕ→ℕ→ℚ)(i j:ℕ):=first m i j-first m i (j+1)
structure Grid(m:ℕ→ℕ→ℚ):Prop where
 nonneg:∀i j,0≤ m i j
 anti:∀{i j k l},i≤k→j≤l→m k l≤ m i j
 horizontal:∀{i j k l},i≤k→j≤l→first m k l≤first m i j
 vertical:∀{i j k l},i≤k→j≤l→second m k l≤ second m i j
theorem bin_anti(q:Tray)(hi:i≤k)(hj:j≤l):bin q k l≤bin q i j:=by
 intro Q hQ
 refine mem_bin.mpr ?_
 intro e he
 obtain⟨hx,hy,ha,hb⟩:=mem_bin.mp hQ _ he
 have hx':=Nat.mul_le_mul_left q.x hi
 have hy':=Nat.mul_le_mul_left q.y hi
 have ha':=Nat.mul_le_mul_left q.a hi
 have hb':=Nat.mul_le_mul_left q.b hi
 unfold allowed
 omega
theorem bin_next:
  MvPolynomial.X 2*Q∈bin q i j↔Q∈bin q i (j+1):=by
 rw[mem_bin,mem_bin,support_X_mul,forall_mem_map]
 apply forall_congr'
 intro e
 apply forall_congr'
 intro _
 change allowed q i j (Finsupp.single 2 1+e)↔_
 simp[allowed]
 omega
theorem strip_rank{U V U' V':System} [Module.Finite Ω U][Module.Finite Ω V]
  [Module.Finite Ω U'][Module.Finite Ω V']
  (hf:F≠0)(h:V≤U)(hu:∀Q,F*Q∈U↔Q∈U')
  (hv:∀Q,F*Q∈V↔Q∈V'):
  finrank Ω V+finrank Ω U'≤finrank Ω U+finrank Ω V':=by
 have he:V⊓times F U'=times F V':=by
  ext Q
  constructor
  · rintro ⟨hv',R',_,rfl⟩
    exact⟨_,(hv R').mp hv',rfl⟩
  rintro ⟨R',hR,rfl⟩
  have hp:=(hv R').mpr hR
  exact⟨hp,_,(hu R').mp (h hp),rfl⟩
 have hl:V⊔times F U'≤U:=by
  refine sup_le h ?_
  rintro _ ⟨R',hR,rfl⟩
  exact(hu R').mpr hR
 have hh:=Submodule.finrank_sup_add_finrank_inf_eq V (times F U')
 rw[he,rank_times hf,rank_times hf] at hh
 exact hh.symm.trans_le (Nat.add_le_add_right (Submodule.finrank_mono hl) _)
theorem mass_add{s t:ℕ}(ha:0<q.a)(hb:0<q.b)
  (hr:finrank Ω (bin q i j)+finrank Ω (bin q k l) ≤
   finrank Ω (bin q s t)+finrank Ω (bin q A B)):
  mass q i j+mass q k l≤ mass q s t+mass q A B:=by
 apply le_of_mul_le_mul_right _ (show 0<(q.b:ℚ) by exact_mod_cast hb)
 apply le_of_mul_le_mul_right _ (show 0<(q.a:ℚ) by exact_mod_cast ha)
 rw[mul_right_comm _ (q.b:ℚ),mul_right_comm _ (q.b:ℚ)]
 simp only[add_mul,←mass_six,←mul_add]
 exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr) (by norm_num)
theorem mass_grid(p:PlaneLaw P F d)(ha:0<planeA F)(hb:0<planeB F):
  Grid (mass (tray F A B)):=by
 let q:=tray F A B
 have sub_le_sub_iff_add_le_add (a b c d:ℚ):a-b≤c-d↔a+d≤c+b:=by
  constructor<;>intro<;>linarith
 refine⟨fun _ _=>Nat.cast_nonneg _,?_,?_,?_⟩
 · intro i j k l hi hj
   exact le_of_add_le_add_right (mass_add (q:=q) (k:=0) (l:=0) (A:=0) (B:=0) ha hb
    (Nat.add_le_add_right (Submodule.finrank_mono (bin_anti q hi hj)) _))
 · intro i j k l hi hj
   rw[first,first,sub_le_sub_iff_add_le_add]
   exact mass_add ha hb (strip_rank p.prime.ne_zero (bin_anti q hi hj)
    (fun _=>mul_bin p) (fun _=>mul_bin p))
 · intro i j k l hi hj
   rw[second,second,sub_le_sub_iff_add_le_add]
   exact mass_add ha hb (strip_rank (X_ne_zero 2) (bin_anti q hi hj)
    (fun _=>bin_next) (fun _=>bin_next))
end

/- IrisRadialGate -/
section
abbrev Form:=ℕ→ℕ→ℚ
variable{m W:Form}{k t:ℕ}
theorem grid_zero_at(q:Tray)(h:q.x*i+j≥88022∨q.y*i+2*j≥28893 ∨
  q.A≤ i∨q.B≤ i):mass q i j=0:=by
 unfold mass rawMass
 rcases h with h|h|h|h
 · rw[show 88022-q.x*i-j=0 by omega];simp[jets6,three]
 · rw[show 28893-q.y*i-2*j=0 by omega]
   generalize 88022-q.x*i-j=l
   cases l<;>simp[jets6,three]
 · simp[Nat.sub_eq_zero_of_le h]
 simp[Nat.sub_eq_zero_of_le h]
theorem last_column(q:Tray)(i:ℕ)(hj:14447≤j):first (mass q) i j=0:=by
 have hf (l:ℕ):mass q l j=0:=grid_zero_at _ (Or.inr (Or.inl (by omega)))
 rw[first,hf,hf,sub_zero]
theorem Grid.cell_nonneg(h:Grid m)(i j:ℕ):0≤cellMass m i j:=
 sub_nonneg.mpr (h.horizontal le_rfl (Nat.le_succ _))
theorem sum_backward(f:ℕ→ℚ)(k t:ℕ):
  ∑j∈range t,(f (k+j)-f (k+j+1))=f k-f (k+t):=by
 induction t with
 | zero=>simp
 | succ t ih=>
  rw[sum_range_succ,ih,show k+t.succ=k+t+1 by omega];ring
def paid(m W:Form)(n i:ℕ):=
 ∑j∈range 14447,if (n+1:ℚ)≤W i j then cellMass m i j else 0
theorem paid_le(hg:Grid (mass q))(hw:Monotone (W i))
  (hk:k=14447∨(n+1:ℚ)≤W i k):first (mass q) i k≤paid (mass q) W n i:=by
 have hp (j:ℕ):0≤ if (n+1:ℚ)≤W i j then cellMass (mass q) i j else 0:=
  ite_nonneg (hg.cell_nonneg ..) le_rfl
 by_cases hl:14447≤k
 · rw[last_column q i hl]
   exact sum_nonneg (fun j _=>hp j)
 have hk':=hk.resolve_left (fun h=>hl h.ge)
 have he:14447=k+(14447-k):=(Nat.add_sub_of_le (by omega)).symm
 unfold paid
 rw[he,sum_range_add]
 apply le_add_of_nonneg_of_le (sum_nonneg fun j _=>hp j)
 trans ∑j∈range (14447-k),cellMass (mass q) i (k+j)
 · unfold cellMass
   rw[sum_backward,←he,last_column q i le_rfl,sub_zero]
 apply sum_le_sum
 intro j _
 rw[ite_eq_left (hk'.trans (hw (Nat.le_add_right _ _)))]
theorem steps_le{t:ℕ}{c w:ℚ}(hc:0≤c)(hw:0≤w):
  (∑n∈range t,if (n+1:ℚ)≤w then c else 0)≤w*c:=by
 by_cases h:(t:ℚ)≤w
 · exact(sum_le_sum (s:=range t) (g:=fun _=>c)
    (fun _ _=>by split<;>first | exact le_rfl | exact hc)).trans (by
     rw[sum_const,card_range,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right h hc)
 cases t with
 | zero=>simp;exact mul_nonneg hw hc
 | succ t=>
  rw[sum_range_succ,ite_eq_right (show ¬ (t+1:ℚ)≤w by simpa using h),add_zero]
  exact steps_le hc hw
def mean(m W:Form)(k:ℕ):= ∑i∈range k, ∑j∈range 14447,W i j*cellMass m i j
theorem payments(hg:Grid m)(hw:∀i<k, ∀j,0≤W i j):
  (∑n∈range t, ∑i∈range k,paid m W n i)≤ mean m W k:=by
 unfold paid mean
 rw[sum_comm]
 apply sum_le_sum
 intro i hi
 rw[sum_comm]
 exact sum_le_sum fun j _=>steps_le (hg.cell_nonneg ..) (hw _ (mem_range.mp hi) _)
end
end
section
open Finset
open scoped Classical
section
variable{m W V:Form}{k l n i j a b:ℕ}

/- IrisRadialAverage -/
section
structure Placed(m:Form) (n:ℕ):Prop extends Grid m where
 right:∀i j,n≤ i→m i j=0
 top:∀i j,14447≤j→m i j=0
def flag(a b:ℕ):Form:=fun i j=>if a≤ i∧b≤j then 1 else 0
theorem sum_tail(f:ℕ→ℚ)(a n:ℕ)(ht:∀i,n≤ i→f i=0):
  ∑i∈range n,(if a≤ i then f i-f (i+1) else 0)=f a:=by
 by_cases h:a≤n
 · rw[←Nat.add_sub_of_le h,sum_range_add]
   have hl: ∑i∈range a,(if a≤ i then f i-f (i+1) else 0)=0:=by
    exact sum_eq_zero fun i hi=>ite_eq_right (mem_range.mp hi).not_ge
   rw[hl,zero_add,←sub_zero (f a)]
   trans ∑i∈range (n-a),(f (a+i)-f (a+i+1))
   · exact sum_congr rfl fun i _=>ite_eq_left (Nat.le_add_right ..)
   rw[sum_backward,Nat.add_sub_of_le h,ht n le_rfl]
 rw[ht _ (le_of_not_ge h)]
 exact sum_eq_zero fun i hi=>ite_eq_right (fun hx=>h (hx.trans (mem_range.mp hi).le))
theorem Placed.flag_sum(p:Placed m n)(a b:ℕ):mean m (flag a b) n=m a b:=by
 unfold mean
 rw[←sum_tail (fun i=>m i b) a n (fun i=>p.right i b)]
 apply sum_congr rfl
 intro i _
 by_cases h:a≤ i
 · rw[ite_eq_left h]
   change _=first m i b
   rw[←sum_tail (first m i) b 14447 (fun j hj=>by rw[first,p.top i j hj,p.top (i+1) j hj,sub_zero])]
   apply sum_congr rfl
   intro j _
   simp[flag,h,cellMass,ite_mul]
 simp[flag,h]
theorem Grid.mean_le(p:Grid m)(h:∀i<n, ∀j<14447,W i j≤V i j):
  mean m W n≤ mean m V n:=by
 exact sum_le_sum fun i hi=>sum_le_sum fun j hj=>mul_le_mul_of_nonneg_right
  (h i (mem_range.mp hi) j (mem_range.mp hj)) (p.cell_nonneg i j)
theorem mean_add(m W V:Form)(n:ℕ):
  mean m (fun i j=>W i j+V i j) n=mean m W n+mean m V n:=by
 simp only[mean,add_mul,sum_add_distrib]
theorem mean_mul(m W:Form)(c:ℚ)(n:ℕ):
  mean m (fun i j=>c*W i j) n=c*mean m W n:=by
 simp only[mean,mul_assoc,Finset.mul_sum]
theorem mean_series(m:Form)(f:ℕ→Form)(k n:ℕ):
  mean m (fun i j=> ∑a∈range k,f a i j) n= ∑a∈range k,mean m (f a) n:=by
 induction k with
 | zero=>simp[mean]
 | succ k ih=>
  simp only[sum_range_succ]
  rw[mean_add,ih]
def series(n:ℕ)(f:ℕ→ℚ):= ∑i∈range n,f (i+1)
theorem tally(i n:ℕ)(hi:i≤n):
  ∑j∈range n,(if j+1≤ i then (1:ℚ) else 0)=i:=by
 rw[←Nat.add_sub_of_le hi,sum_range_add]
 have h: ∑j∈range i,(if j+1≤ i then (1:ℚ) else 0)= ∑_∈range i,(1:ℚ):=
  sum_congr rfl fun j hj=>ite_eq_left (mem_range.mp hj)
 rw[h,sum_const,card_range,nsmul_eq_mul,mul_one]
 apply add_eq_left.mpr
 exact sum_eq_zero fun j _=>ite_eq_right (by omega)
end

/- IrisRadialColumn -/
section
def squareSum(n:ℕ):=n*(n-1)*(2*n-1)
def column(A B j:ℕ):=A*B*73576*squareSum (14447-j)
theorem squares6(n:ℕ): ∑i∈range n,6*(n-(i+1))^2=squareSum n:=by
 induction n with
 | zero=>simp[squareSum]
 | succ n ih=>
  rw[sum_range_succ']
  simp only[Nat.succ_sub_succ_eq_sub,Nat.sub_zero,ih]
  cases n with
  | zero=>rfl
  | succ n=>
   unfold squareSum
   rw[Nat.add_sub_cancel,Nat.add_sub_cancel,show 2*(n+1+1)-1=2*n+3 by omega,
    show 2*(n+1)-1=2*n+1 by omega]
   ring
theorem initial_jets(j:ℕ):
  jets6 (88022-j) (28893-2*j)=6*(14447-j)^2*73576:=by
 by_cases h:j≤14446
 · rw[jets6,ite_eq_right (by omega),show(28893-2*j+1)/2=14447-j by omega,
    show(28893-2*j+2)/2=14447-j by omega,show 2*(88022-j)+1-(28893-2*j)=147152 by omega,
    show 28893-2*j-(88022-j)-1=0 by omega]
   unfold three;ring
 rw[show 28893-2*j=0 by omega,show 14447-j=0 by omega]
 cases 88022-j<;>simp[jets6,three]
theorem first_mass(q:Tray):
  mass q 0 0=6*(q.A:ℚ)*q.B*15356474362984:=by
 unfold mass rawMass
 simp only[Nat.mul_zero,Nat.sub_zero]
 rw[show jets6 88022 28893=6*15356474362984 by decide]
 push_cast
 ring
theorem first_column(q:Tray)(k:ℕ):
  series (14447-k) (fun j=>mass q 0 (k+j))=column q.A q.B k:=by
 unfold series column
 rw[←squares6,Finset.mul_sum,Nat.cast_sum]
 apply sum_congr rfl
 intro i _
 unfold mass rawMass
 simp only[Nat.mul_zero,Nat.sub_zero,initial_jets]
 simp only[←Nat.sub_sub]
 push_cast
 ring
theorem first_full(q:Tray):series 14447 (mass q 0)=column q.A q.B 0:=by
 simpa only[Nat.sub_zero,Nat.zero_add] using first_column q 0
end

/- IrisRadialRoof -/
section
structure Roof where
 c:ℚ
 u:ℚ
 v:ℚ
 t:ℚ
 z:ℚ
 y:ℕ
def Roof.tail(r:Roof)(i j:ℕ):=
 max (0:ℚ) (r.t*j-r.z*(28892-r.y*(i:ℚ)))
def Roof.value(r:Roof)(i j:ℕ):=r.c+r.u*i+r.v*j+r.tail i j
structure Stable(r:Roof) (n:ℕ):Prop where
 c:0≤r.c
 endPt:0≤r.c+r.u*n
 v:0≤r.v
 t:0≤r.t
 z:0≤r.z
def Stops(r:Roof)(L:ℕ→ℕ)(n:ℕ):Prop:=
 ∀i≤n,L i=0∨r.t*(L i)≤r.z*(28892-r.y*(i:ℚ))
variable{r:Roof}{L:ℕ→ℕ}
theorem Stable.mono(p:Stable r n)(i:ℕ):Monotone (r.value i):=by
 intro a b h
 have hh:(a:ℚ)≤b:=by exact_mod_cast h
 exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh p.v))
  (max_le_max le_rfl (sub_le_sub_left_or_right (mul_le_mul_of_nonneg_left hh p.t)))
 where sub_le_sub_left_or_right {a b c:ℚ} (h:a≤b):a-c≤b-c:=by linarith
theorem Stable.nonneg(p:Stable r n)(hi:i≤n)(j:ℕ):0≤r.value i j:=by
 refine add_nonneg (add_nonneg ?_ (mul_nonneg p.v (Nat.cast_nonneg _))) (le_max_left ..)
 rcases le_total 0 r.u with h|h
 · exact add_nonneg p.c (mul_nonneg h (Nat.cast_nonneg _))
 exact p.endPt.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left (by exact_mod_cast hi) h))
theorem Stable.baseline(p:Stable r n)(h:Stops r L n)(hj:j≤14447):
  r.tail 0 j≤r.t*(∑b∈range (14447-L 0),flag 0 (L 0+(b+1)) i j):=by
 have he: ∑b∈range (14447-L 0),flag 0 (L 0+(b+1)) i j=((j-L 0:ℕ):ℚ):=by
  rw[←tally (j-L 0) (14447-L 0) (by omega)]
  apply sum_congr rfl
  intro b _
  have hb:L 0+(b+1)≤j↔b+1≤j-L 0:=by omega
  simp[flag,hb]
 rw[he,Roof.tail,Nat.cast_zero,mul_zero,sub_zero]
 apply max_le (mul_nonneg p.t (Nat.cast_nonneg _))
 have he':r.t*L 0≤r.z*28892:=by
  rcases h 0 (Nat.zero_le _) with hl|hl
  · rw[hl,Nat.cast_zero,mul_zero];exact mul_nonneg p.z (by norm_num)
  simpa using hl
 have hj':(j:ℚ)≤L 0+((j-L 0:ℕ):ℚ):=by exact_mod_cast (show j≤L 0+(j-L 0) by omega)
 linarith only[he',mul_le_mul_of_nonneg_left hj' p.t]
theorem Stable.advance(p:Stable r n)(h:Stops r L n)
  (hi:i+1≤n)(j:ℕ):
  r.tail (i+1) j≤r.tail i j+r.z*r.y*flag (i+1) (L (i+1)) (i+1) j:=by
 have hz:=mul_nonneg p.z (Nat.cast_nonneg (α:=ℚ) r.y)
 unfold Roof.tail flag
 split
 next=>
  rw[mul_one,Nat.cast_add,Nat.cast_one]
  apply max_le (add_nonneg (le_max_left ..) hz)
  linarith only[le_max_right (0:ℚ) (r.t*j-r.z*(28892-r.y*(i:ℚ)))]
 next hh=>
  rw[mul_zero,add_zero]
  have hl:j<L (i+1):=by omega
  have hd:=(h (i+1) hi).resolve_left (by omega)
  have hm:=mul_le_mul_of_nonneg_left (show(j:ℚ)≤L (i+1) by exact_mod_cast hl.le) p.t
  exact max_le (le_max_left ..) ((sub_nonpos.mpr (hm.trans hd)).trans (le_max_left ..))
theorem Stable.tails(p:Stable r n)(h:Stops r L n)
  (hi:i≤n)(j:ℕ):
  r.tail i j≤r.tail 0 j+r.z*r.y*(∑a∈range i,flag (a+1) (L (a+1)) i j):=by
 induction i with
 | zero=>simp
 | succ i ih=>
  rw[sum_range_succ,mul_add,←add_assoc]
  refine(p.advance h hi j).trans (add_le_add ?_ le_rfl)
  have he:(∑a∈range i,flag (a+1) (L (a+1)) (i+1) j) =
    ∑a∈range i,flag (a+1) (L (a+1)) i j:=by
   exact sum_congr rfl fun a ha=>by
    have:=mem_range.mp ha
    simp[flag,show a+1≤ i by omega,show a+1≤ i+1 by omega]
  rw[he]
  exact ih (by omega)
end

/- IrisRadialMoment -/
section
variable{r:Roof}{L:ℕ→ℕ}
def counter(r:Roof)(n:ℕ)(L:ℕ→ℕ):Form:=fun i j=>
 r.c*flag 0 0 i j +
 r.u*(∑a∈range n,flag (a+1) 0 i j) +
 r.v*(∑b∈range 14447,flag 0 (b+1) i j) +
 (r.t*(∑b∈range (14447-L 0),flag 0 (L 0+(b+1)) i j) +
  r.z*r.y*(∑a∈range n,flag (a+1) (L (a+1)) i j))
def ledger(r:Roof)(m:Form)(n:ℕ)(L:ℕ→ℕ):=
 r.c*m 0 0 +
 r.u*series n (fun i=>m i 0) +
 r.v*series 14447 (m 0) +
 (r.t*series (14447-L 0) (fun j=>m 0 (L 0+j)) +
  r.z*r.y*series n (fun i=>m i (L i)))
private theorem tally_column(i j m:ℕ)(hj:j≤ m):
  ∑b∈range m,flag 0 (b+1) i j=j:=by
 simpa only[flag,Nat.zero_le,true_and] using tally j m hj
theorem Stable.to_counter(p:Stable r n)(h:Stops r L n)
  (hi:i≤n)(hj:j≤14447):r.value i j≤counter r n L i j:=by
 have he: ∑a∈range n,flag (a+1) 0 i j=i:=by
  simpa[flag] using tally _ _ hi
 have hf: ∑b∈range 14447,flag 0 (b+1) i j=j:=by
  exact tally_column i j _ hj
 unfold counter Roof.value
 rw[he,hf,show flag 0 0 i j=1 by simp[flag],mul_one]
 refine add_le_add le_rfl ((p.tails h hi j).trans (add_le_add (p.baseline h hj)
  (mul_le_mul_of_nonneg_left ?_ (mul_nonneg p.z (Nat.cast_nonneg _)))))
 exact sum_le_sum_of_subset_of_nonneg (range_mono hi) fun a _ _=>by simp[flag];split<;>norm_num
theorem flags_mean(p:Placed m n)(a b:ℕ→ℕ)(k:ℕ):
  mean m (fun i j=> ∑t∈range k,flag (a t) (b t) i j) n =
  ∑t∈range k,m (a t) (b t):=by
 rw[mean_series m (fun t=>flag (a t) (b t))]
 exact sum_congr rfl (fun t _=>p.flag_sum ..)
theorem Stable.to_ledger(p:Stable r n)(h:Stops r L n)
  (g:Placed m n):mean m r.value n≤ledger r m n L:=by
 refine(g.mean_le (fun i hi j hj=>p.to_counter h hi.le hj.le)).trans_eq ?_
 unfold counter ledger series
 simp only[mean_add,mean_mul,flags_mean g,g.flag_sum]
end
end

/- IrisAxisPitch -/
section
open Iris71.Certificate
variable{r:Ticket}{u:Cue}{lo hi h i j a b:ℕ}
def denRoof:=2*scale12^2
structure Pitch where
 c:ℕ
 u:ℕ
 v:ℕ
 t:ℕ
 z:ℕ
 y:ℕ
def Cue.pitch(u:Cue)(r:Ticket)(lo hi:ℕ):Pitch:=
 let x:=r.x
 let y:=r.y
 let e:=capE lo
 let d:=2*x*y-y^2
 let α:=u.slope hi+u.α
 let z:=e*(α*(d-x)+u.β*(2*y-1))
 let c:=2*e*(α*(y*88021+(x-y)*28892)+u.β*(y*u.B+28893))
 let b:=2*e*(α*d+2*u.β*y)
 let v₀:=denRoof-2*e*(α*(2*x-y)+2*u.β)
 let v:=max v₀ (2*z)
 ⟨c,b,v,1,0,y⟩
def Pitch.roof(d:Pitch):Roof:=
 ⟨d.c,(denRoof:ℚ)-d.u,d.v,d.t,d.z,d.y⟩
def Pitch.stop(d:Pitch)(i:ℕ):=d.z*(28892-d.y*i)/d.t
def Pitch.good(d:Pitch)(q:Tray)(p k:ℕ):Bool:=
 let n:=p*k
 decide (0<d.t∧3≤p∧p%2=1∧d.u*n≤d.c+denRoof*n ∧
  (88022≤q.x*n∨28893≤q.y*n∨q.A≤n∨q.B≤n))
def ink(q:Tray):ℕ→ℕ→ℕ:=rawMass q.x q.y q.A q.B
def flatUnits(q:Tray)(p l:ℕ)(up:Bool):ℕ:=
 if up then 2*((p-1)*ink q l 0+(p+1)*ink q (l+p) 0)
 else 4*p*ink q (l+(p+1)/2) 0
def diagUnits(q:Tray)(p l a b:ℕ):ℕ:=
 (p-2)*ink q l a+(p+2)*ink q (l+p) b+p*(ink q l b+ink q (l+p) a)
def Pitch.flat(d:Pitch)(q:Tray)(p k:ℕ):=
 sumN k fun i=>flatUnits q p (p*i) (decide (d.u≤denRoof))
def Pitch.diag(d:Pitch)(q:Tray)(p k:ℕ):=
 sumN k fun i=>
  let l:=p*i
  let j:=d.stop (l+p)
  diagUnits q p l (if j=0 then 0 else d.stop l-1) (j-1)
def wall(q:Tray):=6*q.A*q.B*15356474362984
def Pitch.units(d:Pitch)(q:Tray)(p k:ℕ):=
 4*d.c*wall q+denRoof*d.flat q p k +
 4*d.v*column q.A q.B 0+4*d.t*column q.A q.B (d.stop 0) +
 d.z*d.y*d.diag q p k-d.u*d.flat q p k
def costCheck(lo A B cap wall:ℕ):Bool:=
 let w:=4*denRoof*88021*wall
 decide (3*100000000*lo*A*B*cap+w*(16274992000*A*B+12814346*88021*lo*(A+B))
  < w*(57711357*lo*A*B))
def Cue.test(u:Cue)(r:Ticket)(lo hi:ℕ):Bool:=
 let q:=u.box r r.al r.bl
 let d:=u.pitch r lo hi
 u.pre r lo hi && d.good q u.step u.num &&
  costCheck lo (r.al*u.A) (r.bl*u.B) (d.units q u.step u.num) (wall q)
def easyCheck(r:Ticket):Bool:=
 decide (251*Dual.unit≤r.rate) ||
 decide (r.x=4∧r.y=1∧r.bh≤30 ∧
  342500*(2130706433*r.bh+30100)≤r.rate*10000000) ||
 decide (3≤r.y∧0<tinyFee r.x r.y ∧
  402820*(2130706433*r.bh+30100)≤r.rate*10000000)
def checkBook(v:Book)(w:ℕ→ Cue)(lo hi i:ℕ):Bool:=
 let r:=v.row i
 easyCheck r || (w i).test r lo hi
end
section
variable{m W V:Form}{k l n i j a b:ℕ}
variable{f:ℕ→ℚ}{l p:ℕ}

/- IrisRadialConvex -/
section
def ConvexSeq(f:ℕ→ℚ):=Antitone (fun i=>f i-f (i+1))
theorem ConvexSeq.lower(h:ConvexSeq f)(i j:ℕ):
  f i+((i:ℚ)-j)*(f i-f (i+1))≤f j:=by
 rcases le_total i j with h₁|h₁
 · have hh: ∑s∈range (j-i),(f (i+s)-f (i+s+1)) ≤
     ∑_∈range (j-i),(f i-f (i+1)):=
    sum_le_sum fun s _=>h (Nat.le_add_right ..)
   rw[sum_backward,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
   linarith only[hh]
 have hh: ∑_∈range (i-j),(f i-f (i+1)) ≤
   ∑s∈range (i-j),(f (j+s)-f (j+s+1)):=
  sum_le_sum fun s hs=>h (show j+s≤ i from by have:=mem_range.mp hs;omega)
 rw[sum_backward,Nat.add_sub_of_le h₁,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h₁] at hh
 linarith only[hh]
theorem ConvexSeq.chord(h:ConvexSeq f)(ha:Antitone f)(hk:k≤p)
  (hh:((p:ℚ)-k)*i+(k:ℚ)*j≤(p:ℚ)*l):
  (p:ℚ)*f l≤((p:ℚ)-k)*f i+(k:ℚ)*f j:=by
 have ht:=sub_nonneg.mpr (show(k:ℚ)≤p by exact_mod_cast hk)
 have h₁:=mul_le_mul_of_nonneg_left (h.lower l i) ht
 have h₂:=mul_le_mul_of_nonneg_left (h.lower l j) (Nat.cast_nonneg (α:=ℚ) k)
 have h₃:=mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (ha (Nat.le_succ l)))
 linarith only[h₁,h₂,h₃]
theorem Grid.xconvex(g:Grid m)(j:ℕ):ConvexSeq (fun i=>m i j):=
 fun _ _ hi=>g.horizontal hi le_rfl
theorem Grid.yconvex(g:Grid m)(i:ℕ):ConvexSeq (m i):=
 fun _ _ hj=>g.vertical le_rfl hj
theorem Grid.cross(g:Grid m)(l p:ℕ)(h:b≤a):
  0≤ m l b+m (l+p) a-m l a-m (l+p) b:=by
 have hh: ∑k∈range p,(m (l+k) a-m (l+k+1) a) ≤
   ∑k∈range p,(m (l+k) b-m (l+k+1) b):=
  sum_le_sum fun _ _=>g.horizontal le_rfl h
 rw[sum_backward (fun i=>m i a),sum_backward (fun i=>m i b)] at hh
 linarith only[hh]
theorem Grid.line_bound(g:Grid m)(l:ℕ)(hk:k≤p)(j:ℕ):
  (p:ℚ)*m (l+k) j≤((p:ℚ)-k)*m l j+(k:ℚ)*m (l+p) j:=by
 apply(g.xconvex j).chord (fun i k hi=>g.anti hi le_rfl) hk
 push_cast;exact le_of_eq (by ring)
theorem Grid.diagonal(g:Grid m)(hp:0<p)(hk:k≤p)
  (l:ℕ)(hab:b≤a)(hj:((p:ℚ)-k)*a+(k:ℚ)*b≤(p:ℚ)*j):
  4*(p:ℚ)*m (l+k) j≤4*((p:ℚ)-k)*m l a+4*(k:ℚ)*m (l+p) b +
   p*(m l b+m (l+p) a-m l a-m (l+p) b):=by
 have h₁:=g.line_bound l hk j
 have h₂ (i:ℕ):=(g.yconvex i).chord (fun a b ha=>g.anti le_rfl ha) hk hj
 have ht:=sub_nonneg.mpr (show(k:ℚ)≤p by exact_mod_cast hk)
 have he:=mul_nonneg (sq_nonneg ((p:ℚ)-2*k)) (g.cross l p hab)
 apply le_of_mul_le_mul_left _ (show 0<(p:ℚ) by exact_mod_cast hp)
 linarith only[he,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) p),
  mul_le_mul_of_nonneg_left (h₂ l) ht,mul_le_mul_of_nonneg_left (h₂ (l+p)) (Nat.cast_nonneg (α:=ℚ) k)]
end

/- IrisRadialPanel -/
section
theorem sum_inc(p:ℕ):2*(∑i∈range p,((i+1:ℕ):ℚ))=(p:ℚ)*(p+1):=by
 induction p with
 | zero=>simp
 | succ p ih=>
  rw[sum_range_succ]
  push_cast at ih ⊢
  linarith only[ih]
def segment(f:ℕ→ℚ)(l p:ℕ):= ∑i∈range p,f (l+(i+1))
theorem segment_le(hp:0<p){a b c:ℚ}
  (hs:∀k,1≤k→k≤p→4*(p:ℚ)*f (l+k) ≤
    4*((p:ℚ)-k)*a+4*(k:ℚ)*b+p*c):
  4*segment f l p≤2*(((p:ℚ)-1)*a+(p+1)*b)+p*c:=by
 have h:=sum_le_sum (s:=range p) fun i hi=>hs (i+1) (Nat.succ_pos _) (mem_range.mp hi)
 simp only[←Finset.mul_sum,sum_add_distrib,←Finset.sum_mul,sum_sub_distrib,
  sum_const,card_range,nsmul_eq_mul] at h
 apply le_of_mul_le_mul_left _ (show(0:ℚ)<p by exact_mod_cast hp)
 unfold segment
 linarith only[h,congrArg (· * a) (sum_inc p),congrArg (· * b) (sum_inc p)]
theorem flat_segment(g:Grid m)(hp:0<p)(l:ℕ):
  4*segment (fun i=>m i 0) l p ≤
   2*(((p:ℚ)-1)*m l 0+(p+1)*m (l+p) 0):=by
 refine(segment_le (a:=m l 0) (b:=m (l+p) 0) (c:=0) hp ?_).trans_eq (by ring)
 intro k _ hk
 linarith only[g.line_bound l hk 0]
theorem low_segment(h:ConvexSeq f)(hp:p%2=1)(l:ℕ):
  4*p*f (l+(p+1)/2)≤4*segment f l p:=by
 let c:=l+(p+1)/2
 have hs:=sum_le_sum (s:=range p) fun i _=>h.lower c (l+(i+1))
 simp only[sum_add_distrib,←Finset.sum_mul,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hs
 have ht:(∑i∈range p,((l+(i+1):ℕ):ℚ))=(p:ℚ)*c:=by
  have he:2*c=2*l+(p+1):=by unfold c;omega
  have he':2*(c:ℚ)=2*l+(p+1):=by exact_mod_cast he
  simp only[Nat.cast_add l,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only[sum_inc p,congrArg (· * (p:ℚ)) he']
 rw[ht,sub_self,zero_mul,add_zero] at hs
 change 4*(p:ℚ)*f c≤_
 unfold segment
 linarith only[hs]
theorem diagonal_segment(g:Grid m)(hp:0<p)(hab:b≤a){L:ℕ→ℕ}
  (hj:∀k,1≤k→k≤p→((p:ℚ)-k)*a+(k:ℚ)*b≤(p:ℚ)*L (l+k)):
  4*segment (fun i=>m i (L i)) l p ≤
   ((p:ℚ)-2)*m l a+(p+2)*m (l+p) b+p*(m l b+m (l+p) a):=by
 refine(segment_le (a:=m l a) (b:=m (l+p) b)
  (c:=m l b+m (l+p) a-m l a-m (l+p) b) hp ?_).trans_eq (by ring)
 intro k hk hk'
 exact g.diagonal hp hk' l hab (hj k hk hk')
theorem total_segments(f:ℕ→ℚ)(p n:ℕ):
  ∑j∈range n,segment f (p*j) p=series (p*n) f:=by
 induction n with
 | zero=>simp[series]
 | succ n ih=>
  rw[sum_range_succ,ih,Nat.mul_succ,series,series,sum_range_add]
  simp only[segment,Nat.add_assoc]
end
end
section
open Iris71.Certificate
variable{r:Ticket}{u:Cue}{lo hi h i j a b:ℕ}
variable{d:Pitch}{q:Tray}{l p k n:ℕ}

/- IrisAxisStop -/
section
theorem Pitch.stable(h:d.good q p n=true):Stable d.roof (p*n):=by
 obtain⟨_,_,_,he,_⟩:=of_decide_eq_true h
 refine⟨Nat.cast_nonneg _,?_,Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _⟩
 have h':=Nat.cast_le (α:=ℚ) |>.mpr he
 simp only[roof,Nat.cast_mul,Nat.cast_add] at h' ⊢
 linarith only[h']
theorem Pitch.stop_anti(d:Pitch):Antitone d.stop:=by
 intro i j h
 exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left
  (Nat.mul_le_mul_left d.y h) _))
theorem Pitch.stop_cap(h:d.stop i≠0):d.y*i≤28892:=by
 by_contra! hh
 exact h (by simp[stop,Nat.sub_eq_zero_of_le hh.le])
theorem Pitch.left_stop(hi:d.y*i≤28892):
  (d.t:ℚ)*d.stop i≤d.z*(28892-d.y*(i:ℚ)):=by
 have h:d.t*d.stop i≤d.z*(28892-d.y*i):=Nat.mul_div_le _ _
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr h
 rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat] at hh
 exact hh
theorem Pitch.stops(d:Pitch)(n:ℕ):Stops d.roof d.stop n:=by
 intro i _
 by_cases h:d.stop i=0
 · exact .inl h
 exact .inr (left_stop (stop_cap h))
theorem Pitch.right_stop(ht:0<d.t)(hi:d.y*i≤28892):
  d.z*(28892-d.y*(i:ℚ))≤(d.t:ℚ)*(d.stop i+1):=by
 have h:d.z*(28892-d.y*i)<(d.stop i+1)*d.t:=
  (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr h.le
 rw[Nat.cast_mul,Nat.cast_sub hi,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_add,
  Nat.cast_one,mul_comm (d.stop i+1:ℚ)] at hh
 exact hh
theorem Pitch.chord(ht:0<d.t)(l:ℕ)(hk:k≤p):
  ((p:ℚ)-k)*((if d.stop (l+p)=0 then 0 else d.stop l-1:ℕ):ℚ) +
  (k:ℚ)*((d.stop (l+p)-1:ℕ):ℚ)≤(p:ℚ)*d.stop (l+k):=by
 by_cases h:d.stop (l+p)=0
 · simp[h];positivity
 have hp:=stop_cap h
 have hl:=(Nat.mul_le_mul_left d.y (Nat.le_add_right l p)).trans hp
 have hs:=(Nat.mul_le_mul_left d.y (Nat.add_le_add_left hk l)).trans hp
 have ha:1≤d.stop (l+p):=Nat.pos_of_ne_zero h
 have hb:=ha.trans (d.stop_anti (Nat.le_add_right l p))
 rw[ite_eq_right h,Nat.cast_sub hb,Nat.cast_sub ha,Nat.cast_one]
 have he:=sub_nonneg.mpr (show(k:ℚ)≤p by exact_mod_cast hk)
 have h₁:=mul_le_mul_of_nonneg_left (left_stop hl) he
 have h₂:=mul_le_mul_of_nonneg_left (left_stop hp) (Nat.cast_nonneg (α:=ℚ) k)
 have h₃:=mul_le_mul_of_nonneg_left (right_stop ht hs) (Nat.cast_nonneg (α:=ℚ) p)
 apply le_of_mul_le_mul_left _ (show 0<(d.t:ℚ) by exact_mod_cast ht)
 rw[Nat.cast_add l p] at h₂
 rw[Nat.cast_add l k] at h₃
 linarith only[h₁,h₂,h₃]
end

/- IrisAxisArea -/
section
theorem Pitch.placed(h:d.good q p n=true)(g:Grid (mass q)):
  Placed (mass q) (p*n):=by
 obtain⟨_,_,_,_,hz⟩:=of_decide_eq_true h
 refine⟨g,?_,fun i j hj=>grid_zero_at _ (Or.inr (Or.inl (by omega)))⟩
 intro i j hi
 have he:mass q (p*n) 0=0:=grid_zero_at _ (by simpa using hz)
 exact le_antisymm ((g.anti hi (Nat.zero_le j)).trans_eq he) (g.nonneg ..)
theorem Pitch.flat_segment(h:d.good q p n=true)(g:Grid (mass q))(l:ℕ):
  d.roof.u*(4*segment (fun i=>mass q i 0) l p) ≤
   d.roof.u*flatUnits q p l (decide (d.u≤denRoof)):=by
 obtain⟨_,hp,hp',_,_⟩:=of_decide_eq_true h
 by_cases hd:d.u≤denRoof
 · have hs:0≤d.roof.u:=sub_nonneg.mpr (by exact_mod_cast hd)
   apply mul_le_mul_of_nonneg_left _ hs
   have hh:=Radial.flat_segment g (by omega:0<p) l
   simp only[flatUnits,decide_eq_true hd,ite_true,Nat.cast_mul,Nat.cast_add,Nat.cast_sub
    (show 1≤p by omega),Nat.cast_one,Nat.cast_ofNat]
   exact hh
 have hs:d.roof.u≤0:=sub_nonpos.mpr (by exact_mod_cast (le_of_not_ge hd))
 apply mul_le_mul_of_nonpos_left _ hs
 have hh:=low_segment (g.xconvex 0) hp' l
 simp only[flatUnits,decide_eq_false hd,Bool.false_eq_true,ite_false,Nat.cast_mul,Nat.cast_ofNat]
 exact hh
theorem Pitch.flat_sum(h:d.good q p n=true)(g:Grid (mass q)):
  d.roof.u*(4*series (p*n) (fun i=>mass q i 0))≤d.roof.u*d.flat q p n:=by
 have hh:=sum_le_sum (s:=range n) fun i _=>flat_segment h g (p*i)
 rw[←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,total_segments] at hh
 rw[flat,sumN_eq,Nat.cast_sum]
 exact hh
theorem Pitch.diag_segment(h:d.good q p n=true)(g:Grid (mass q))(l:ℕ):
  4*segment (fun i=>mass q i (d.stop i)) l p ≤
   diagUnits q p l (if d.stop (l+p)=0 then 0 else d.stop l-1) (d.stop (l+p)-1):=by
 obtain⟨ht,hp,_,_,_⟩:=of_decide_eq_true h
 have hl:d.stop (l+p)-1≤ if d.stop (l+p)=0 then 0 else d.stop l-1:=by
  have he:=d.stop_anti (Nat.le_add_right l p)
  split<;>omega
 have hh:=diagonal_segment (L:=d.stop) (l:=l) g (by omega:0<p) hl
  (fun k _ hk=>chord ht l hk)
 rw[diagUnits]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 2≤p by omega),Nat.cast_ofNat]
 exact hh
theorem Pitch.diag_sum(h:d.good q p n=true)(g:Grid (mass q)):
  4*series (p*n) (fun i=>mass q i (d.stop i))≤d.diag q p n:=by
 rw[diag,sumN_eq,Nat.cast_sum,←total_segments,Finset.mul_sum]
 exact sum_le_sum fun i _=>diag_segment h g (p*i)
end

/- IrisAxisMean -/
section
theorem nat_sub_up(a b:ℕ):(a:ℚ)-b≤((a-b:ℕ):ℚ):=by
 rcases le_total a b with h|h
 · exact(sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (Nat.cast_nonneg _)
 rw[Nat.cast_sub h]
theorem Pitch.mean_bound(h:d.good q p n=true)(g:Grid (mass q)):
  4*mean (mass q) d.roof.value (p*n)≤d.units q p n:=by
 have hm:=(stable h).to_ledger (d.stops _) (placed h g)
 have hi:=flat_sum h g
 have hj:=mul_le_mul_of_nonneg_left (diag_sum h g)
  (show(0:ℚ)≤d.z*(d.y:ℚ) by positivity)
 unfold units
 apply le_trans _ (nat_sub_up _ _)
 refine(mul_le_mul_of_nonneg_left hm (by norm_num:(0:ℚ)≤4)).trans ?_
 rw[ledger,first_mass,first_full,first_column]
 unfold wall
 simp only[roof,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hi ⊢
 linarith only[hi,hj]
end

/- IrisAxisLine -/
section
def Cue.origin(u:Cue)(r:Ticket)(lo hi:ℕ):=
 2*capE lo*((u.slope hi+u.α)*(r.y*88021+(r.x-r.y)*28892)+u.β*(r.y*u.B+28893))
def Cue.horiz(u:Cue)(r:Ticket)(lo hi:ℕ):=
 2*capE lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2)+2*u.β*r.y)
def Cue.vert(u:Cue)(r:Ticket)(lo hi:ℕ):=
 2*capE lo*((u.slope hi+u.α)*(2*r.x-r.y)+2*u.β)
def Cue.bend(u:Cue)(r:Ticket)(lo hi:ℕ):=
 capE lo*((u.slope hi+u.α)*(2*r.x*r.y-r.y^2-r.x)+u.β*(2*r.y-1))
theorem area_width{x y:ℕ}(hy:0<y)(hxy:y≤x):y^2+x≤2*x*y:=by
 nlinarith only[Nat.mul_le_mul_right y hxy,Nat.mul_le_mul_left x hy]
theorem Cue.line(u:Cue)(lo hi a b i j τ:ℕ)(hy:0<r.y)(hxy:r.y≤r.x):
  (denRoof:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ =
   u.origin r lo hi+((denRoof:ℚ)-u.horiz r lo hi)*i +
   ((denRoof:ℚ)-u.vert r lo hi)*j+2*u.bend r lo hi*((τ:ℚ)-j):=by
 have h₀:=area_width hy hxy
 have h₁:r.y^2≤2*r.x*r.y:=by omega
 have h₂:r.x≤2*r.x*r.y-r.y^2:=by omega
 have h₃:r.y≤2*r.x:=by omega
 have h₄:1≤2*r.y:=by omega
 unfold origin horiz vert bend denRoof
 simp only[tangent,envelope,box,rat,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_sub h₁,
  Nat.cast_sub h₂,Nat.cast_sub h₃,Nat.cast_sub h₄,Nat.cast_sub hxy,Nat.cast_one,Nat.cast_ofNat]
 have hs:(scale12:ℚ)≠0:=by norm_num[scale12]
 field_simp
 ring
end

/- IrisAxisRise -/
section
/- A vertical polynomial of degree τ has root multiplicity j ≤ τ.
The two nonnegative lengths j and τ-j pay the two slopes separately. -/
theorem pitch_rise(a b c z y i j τ:ℕ)(hj:j≤τ):
  let v:=max (denRoof-c) (2*z)
  let d:Pitch:=⟨a,b,v,1,0,y⟩
  (a:ℚ)+((denRoof:ℚ)-b)*i+((denRoof:ℚ)-c)*j+(2*(z:ℚ))*((τ:ℚ)-j)
    ≤ d.roof.value i τ:=by
 intro v d
 have ha:(denRoof:ℚ)-c≤v:=
  (nat_sub_up _ _).trans (by exact_mod_cast (le_max_left (denRoof-c) (2*z)))
 have hb:2*(z:ℚ)≤v:=by exact_mod_cast (le_max_right (denRoof-c) (2*z))
 have hc:(j:ℚ)≤τ:=by exact_mod_cast hj
 have htail:0≤d.roof.tail i τ:=le_max_left ..
 have hv:((denRoof:ℚ)-c)*j+2*(z:ℚ)*((τ:ℚ)-j)≤v*(τ:ℚ):=by
  linarith only[mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α:=ℚ) j),
   mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hc)]
 change _≤(a:ℚ)+((denRoof:ℚ)-b)*i+(v:ℚ)*τ+d.roof.tail i τ
 linarith only[hv,htail]
theorem Cue.rise(u:Cue)(lo hi a b i j τ:ℕ)(hj:j≤τ)(hy:0<r.y)(hxy:r.y≤r.x):
  (denRoof:ℚ)*envelope (u.tangent lo hi) (u.box r a b) i j τ ≤
   (u.pitch r lo hi).roof.value i τ:=by
 rw[u.line lo hi a b i j τ hy hxy]
 exact pitch_rise (u.origin r lo hi) (u.horiz r lo hi) (u.vert r lo hi)
  (u.bend r lo hi) r.y i j τ hj
end

/- IrisAxisDensity -/
section
def density(h a b:ℕ):ℚ:=
 57711357/100000000-162749920/(1000000*h) -
  (12814346/100000000)*(88021/a+88021/b)
theorem density_compare{A B c w:ℕ}(hl:0<lo)(ha:0<A)(hb:0<B)
  (hc:costCheck lo A B c w=true):
  3*(c:ℚ)<4*denRoof*88021*(w:ℚ)*density lo A B:=by
 have hx:=Nat.cast_lt (α:=ℚ) |>.mpr (of_decide_eq_true hc)
 push_cast at hx
 unfold density
 have hl':0<(lo:ℚ):=by exact_mod_cast hl
 have ha':0<(A:ℚ):=by exact_mod_cast ha
 have hb':0<(B:ℚ):=by exact_mod_cast hb
 field_simp
 linarith only[hx]
theorem density_mono{A B:ℕ}(hl:0<lo)(ha:0<A)(hb:0<B)
  (hh:lo≤h)(ha':A≤a)(hb':B≤b):density lo A B≤density h a b:=by
 refine sub_le_sub (sub_le_sub le_rfl ?_) (mul_le_mul_of_nonneg_left
  (add_le_add ?_ ?_) (by norm_num))
 · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by norm_num))
 · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast ha')
 exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hb')
theorem denRoof_pos:0<(denRoof:ℚ):=by norm_num[denRoof,scale12]
theorem Pitch.deficit{a b:ℕ}
  (he:d.good q p n=true)(hg:Grid (mass q))
  (hl:0<lo)(ha:0<a)(hb:0<b)
  (hc:costCheck lo a b (d.units q p n) (wall q)=true)
  (htt:lo≤h)(ha':a≤q.a*q.A)(hb':b≤q.b*q.B):
  mean (mass q) (fun i j=>(3*h:ℚ)/denRoof*d.roof.value i j) (p*n) <
   density h (q.a*q.A) (q.b*q.B)*h*88021*wall q:=by
 have hh:=density_compare hl ha hb hc
 have hm:=d.mean_bound he hg
 have ht:=density_mono hl ha hb htt ha' hb'
 have hw:=mul_le_mul_of_nonneg_left ht
  (show 0≤(4:ℚ)*denRoof*88021*wall q by positivity)
 have hf:3*mean (mass q) d.roof.value (p*n) <
   (denRoof:ℚ)*88021*wall q*density h (q.a*q.A) (q.b*q.B):=by
  linarith only[hh,hm,hw]
 rw[mean_mul,div_mul_eq_mul_div]
 apply(div_lt_iff₀ denRoof_pos).mpr
 linarith only[mul_lt_mul_of_pos_left hf (show 0<(h:ℚ) by exact_mod_cast hl.trans_le htt)]
end
end
end

/- IrisRadialFilter -/
section
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
variable{P:Ideal R}{d w A B i j n:ℕ}{F Q J D N:R}{G:Root F}
variable{q:Tray}{e:Vector5}{U:System}
variable{m W:Form}{k:ℕ}
theorem Law.paid_step(p:Law F J N D G)(l:PlaneLaw P F d)
  (hu:U≤bin (tray F A B) 0 0)
  (hg:Grid (mass (tray F A B)))(hw:Monotone (W i))
  (ho:∀Q∈successive U F i, ¬F∣Q→(n+1:ℚ)≤W i ((vertical F Q).natDegree)):
  6*((finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1))) ≤
   paid (mass (tray F A B)) W n i*planeA F*planeB F:=by
 obtain⟨k,hk,hg'⟩:∃k,(k=14447∨(n+1:ℚ)≤W i k) ∧
   ∀Q∈successive U F i, ¬F∣Q→k≤(vertical F Q).natDegree:=by
  by_cases hx:∃k,(n+1:ℚ)≤W i k
  · exact⟨Nat.find hx,Or.inr (Nat.find_spec hx),fun Q hQ hn=>Nat.find_min' hx (ho Q hQ hn)⟩
  exact⟨14447,Or.inl rfl,fun Q hQ hn=>(hx ⟨_,ho Q hQ hn⟩).elim⟩
 let q:=tray F A B
 have hh:6*((finrank Ω (successive U F i):ℚ)-finrank Ω (successive U F (i+1))) ≤
   6*(finrank Ω (bin q i k):ℚ)-6*(finrank Ω (bin q (i+1) k):ℚ):=by
  have h:=Nat.cast_le (α:=ℚ) |>.mpr (p.success_rank l hu hg')
  rw[Nat.cast_add,Nat.cast_add] at h
  change _≤6*(finrank Ω (bin (tray F A B) i k):ℚ)-6*(finrank Ω (bin (tray F A B) (i+1) k):ℚ)
  linarith only[h]
 rw[mass_six,mass_six,←sub_mul,←sub_mul] at hh
 exact hh.trans (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right (paid_le hg hw hk) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
theorem Law.paid_all(p:Law F J N D G)(l:PlaneLaw P F d)
  (hu:U≤bin (tray F A B) 0 0)
  (hg:Grid (mass (tray F A B)))(hw:∀i<k,Monotone (W i))
  (ht:mass (tray F A B) k 0=0)
  (ho:∀i<k, ∀Q∈successive U F i, ¬F∣Q→(n+1:ℚ)≤W i ((vertical F Q).natDegree)):
  6*(finrank Ω U:ℚ)≤(∑i∈range k,paid (mass (tray F A B)) W n i)*planeA F*planeB F:=by
 have hr:=sum_le_sum (s:=range k) (fun i hi=>p.paid_step l hu hg
  (hw i (mem_range.mp hi)) (ho i (mem_range.mp hi)))
 have h₁:=mass_six (tray F A B) k 0
 rw[ht,zero_mul,zero_mul] at h₁
 have hn:=Nat.cast_le (α:=ℚ) |>.mpr (Submodule.finrank_mono (success_le l hu k))
 have hz:(finrank Ω (successive U F k):ℚ)=0:=
  le_antisymm (by linarith only[h₁,hn]) (Nat.cast_nonneg _)
 let f (j:ℕ):=(finrank Ω (successive U F j):ℚ)
 have hb:=sum_backward f 0 k
 have hzx27:f k=0:=hz
 have hf:f 0=(finrank Ω U:ℚ):=by unfold f;rw[success_zero]
 simp only[zero_add,hzx27,hf,sub_zero] at hb
 rw[←Finset.mul_sum,←Finset.sum_mul,←Finset.sum_mul] at hr
 rw[←hb]
 exact hr
theorem Law.integrate(p:Law F J N D G)(l:PlaneLaw P F d)
  (ha:0<planeA F)(hb:0<planeB F){V:ℕ→ System}
  (hu:∀n,V n≤bin (tray F A B) 0 0)
  (hw:∀i<k,Monotone (W i))(hw':∀i<k, ∀j,0≤W i j)
  (ht:mass (tray F A B) k 0=0)
  (ho:∀n, ∀i<k, ∀Q∈successive (V n) F i, ¬F∣Q →
   (n+1:ℚ)≤W i ((vertical F Q).natDegree))(t:ℕ):
  6*(∑n∈range t,(finrank Ω (V n):ℚ))≤ mean (mass (tray F A B)) W k*planeA F*planeB F:=by
 have hg:=mass_grid (A:=A) (B:=B) l ha hb
 rw[Finset.mul_sum]
 refine(sum_le_sum (s:=range t) (fun n _=>p.paid_all l (hu n) hg hw ht (ho n))).trans ?_
 rw[←Finset.sum_mul,←Finset.sum_mul]
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
  (payments hg hw') (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
end

/- IrisAxisVolume -/
section
open Finset
open scoped Classical
open Iris71.Certificate
variable{r:Ticket}{u:Cue}{lo hi h i j a b:ℕ}
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Flow Ruling Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{P:Ideal R}{F J D N:R}{G:Root F}{H:Raw}{A B n:ℕ}
variable{g:Decoders}{s:K}{t Γ:Finset K}{q:Tray}{d:Pitch}
theorem layer_bin(ha:0<q.a*q.A)(hb:0<q.b*q.B)(n:ℕ):
  layers g s t h (q.a*q.A) (q.b*q.B) n≤bin q 0 0:=by
 intro Q hQ
 apply mem_bin.mpr
 intro e he
 have hb':=sections_le slots ![q.a*q.A-1,q.b*q.B-1] (marks5 g s t)
  (loadWeights (47294+h) (3*h)) (n+1) hQ
 rw[boxSpace,MvPolynomial.mem_restrictSupport_iff] at hb'
 obtain⟨hx,hy,hs⟩:=hb' he
 have hs₀:e 3≤q.a*q.A-1:=hs 0
 have hs₁:e 4≤q.b*q.B-1:=hs 1
 simp only[allowed,Nat.mul_zero,Nat.add_zero]
 exact⟨hx,hy,by omega,by omega⟩
def layerRank(g:Decoders)(s:K)(t:Finset K)(h:ℕ)(q:Tray):=
 ∑n∈range (horizon h),(finrank Ω (layers g s t h (q.a*q.A) (q.b*q.B) n):ℚ)
theorem layer_lower(sp:SupplyPrice7101)(pk:Packet g s t h)(hl:980≤h)(hh:h≤5433)
  (ha:0<q.a*q.A)(ha':q.a*q.A<p7000)
  (hb:0<q.b*q.B)(hb':q.b*q.B<p7000):
  density h (q.a*q.A) (q.b*q.B)*h*88021*wall q*q.a*q.b≤6*layerRank g s t h q:=by
 have he:=sp pk hl hh ha ha' hb hb'
 change density h (q.a*q.A) (q.b*q.B)*(h*88021)*(((q.a*q.A:ℕ):ℚ)*((q.b*q.B:ℕ):ℚ)*15356474362984)
  ≤ layerRank g s t h q at he
 refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by norm_num:(0:ℚ)≤6))
 unfold wall
 simp only[Nat.cast_mul,Nat.cast_ofNat]
 ring
def load(d:Pitch)(h:ℕ):Form:=fun i j=>(3*h:ℚ)/denRoof*d.roof.value i j
theorem Law.layer_upper(p:Law F J N D G)(l:PlaneLaw P F 1)
  (ha:0<planeA F)(hb:0<planeB F)(hA:0<A)(hB:0<B)
  (hd:d.good (tray F A B) u.step u.num=true)
  (hu:∀n i, ∀Q∈successive (layers g s t h (planeA F*A) (planeB F*B) n) F i,
    ¬ F∣Q→(n+1:ℚ)≤load d h i ((vertical F Q).natDegree)):
  6*layerRank g s t h (tray F A B) ≤
   mean (mass (tray F A B)) (load d h) (u.step*u.num)*planeA F*planeB F:=by
 have he:=Pitch.stable hd
 have hh:=Pitch.placed hd (mass_grid l ha hb)
 have hn:(0:ℚ)≤(3*h:ℚ)/denRoof:=div_nonneg (by positivity) denRoof_pos.le
 exact p.integrate l ha hb (layer_bin (q:=tray F A B) (Nat.mul_pos ha hA) (Nat.mul_pos hb hB))
  (fun i _ j k hj=>mul_le_mul_of_nonneg_left (he.mono i hj) hn)
  (fun i hi j=>mul_nonneg hn (he.nonneg hi.le j))
  (hh.right _ 0 le_rfl) (fun n i _=>hu n i) (horizon h)
end
end Iris71.Geo.Radial
end
end
