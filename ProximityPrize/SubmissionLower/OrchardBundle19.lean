import ProximityPrize.SubmissionLower.OrchardGround19
import ProximityPrize.SubmissionLower.FixedPriorUnion19
set_option autoImplicit false
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Census
variable{b u n d x:ℕ}
private theorem upper19_le(hd:0<d)(hh:x≤d*n):naU4 x d≤n:=by
 unfold naU4
 rw[←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hd,Nat.succ_mul,mul_comm n]
 omega
private def form(m u:ℚ):=(2*m-u)*(2*u-1)^2+2*u*(2*u-1)*(4*(m-1)-(2*u-1))
private theorem rounded(hu:0<u)
  (h:77665*form (max b (u+1):ℕ) u≤40000000*(n:ℚ)):naG0 b u≤n:=by
 let m:=max b (u+1)
 let s:=2*(m-1)
 let v:=2*u-1
 have h₁:u≤2*m:=by unfold m;omega
 have h₂:v≤2*s:=by unfold v s m;omega
 have h₃:1≤ m:=by unfold m;omega
 have h₄:1≤2*u:=by omega
 have hx:7766500000*((2*m-u)*v^2+2*u*v*(2*s-v))≤4*unit19*n:=by
  apply(Nat.cast_le (α:=ℚ)).mp
  rw[Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₁,Nat.cast_mul (2*u*v),Nat.cast_sub h₂]
  unfold s v unit19
  push_cast [Nat.cast_sub h₃,Nat.cast_sub h₄]
  change 77665*form m u≤_ at h
  unfold form at h
  linarith only[h]
 change naU4 (mid_planeFee s v*((2*m-u)*v^2+2*u*v*(2*s-v))) (4*unit19)≤n
 exact upper19_le (by decide) ((Nat.mul_le_mul_right _
  (show mid_planeFee s v≤7766500000 by unfold mid_planeFee;decide)).trans hx)
private theorem narrow(m u:ℚ)(hu:1≤u)(hm:u≤ m)
  (ht:u*(2*m-u)≤42000):77665*form m u≤40000000*(979*u):=by
 have hu':0≤u:=by linarith only[hu]
 have hm':0≤ m:=le_trans hu' hm
 have h₁:=mul_nonneg hm' (sub_nonneg.mpr hu)
 have h₂:=mul_nonneg hu' (sub_nonneg.mpr hu)
 have h₃:=mul_le_mul_of_nonneg_left ht hu'
 unfold form
 linarith only[hu,hm,h₁,h₂,h₃]
private theorem thin(u:ℚ)(hu:1≤u)(hh:u≤145):
  77665*form (u+1) u≤40000000*(979*u):=by
 apply narrow _ _ hu (by linarith)
 nlinarith only[hu,hh,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hu)]
theorem naG0.two(hu:0<u)(hh:u≤145)(h:35*b+118*u≤18957):
  naG0 b u≤979*u:=by
 apply rounded hu
 have h₀:1≤(u:ℚ):=by exact_mod_cast hu
 have h₁:(u:ℚ)≤145:=by exact_mod_cast hh
 rcases le_total b (u+1) with hb|hb
 · rw[max_eq_right hb]
   push_cast
   exact thin _ h₀ h₁
 rw[max_eq_left hb]
 push_cast
 apply narrow _ _ h₀ (by exact_mod_cast (show u≤b by omega))
 have h₂:35*(b:ℚ)+118*u≤18957:=by exact_mod_cast h
 have h₃:=mul_nonneg (Nat.cast_nonneg (α:=ℚ) u) (sub_nonneg.mpr h₂)
 linarith only[h₃,sq_nonneg (271*(u:ℚ)-18957)]
private def balance(b u d:ℚ):=40000000*(114*b+979*u+d)-77665*form b u
private theorem balance_mono{b c u:ℚ}(d:ℚ)(hu:70≤u)(hb:b≤c):
  balance c u d≤balance b u d:=by
 have h:(0:ℚ)≤77665*(24*u^2-16*u+2)-40000000*114:=by
  linarith only[hu,sq_nonneg (u-70)]
 have hp:=mul_nonneg (sub_nonneg.mpr hb) h
 unfold balance form
 linarith only[hp]
private theorem balance_early{b u:ℚ}(ho:1≤u)(hu:u≤70)(hb:u≤b)
  (hc:b≤322)(d:ℚ)(hd:0≤d):0≤balance b u d:=by
 have ht:u*(2*b-u)≤42000:=by
  have he:=mul_nonneg (show 0≤u by linarith only[ho]) (sub_nonneg.mpr hc)
  linarith only[he,hu,sq_nonneg (u-70)]
 unfold balance
 linarith only[narrow b u ho hb ht,ho,hb,hd]
private theorem nu7t{b u:ℚ}(hb:b≤322)(hl:70≤u)(hu:u≤107):
  0≤balance b u 630:=by
 apply le_trans _ (balance_mono 630 hl hb)
 let x:=107-u
 have h₀:0≤x:=sub_nonneg.mpr hu
 have h₁:x≤37:=by unfold x;linarith only[hl]
 have h₂:=mul_nonneg h₀ (sub_nonneg.mpr h₁)
 have h₃:=mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h₁)
 have he:balance 322 u 630=744125+56804815625*x-300718880*x^2-931980*x^3:=by
  unfold balance form x
  ring
 linarith only[he,h₀,h₂,h₃]
private theorem nu7s{b u:ℚ}(hb:b≤299)(hl:70≤u)(hu:u≤112):
  0≤balance b u 0:=by
 apply le_trans _ (balance_mono 0 hl hb)
 let x:=112-u
 have h₀:0≤x:=sub_nonneg.mpr hu
 have h₁:x≤42:=by unfold x;linarith only[hl]
 have h₂:=mul_nonneg h₀ (sub_nonneg.mpr h₁)
 have h₃:=mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h₁)
 have he:balance 299 u 0=113072550970+50167564725*x-243868100*x^2-931980*x^3:=by
  unfold balance form x
  ring
 linarith only[he,h₀,h₂,h₃]
private theorem no0k{b u:ℚ}(hu:108≤u)(h:35*b+118*u≤23896):
  0≤balance b u 630:=by
 apply le_trans _ (balance_mono 630 (by linarith only[hu])
  (show b≤(23896-118*u)/35 by linarith only[h]))
 let x:=u-108
 have h₀:0≤x:=sub_nonneg.mpr hu
 have he:35*balance ((23896-118*u)/35) u 630 =
   12932154700+49808169085*x+37154625340*x^2+252566580*x^3:=by
  unfold balance form x
  ring
 linarith only[he,h₀,sq_nonneg x,pow_nonneg h₀ 3]
private theorem no0l{b u:ℚ}(hu:113≤u)(h:35*b+118*u≤23896):
  0≤balance b u 0:=by
 apply le_trans _ (balance_mono 0 (by linarith only[hu])
  (show b≤(23896-118*u)/35 by linarith only[h]))
 let x:=u-113
 have h₀:0≤x:=sub_nonneg.mpr hu
 have he:35*balance ((23896-118*u)/35) u 0 =
   340409456125+440296915985*x+40943124040*x^2+252566580*x^3:=by
  unfold balance form x
  ring
 linarith only[he,h₀,sq_nonneg x,pow_nonneg h₀ 3]
theorem naG0.one(hu:0<u)(hh:u≤145)(hb:b≤322)
  (h:35*b+118*u≤23896):
  naG0 b u≤114*b+979*u+630 ∧
  (114*b+979*u<naG0 b u→300≤b):=by
 have h₀:1≤(u:ℚ):=by exact_mod_cast hu
 have h₁:(u:ℚ)≤145:=by exact_mod_cast hh
 have h₂:(b:ℚ)≤322:=by exact_mod_cast hb
 have h₃:35*(b:ℚ)+118*u≤23896:=by exact_mod_cast h
 rcases le_total b (u+1) with ho|ho
 · have he:naG0 b u≤979*u:=by
    apply rounded hu
    rw[max_eq_right ho]
    push_cast
    exact thin _ h₀ h₁
   omega
 have h₄:(u:ℚ)≤b:=by exact_mod_cast (show u≤b by omega)
 constructor
 · apply rounded hu
   rw[max_eq_left ho]
   push_cast
   apply sub_nonneg.mp
   change 0≤balance b u 630
   rcases le_total u 70 with he|he
   · exact balance_early h₀ (by exact_mod_cast he) h₄ h₂ _ (by norm_num)
   by_cases ht:u≤107
   · exact nu7t h₂ (by exact_mod_cast he) (by exact_mod_cast ht)
   exact no0k (by exact_mod_cast (show 108≤u by omega)) h₃
 intro hbad
 by_contra! hc
 apply hbad.not_ge
 apply rounded hu
 rw[max_eq_left ho]
 push_cast
 rw[←add_zero (114*(b:ℚ)+979*u)]
 apply sub_nonneg.mp
 change 0≤balance b u 0
 rcases le_total u 70 with he|he
 · exact balance_early h₀ (by exact_mod_cast he) h₄ h₂ _ le_rfl
 by_cases ht:u≤112
 · exact nu7s (by exact_mod_cast (show b≤299 by omega)) (by exact_mod_cast he) (by exact_mod_cast ht)
 exact no0l (by exact_mod_cast (show 113≤u by omega)) h₃
end Aster71.Layers
end
end
section
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
open Koala73.Loom Blossom Contact.LinearFlex19 Census Layers Contact.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open Contact ProximityPrize.Benchmark Koala73.Pivot7101 Contact.Spring
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open Tests Raw
variable{wide:Bool}{base:MidConcrete k f j}
  {I C₀ I₀ I₁:Finset (Poly E)}{S:Finset K}
  {F₀ H₀:Form k}{W:Finset (Form k)}
def dimB(I:Finset (Poly E)):= ∑H∈I,H.totalDegree
def dimU(I:Finset (Poly E)):= ∑H∈I,idx H
def slack(I:Finset (Poly E)):= ∑H∈I,(idx H-H.totalDegree)
def region(T:Finset K)(j:K→J→E)(I:Finset (Poly E)):=
 hits19 T j (∏H∈I,H)
theorem mem_region{x:K}:x∈region T j I↔x∈T∧ ∃H∈I,eval (j x) H=0:=by
 simp only[region,hits19,mem_filter,map_prod,prod_eq_zero_iff]
theorem region_le:region T j I⊆T:=filter_subset _ _
theorem region_sub(h:I₀⊆I):region T j I₀⊆region T j I:=by
 intro x hx
 obtain⟨h₀,H,hH,he⟩:=mem_region.mp hx
 exact mem_region.mpr ⟨h₀,H,h hH,he⟩
theorem dims(h:∀H∈I,H≠0):
  (∏H∈I,H).totalDegree=dimB I∧idx (∏H∈I,H)=dimU I:=by
 induction I using Finset.induction_on with
 | empty=>
  have hi:=idx_le (1:Poly E)
  simp only[totalDegree_one,mul_zero] at hi
  simp[dimB,dimU,Nat.eq_zero_of_le_zero hi]
 | @insert H I hn ih=>
  have hI:∀G∈I,G≠0:=fun _ hh=>h _ (mem_insert_of_mem hh)
  have hh:=h H (mem_insert_self ..)
  obtain⟨hb,hu⟩:=ih hI
  have hp:=prod_ne_zero_iff.mpr hI
  rw[prod_insert hn,totalDegree_mul_of_isDomain hh hp,hb]
  have hui:idx (H*∏G∈I,G)=idx H+idx (∏G∈I,G):=weight_mul _ hh hp
  rw[hui,hu]
  simp[dimB,dimU,hn]
theorem limits(h:I₀⊆I):
  dimB I₀≤dimB I∧dimU I₀≤dimU I∧slack I₀≤ slack I:=
 ⟨sum_le_sum_of_subset h,sum_le_sum_of_subset h,sum_le_sum_of_subset h⟩
structure Bundle(k:Type) [Field k] [Algebra (Polynomial k) E] (T:Finset K)
  (j:K→J→E)(I:Finset (Poly E)):Prop where
 degree:dimB I≤335
 order:dimU I≤145
 defect:slack I≤81
 pair:(↑I:Set (Poly E)).Pairwise IsRelPrime
 atoms:∀H∈I,Prime H∧0< idx H∧PolyBox k (249*178286) H
 regular:∀H∈I,3∈H.vars→ Accessible (Ideal.span {H})
namespace Bundle
variable(p:Bundle k T j I)
include p
theorem restrict(h:I₀⊆I):Bundle k T j I₀:=
 ⟨(limits h).1.trans p.degree,(limits h).2.1.trans p.order,(limits h).2.2.trans p.defect,
  p.pair.mono h,fun _ hh=>p.atoms _ (h hh),fun _ hh=>p.regular _ (h hh)⟩
theorem cap(hx:H∈I):H.totalDegree≤335∧idx H≤145:=
 ⟨le_trans (single_le_sum (f:=MvPolynomial.totalDegree) (fun _ _=>Nat.zero_le _) hx) p.degree,
  le_trans (single_le_sum (f:=idx) (fun _ _=>Nat.zero_le _) hx) p.order⟩
theorem active(hx:H∈I)(hi:3∈H.vars):Active k H H.totalDegree (idx H):=
 ⟨⟨(p.atoms H hx).1,rfl,rfl⟩,hi,(p.cap hx).1,(p.cap hx).2,
  (p.atoms H hx).2.2,p.regular H hx hi⟩
theorem equation(h:I₀⊆I):
  (∏H∈I₀,H).totalDegree=dimB I₀∧idx (∏H∈I₀,H)=dimU I₀:=
 dims (fun H hh=>(p.atoms H (h hh)).1.ne_zero)
theorem group(h:I₀⊆I)(hn:I₀.Nonempty)(hi:∀H∈I₀,3∈H.vars):
  ActiveSet19 I₀:=by
 obtain⟨H,hH⟩:=hn
 have hc:=p.active (h hH) (hi H hH)
 obtain⟨hb,hu⟩:=p.equation h
 refine⟨fun _ hh=>(p.atoms _ (h hh)).1,p.pair.mono h,
  fun _ hh=>(p.active (h hh) (hi _ hh)).derivative,
  fun _ hh=>p.regular _ (h hh) (hi _ hh),?_,?_⟩
 · rw[hb]
   exact hc.degree_pos.trans_le (single_le_sum (f:=MvPolynomial.totalDegree) (fun _ _=>Nat.zero_le _) hH)
 rw[hu]
 exact(p.atoms H (h hH)).2.1.trans_le (single_le_sum (f:=idx) (fun _ _=>Nat.zero_le _) hH)
end Bundle
end Aster71.Orchard
end
end
