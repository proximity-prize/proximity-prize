import ProximityPrize.SubmissionLower.OrchardGround19
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
section
noncomputable section
namespace aaa.aeP
open aae
variable{b u n d x:ℕ}
private theorem ncp(hd:0<d)(hh:x≤d*n):nco x d≤n:=by
 unfold nco
 rw[←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hd,Nat.succ_mul,mul_comm n]
 omega
private def form(m u:ℚ):=(2*m-u)*(2*u-1)^2+2*u*(2*u-1)*(4*(m-1)-(2*u-1))
private theorem aa5(hu:0<u)
  (h:77700*form (max b (u+1):ℕ) u≤40000000*(n:ℚ)):ncl b u≤n:=by
 let m:=max b (u+1)
 let s:=2*(m-1)
 let v:=2*u-1
 have h₁:u≤2*m:=by unfold m;omega
 have h₂:v≤2*s:=by unfold v s m;omega
 have h₃:1≤ m:=by unfold m;omega
 have h₄:1≤2*u:=by omega
 have hx:7770000000*((2*m-u)*v^2+2*u*v*(2*s-v))≤4*dNi*n:=by
  apply(Nat.cast_le (α:=ℚ)).mp
  rw[Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₁,Nat.cast_mul (2*u*v),Nat.cast_sub h₂]
  unfold s v dNi
  push_cast [Nat.cast_sub h₃,Nat.cast_sub h₄]
  change 77700*form m u≤_ at h
  unfold form at h
  linarith only[h]
 change nco (f3n s v*((2*m-u)*v^2+2*u*v*(2*s-v))) (4*dNi)≤n
 exact ncp (by decide) ((Nat.mul_le_mul_right _
  (show f3n s v≤7770000000 by unfold f3n;decide)).trans hx)
private theorem narrow(m u:ℚ)(hu:1≤u)(hm:u≤ m)
  (ht:u*(2*m-u)≤41800):77700*form m u≤40000000*(979*u):=by
 have hu':0≤u:=by linarith only[hu]
 have hm':0≤ m:=le_trans hu' hm
 have h₁:=mul_nonneg hm' (sub_nonneg.mpr hu)
 have h₂:=mul_nonneg hu' (sub_nonneg.mpr hu)
 have h₃:=mul_le_mul_of_nonneg_left ht hu'
 unfold form
 linarith only[hu,hm,h₁,h₂,h₃]
private theorem thin(u:ℚ)(hu:1≤u)(hh:u≤145):
  77700*form (u+1) u≤40000000*(979*u):=by
 apply narrow _ _ hu (by linarith)
 nlinarith only[hu,hh,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hu)]
theorem ncl.two(hu:0<u)(hh:u≤145)(h:35*b+118*u≤18957):
  ncl b u≤979*u:=by
 apply aa5 hu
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
private def balance(b u d:ℚ):=40000000*(114*b+979*u+d)-77700*form b u
private theorem nch{b c u:ℚ}(d:ℚ)(hu:70≤u)(hb:b≤c):
  balance c u d≤balance b u d:=by
 have h:(0:ℚ)≤77700*(24*u^2-16*u+2)-40000000*114:=by
  linarith only[hu,sq_nonneg (u-70)]
 have hp:=mul_nonneg (sub_nonneg.mpr hb) h
 unfold balance form
 linarith only[hp]
private theorem ncg{b u:ℚ}(ho:1≤u)(hu:u≤70)(hb:u≤b)
  (hc:b≤322)(d:ℚ)(hd:0≤d):0≤balance b u d:=by
 have ht:u*(2*b-u)≤41800:=by
  have he:=mul_nonneg (show 0≤u by linarith only[ho]) (sub_nonneg.mpr hc)
  linarith only[he,hu,sq_nonneg (u-70)]
 unfold balance
 linarith only[narrow b u ho hb ht,ho,hb,hd]
private theorem ncn{b u:ℚ}(hb:b≤322)(hl:70≤u)(hu:u≤107):
  0≤balance b u 700:=by
 apply le_trans _ (nch 700 hl hb)
 let x:=107-u
 have h₀:0≤x:=sub_nonneg.mpr hu
 have h₁:x≤37:=by unfold x;linarith only[hl]
 have h₂:=mul_nonneg h₀ (sub_nonneg.mpr h₁)
 have h₃:=mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h₁)
 have he:balance 322 u 700=239392500+56848062500*x-300854400*x^2-932400*x^3:=by
  unfold balance form x
  ring
 linarith only[he,h₀,h₂,h₃]
private theorem ncm{b u:ℚ}(hb:b≤299)(hl:70≤u)(hu:u≤112):
  0≤balance b u 0:=by
 apply le_trans _ (nch 0 hl hb)
 let x:=112-u
 have h₀:0≤x:=sub_nonneg.mpr hu
 have h₁:x≤42:=by unfold x;linarith only[hl]
 have h₂:=mul_nonneg h₀ (sub_nonneg.mpr h₁)
 have h₃:=mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h₁)
 have he:balance 299 u 0=110532538600+50207820500*x-243978000*x^2-932400*x^3:=by
  unfold balance form x
  ring
 linarith only[he,h₀,h₂,h₃]
private theorem nci{b u:ℚ}(hu:108≤u)(h:35*b+118*u≤23896):
  0≤balance b u 700:=by
 apply le_trans _ (nch 700 (by linarith only[hu])
  (show b≤(23896-118*u)/35 by linarith only[h]))
 let x:=u-108
 have h₀:0≤x:=sub_nonneg.mpr hu
 have he:35*balance ((23896-118*u)/35) u 700 =
   20915486000+49455437300*x+37171369200*x^2+252680400*x^3:=by
  unfold balance form x
  ring
 linarith only[he,h₀,sq_nonneg x,pow_nonneg h₀ 3]
private theorem ncj{b u:ℚ}(hu:113≤u)(h:35*b+118*u≤23896):
  0≤balance b u 0:=by
 apply le_trans _ (nch 0 (by linarith only[hu])
  (show b≤(23896-118*u)/35 by linarith only[h]))
 let x:=u-113
 have h₀:0≤x:=sub_nonneg.mpr hu
 have he:35*balance ((23896-118*u)/35) u 0 =
   249061952500+440120159300*x+40961575200*x^2+252680400*x^3:=by
  unfold balance form x
  ring
 linarith only[he,h₀,sq_nonneg x,pow_nonneg h₀ 3]
theorem ncl.one(hu:0<u)(hh:u≤145)(hb:b≤322)
  (h:35*b+118*u≤23896):
  ncl b u≤114*b+979*u+700 ∧
  (114*b+979*u<ncl b u→300≤b):=by
 have h₀:1≤(u:ℚ):=by exact_mod_cast hu
 have h₁:(u:ℚ)≤145:=by exact_mod_cast hh
 have h₂:(b:ℚ)≤322:=by exact_mod_cast hb
 have h₃:35*(b:ℚ)+118*u≤23896:=by exact_mod_cast h
 rcases le_total b (u+1) with ho|ho
 · have he:ncl b u≤979*u:=by
    apply aa5 hu
    rw[max_eq_right ho]
    push_cast
    exact thin _ h₀ h₁
   omega
 have h₄:(u:ℚ)≤b:=by exact_mod_cast (show u≤b by omega)
 constructor
 · apply aa5 hu
   rw[max_eq_left ho]
   push_cast
   apply sub_nonneg.mp
   change 0≤balance b u 700
   rcases le_total u 70 with he|he
   · exact ncg h₀ (by exact_mod_cast he) h₄ h₂ _ (by norm_num)
   by_cases ht:u≤107
   · exact ncn h₂ (by exact_mod_cast he) (by exact_mod_cast ht)
   exact nci (by exact_mod_cast (show 108≤u by omega)) h₃
 intro hbad
 by_contra! hc
 apply hbad.not_ge
 apply aa5 hu
 rw[max_eq_left ho]
 push_cast
 rw[←add_zero (114*(b:ℚ)+979*u)]
 apply sub_nonneg.mp
 change 0≤balance b u 0
 rcases le_total u 70 with he|he
 · exact ncg h₀ (by exact_mod_cast he) h₄ h₂ _ le_rfl
 by_cases ht:u≤112
 · exact ncm (by exact_mod_cast (show b≤299 by omega)) (by exact_mod_cast he) (by exact_mod_cast ht)
 exact ncj (by exact_mod_cast (show 113≤u by omega)) h₃
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.bo9
open bn8 MvPolynomial Finset abk.Geometry abk.Protocol boo.boP
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:bon}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:aeH E J}
local notation "ν" => algebraMap (Polynomial k) E
open abk.agR bn6 adI.hI3 aae aeP adI.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open adI ProximityPrize.Benchmark abk.asb adI.nFt
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open aaq Raw
variable{wide:Bool}{base:bGa k f j}
  {I C₀ I₀ I₁:Finset (Poly E)}{S:Finset K}
  {F₀ H₀:ahI k}{W:Finset (ahI k)}
def nFu(I:Finset (Poly E)):= ∑H∈I,H.totalDegree
def kYI(I:Finset (Poly E)):= ∑H∈I,idx H
def ati(I:Finset (Poly E)):= ∑H∈I,(idx H-H.totalDegree)
def region(T:Finset K)(j:K→J→E)(I:Finset (Poly E)):=
 gWq T j (∏H∈I,H)
theorem nGj{x:K}:x∈region T j I↔x∈T∧ ∃H∈I,eval (j x) H=0:=by
 simp only[region,gWq,mem_filter,map_prod,prod_eq_zero_iff]
theorem nFL:region T j I⊆T:=filter_subset _ _
theorem nFM(h:I₀⊆I):region T j I₀⊆region T j I:=by
 intro x hx
 obtain⟨h₀,H,hH,he⟩:=nGj.mp hx
 exact nGj.mpr ⟨h₀,H,h hH,he⟩
theorem d4r(h:∀H∈I,H≠0):
  (∏H∈I,H).totalDegree=nFu I∧idx (∏H∈I,H)=kYI I:=by
 induction I using Finset.induction_on with
 | empty=>
  have hi:=aCn (1:Poly E)
  simp only[totalDegree_one,mul_zero] at hi
  simp[nFu,kYI,Nat.eq_zero_of_le_zero hi]
 | @insert H I hn ih=>
  have hI:∀G∈I,G≠0:=fun _ hh=>h _ (mem_insert_of_mem hh)
  have hh:=h H (mem_insert_self ..)
  obtain⟨hb,hu⟩:=ih hI
  have hp:=prod_ne_zero_iff.mpr hI
  rw[prod_insert hn,totalDegree_mul_of_isDomain hh hp,hb]
  have hui:idx (H*∏G∈I,G)=idx H+idx (∏G∈I,G):=aia _ hh hp
  rw[hui,hu]
  simp[nFu,kYI,hn]
theorem aEO(h:I₀⊆I):
  nFu I₀≤nFu I∧kYI I₀≤kYI I∧ati I₀≤ati I:=
 ⟨sum_le_sum_of_subset h,sum_le_sum_of_subset h,sum_le_sum_of_subset h⟩
structure Bundle(k:Type) [Field k] [Algebra (Polynomial k) E] (T:Finset K)
  (j:K→J→E)(I:Finset (Poly E)):Prop where
 budget20:nFu I≤334
 order:kYI I≤145
 defect:ati I≤81
 pair:(↑I:Set (Poly E)).Pairwise IsRelPrime
 atoms:∀H∈I,Prime H∧0< idx H∧ayJ k (249*178286) H
 regular:∀H∈I,3∈H.vars→ Accessible (Ideal.span {H})
namespace Bundle
variable(p:Bundle k T j I)
include p
theorem degree:nFu I≤335:=p.budget20.trans (by decide)
theorem restrict(h:I₀⊆I):Bundle k T j I₀:=
 ⟨(aEO h).1.trans p.budget20,(aEO h).2.1.trans p.order,(aEO h).2.2.trans p.defect,
  p.pair.mono h,fun _ hh=>p.atoms _ (h hh),fun _ hh=>p.regular _ (h hh)⟩
theorem cap(hx:H∈I):H.totalDegree≤335∧idx H≤145:=
 ⟨le_trans (single_le_sum (f:=MvPolynomial.totalDegree) (fun _ _=>Nat.zero_le _) hx) p.degree,
  le_trans (single_le_sum (f:=idx) (fun _ _=>Nat.zero_le _) hx) p.order⟩
theorem active(hx:H∈I)(hi:3∈H.vars):Active k H H.totalDegree (idx H):=
 ⟨⟨(p.atoms H hx).1,rfl,rfl⟩,hi,(p.cap hx).1,(p.cap hx).2,
  (p.atoms H hx).2.2,p.regular H hx hi⟩
theorem equation(h:I₀⊆I):
  (∏H∈I₀,H).totalDegree=nFu I₀∧idx (∏H∈I₀,H)=kYI I₀:=
 d4r (fun H hh=>(p.atoms H (h hh)).1.ne_zero)
theorem group(h:I₀⊆I)(hn:I₀.Nonempty)(hi:∀H∈I₀,3∈H.vars):
  gjW I₀:=by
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
end aaa.bo9
end
end
