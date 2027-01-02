import ProximityPrize.SubmissionLower.OrchardCashed19
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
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
open Module
theorem bpi{D:Poly E}(ha:∀H∈I,H^n∣D)
  (hc:(↑I:Set (Poly E)).Pairwise IsRelPrime):
  (∏H∈I,H)^n∣D:=by
 induction I using Finset.induction_on with
 | empty=>simp
 | @insert H L hh ih=>
  have hsub:L⊆insert H L:=subset_insert _ _
  have hr:IsRelPrime H (∏A∈L,A):=
   IsRelPrime.prod_right fun A hA=>
    hc (mem_insert_self ..) (hsub hA) (fun h=>hh (h.symm ▸ hA))
  rw[prod_insert hh,mul_pow]
  exact hr.pow.mul_dvd (ha H (mem_insert_self ..))
   (ih (fun A hA=>ha A (hsub hA)) (hc.mono hsub))
theorem nF9{D:Poly E}{V:Submodule E (Poly E)}
  (hc:∀F∈V,F∈flat.frame E a u)
  (hd:D≠0)(hv:∀F∈V,D^n∣F):
  finrank E V≤aDc a u (n*D.totalDegree) (n*idx D):=by
 have hn:=pow_ne_zero n hd
 rw[←aDh hn hv]
 apply Envelope.rank
 exact Envelope.aDF (fun {_} h=>hc _ h) hn
  (by rw[aDH hd]) (by rw[aDv hd])
def witness(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset K)
  (j:K→J→E)(H:Poly E):=
 dPO k T j 540 H
namespace Branch
variable(p:Branch base I wide)
include p
theorem nGa(hA:C₀⊆I)(ha:∀H∈C₀,3∈H.vars)
  (hx:∀H∈C₀,¬witness k f.aaR j H):
  ¬dLY (nFu C₀) (kYI C₀):=by
 obtain⟨s⟩:=p.bho
 let D:= ∏H∈C₀,H
 have hn:D≠0:=prod_ne_zero_iff.mpr (fun H hh=>(p.atoms _ (hA hh)).1.ne_zero)
 obtain⟨hb,hu⟩:=p.equation hA
 intro hc
 apply hc.not_ge
 refine s.lower.trans (Nat.cast_le.mpr (sum_le_sum fun i hi=> ?_))
 have hil:=mem_range.mp hi
 have hm:Submodule.span E {F | f3C k f.aaR j 540 (i+1) F} ≤
   (Ideal.span {D^(i+1)}).restrictScalars E:=by
  apply Submodule.span_le.mpr
  intro F hf
  change f3C k f.aaR j 540 (i+1) F at hf
  apply Ideal.mem_span_singleton.mpr
  apply bpi _ (p.pair.mono hA)
  intro H hh
  have h:=p.data (hA hh) (ha H hh)
  exact by_contra fun hd=>hx _ hh (hf.extract h.prime h.derivative (by omega) hd)
 have hv:∀F∈s.aDZ i,D^(i+1)∣F:=
  fun F hF=>Ideal.mem_span_singleton.mp (hm (s.rows i hil hF))
 have hw:=nF9 (fun _ h=>(s.proper i hil).cap h) hn hv
 simpa only[D,hb,hu,aDR,Nat.mul_zero,Nat.zero_add] using hw
end Branch
end aaa.bo9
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
def nGE(b u n s v z ε:ℕ):=
 gw0 b u s v z 118023∧dNh b u (dNi*n) s v z 118023 ε
instance (b u n s v z ε:ℕ):Decidable (nGE b u n s v z ε):=by
 unfold nGE
 infer_instance
theorem Active.custom(hH:Active k H a u)(c:Ground base wide)(sub:T⊆f.aaR)
  (hw:witness k f.aaR j H)
  (hc:gw0 a u s v z 118023):gWp H T j s v z 118023:=by
 obtain⟨κ,P,fr,hn,data,_⟩:=c.frame
 have hu:=hH.low
 obtain⟨_,ha,hs,hb,hv,hr⟩:=hc
 have hz:∃i,dPm (s/20) v z i (topδ19 z):=by
  rcases hr with h|h|h<;>exact⟨_,h⟩
 obtain⟨q,hq⟩:=hz
 rw[hs]
 exact fr.nGG hn data sub hH.toTypeCap hH.derivative hH.hp (by decide) hw
  ha hH.hu hq (by omega) (by omega)
end aaa.bo9
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae aaq
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E J:Type} [Field E]
 {H F D:Poly E}{I L:Finset (Poly E)}
 {β ι r t n μ:ℕ}{m:ℚ}{T T₀ S:Finset J}
 {y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}
def nLy(T:Finset J)(g:Poly E→J→ℕ)(H:Poly E):=
 T.filter fun x=>0<g H x
def nLx(I:Finset (Poly E))(g:Poly E→J→ℕ)(x:J):= ∑H∈I,g H x
def nFG(I:Finset (Poly E))(T:Finset J)(g:Poly E→J→ℕ)(H:Poly E):=
 giy (nLy T g H) (g H) (nLx I g)
variable{g:Poly E→J→ℕ}
theorem nFK(he:∀H,∀x,H∈I→Exact (y x) H (g H x))
  (hv:∀x∈T,eval (y x) (∏H∈I,H)=0):
  let k:=nLx I g
  let S:=nLy T g
  gjX I T y (nFG I T g) ∧
   (∀x∈T,Exact (y x) (∏H∈I,H) (k x)∧0<k x∧k x≤(∏H∈I,H).totalDegree) ∧
   (∀H∈I,S H⊆T∧ ∀x∈S H,Exact (y x) H (g H x)∧0<g H x∧g H x≤k x):=by
 let k:=fun x=> ∑H∈I,g H x
 let S:=fun H=>T.filter fun x=>0<g H x
 let m:=fun H=>giy (S H) (g H) k
 obtain⟨hk,hle,hsum⟩:=gkt (e:=g) (fun H hH x _=>he H x hH) hv
 have sub (H:Poly E):S H⊆T:=filter_subset _ _
 have aay (H) (hH:H∈I):0≤ m H∧m H≤(gWq T y H).card:=by
  have eq:gWq T y H=S H:=by
   exact filter_congr fun x _=>(he H x hH).afN
  rw[eq]
  exact⟨sum_nonneg (fun _ _=>by positivity),
   giy.gj3 (fun x hx=>(hk x (sub H hx)).2.1)
    (fun x hx=>hle H hH x (sub H hx))⟩
 refine⟨⟨aay,hsum,?_⟩,hk,?_⟩
 · intro L hL
   exact gWr.part (fun H hH x _=>he H x hH)
    (fun x hx=>(hk x hx).2.1) hL
 · exact fun H hH=>⟨sub H,fun x hx=>
    ⟨he H x hH,(mem_filter.mp hx).2,hle H hH x (sub H hx)⟩⟩
theorem nFG.before(he:∀H,∀x,H∈I→Exact (y x) H (g H x))
  (hl:L⊆I)(hh:H∈L):
  nFG I T g H≤nFG L (gWq T y (∏H∈L,H)) g H:=by
 have heq:nLy T g H=nLy (gWq T y (∏H∈L,H)) g H:=by
  ext x
  simp only[nLy,gWq,mem_filter]
  have hz:0<g H x→eval (y x) (∏H∈L,H)=0:=by
   intro hz
   rw[map_prod]
   exact prod_eq_zero hh ((he _ x (hl hh)).afN.mpr hz)
  exact⟨fun ⟨h₁,h₂⟩=>⟨⟨h₁,hz h₂⟩,h₂⟩,fun ⟨⟨h₁,_⟩,h₂⟩=>⟨h₁,h₂⟩⟩
 unfold nFG giy
 rw[heq]
 apply sum_le_sum
 intro x hx
 have hpos:0<nLx L g x:=
  lt_of_lt_of_le (mem_filter.mp hx).2 (single_le_sum (f:=fun A=>g A x) (fun _ _=>Nat.zero_le _) hh)
 exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hpos)
  (Nat.cast_le.mpr (sum_le_sum_of_subset hl))
theorem nFG.after(he:∀H,∀x,H∈I→Exact (y x) H (g H x))
  (hl:L⊆I)(hh:H∈I \ L):
  nFG (I \ L) (T \ gWq T y (∏H∈L,H)) g H≤nFG I T g H:=by
 have ht:nLy (T \ gWq T y (∏H∈L,H)) g H⊆nLy T g H:=
  fun _ hx=>mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
 unfold nFG giy
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _=>by positivity))
 apply sum_le_sum
 intro x hx
 have h₀:=mem_sdiff.mp (mem_filter.mp hx).1
 have hn:eval (y x) (∏H∈L,H)≠0:=fun h=>h₀.2 (mem_filter.mpr ⟨h₀.1,h⟩)
 have hz: ∑H∈L,g H x=0:=by
  refine sum_eq_zero fun F hf=>Nat.eq_zero_of_not_pos fun h=>hn ?_
  rw[map_prod]
  exact prod_eq_zero hf ((he _ x (hl hf)).afN.mpr h)
 have hv:nLx I g x=nLx (I \ L) g x:=by
  unfold nLx
  rw[←sum_sdiff hl,hz,add_zero]
 rw[hv]
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae aaq
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
section
variable{E J:Type} [Field E]{H F D:Poly E}
 {T T₀ S:Finset J}{y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}{b u β ι r w n lo hi:ℕ}
 {wide:Bool}{m μ:ℚ}{p:giC}
variable{see:Bool}
def nFT(H:Poly E)(T:Finset J)(y:J→ Coord→E)(wide see:Bool):Prop:=
 ∀s v f R:ℕ,gWB H.totalDegree (idx H) s v f R wide see→ gWp H T y s v f R
theorem gjr.project[Infinite E]
  (h:gjr wide see H.totalDegree (idx H) F.totalDegree (idx F)
   D.totalDegree (idx D) (giy S e k) μ)
  (hc:nFT H T y wide see)
  (hs:aCO T₀ y 144500 63000 144500 P adI.Entry.aES)
  (hT:T⊆T₀)(hS:S⊆T)(hF:F≠0)(hD:D≠0)(hp:Prime H)
  (hb:0<F.totalDegree)(hz:∀x∈S,eval (y x) D≠0)
  (hd:pderiv 3 F∉Ideal.span {H})(ha:Accessible (Ideal.span {H}))
  (hk:∀x∈S,Exact (y x) F (k x)∧0<k x∧k x≤F.totalDegree)
  (he:∀x∈S,Exact (y x) H (e x)∧0<e x∧e x≤k x):
  gjI.gj7 F H (fun j=>extract (D^(j+1)) (hs.aDZ j)) 144500 144500≤μ:=by
 obtain⟨n,s,v,f,R,ε,hn,htick,ready⟩:=h
 obtain⟨ℓ,B,hg,hc'⟩:=hc _ _ _ _ htick
 obtain⟨hpos,hf,hr,hh,hm,hv⟩:=ready B ℓ hg
 obtain⟨U,hU,hlo,hhi⟩:=giy.slice (fun x hx=>(he x hx).2.2) hn
 have hne:U.Nonempty:=card_pos.mp (Nat.cast_pos (α:=ℚ) |>.mp
  ((Nat.cast_pos.mpr hpos).trans_le (hlo.trans
   (giy.gj3 (fun x hx=>(hk x (hU hx)).2.1)
    (fun x hx=>(he x (hU hx)).2.2)))))
 have hscene:=hc' U (hU.trans hS)
  (fun x hx=>(he x (hU hx)).1.afN.mpr (he x (hU hx)).2.1) e
  (fun x hx=>(he x (hU hx)).1.adO)
  (sum_pos (fun x hx=>(he x (hU hx)).2.1) hne)
 have hcap:TypeCap H H.totalDegree (idx H):=⟨hp,rfl,rfl⟩
 have ht:gjI.git B H F H.totalDegree (idx H) ℓ U y e k f R:=
  ⟨hcap.model hg.toRoom,ha,hd,hg.pos,hf,hr,hscene,
   fun x hx=>(hk x (hU hx)).1,fun x hx=>(hk x (hU hx)).2.1⟩
 exact(ht.gj5 hs le_rfl ((hU.trans hS).trans hT) hD
  (fun x hx=>hz x (hU hx)) hF hm hpos hlo hhi hb
  (fun x hx=>(hk x (hU hx)).2.2) hh hv).le
theorem gjr.plain[Infinite E]
  (h:gjr wide see H.totalDegree (idx H) F.totalDegree (idx F)
   0 0 (giy S e k) μ)
  (hc:nFT H T y wide see)
  (hs:aCO T₀ y 144500 63000 144500 P adI.Entry.aES)
  (hT:T⊆T₀)(hS:S⊆T)(hF:F≠0)(hp:Prime H)(hb:0<F.totalDegree)
  (hd:pderiv 3 F∉Ideal.span {H})(ha:Accessible (Ideal.span {H}))
  (hk:∀x∈S,Exact (y x) F (k x)∧0<k x∧k x≤F.totalDegree)
  (he:∀x∈S,Exact (y x) H (e x)∧0<e x∧e x≤k x):
  gjI.gj7 F H hs.aDZ 144500 144500≤μ:=by
 have h₁:idx (1:Poly E)=0:=
  Nat.eq_zero_of_le_zero (agS.mpr abo.one)
 have hx:gjr wide see H.totalDegree (idx H) F.totalDegree (idx F)
   (1:Poly E).totalDegree (idx (1:Poly E)) (giy S e k) μ:=by
  rwa[h₁,totalDegree_one]
 have hp':=hx.project hc hs hT hS hF one_ne_zero hp hb (fun _ _=>by simp) hd ha hk he
 simpa only[one_pow,aDk] using hp'
end
section
variable{E J:Type} [Field E]
 {H F D:Poly E}{I L:Finset (Poly E)}
 {β ι r t n μ:ℕ}{m:ℚ}{T T₀ S:Finset J}
 {y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}{U:Finset J}
variable{wide:Bool}
def nFH(wide:Bool)(see:Poly E→Bool)(I:Finset (Poly E))(m:Poly E→ℚ):Prop:=
 let F:= ∏H∈I,H
 ∃μ:Poly E→ℚ,
  (dLX 144500 63000 F.totalDegree (idx F) 0 0 0:ℚ) + ∑H∈I,μ H≤gjs ∧
  ∀H∈I,gjr wide (see H) H.totalDegree (idx H) F.totalDegree (idx F) 0 0 (m H) (μ H)
def nFR(wide:Bool)(see:Poly E→Bool)(L I:Finset (Poly E))
  (p m:Poly E→ℚ):Prop:=
 let D:= ∏H∈L,H
 let F:= ∏H∈I,H
 ∃μ ν:Poly E→ℚ,
  (dLX 144500 63000 F.totalDegree (idx F) D.totalDegree (idx D) 0:ℚ) +
    (∑H∈I,ν H) + ∑H∈L,μ H≤gjs ∧
  (∀H∈L,gjr wide (see H) H.totalDegree (idx H) D.totalDegree (idx D) 0 0 (p H) (μ H)) ∧
  (∀H∈I,gjr wide (see H) H.totalDegree (idx H) F.totalDegree (idx F) D.totalDegree (idx D) (m H) (ν H))
def nFQ(wide:Bool)(see:Poly E→Bool)(D:Poly E)(I:Finset (Poly E))
  (m:Poly E→ℚ)(z:ℕ):Prop:=
 let F:= ∏H∈I,H
 ∃ν:Poly E→ℚ,
  (dLX 144500 63000 F.totalDegree (idx F) D.totalDegree (idx D) 0:ℚ) +
    (∑H∈I,ν H) + ↑(z*803242424113670751:ℕ)≤gjs ∧
  (∀H∈I,gjr wide (see H) H.totalDegree (idx H) F.totalDegree (idx F) D.totalDegree (idx D) (m H) (ν H))
variable{see:Poly E→Bool}{g:Poly E→J→ℕ}
theorem aCO.nFN[Infinite E]
  (hs:aCO T₀ y 144500 63000 144500 P adI.Entry.aES)
  (hT:T⊆T₀)(hu:U⊆T)(hI:gjW I)
  (ha:∀H∈I,nFT H T y wide (see H))
  (hv:∀x∈U,eval (y x) (∏H∈I,H)=0)
  (hi₀:∀H, ∀x,H∈I→Exact (y x) H (g H x))
  (pay:nFH wide see I (nFG I U g)):False:=by
 let F:= ∏H∈I,H
 have h₁:∀H∈I,H≠0:=fun H hH=>(hI.prime H hH).ne_zero
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 obtain⟨hm,hk,he⟩:=nFK hi₀ hv
 obtain⟨μ,hpay,hμ⟩:=pay
 have dGy (H) (hH:H∈I):gjI.gj7 F H hs.aDZ 144500 144500≤μ H:=by
  obtain⟨hsub,hord⟩:=he H hH
  exact(hμ H hH).plain (ha H hH) hs hT (hsub.trans hu) hF (hI.prime H hH)
   hI.degree (gj1 hI.prime hI.pair hI.agt hH) (hI.aeX H hH)
   (fun x hx=>hk x (hsub hx)) hord
 have hr:=hs.gj2 h₁ hI.pair hI.degree
 rw[gj4 hI.degree hI.index] at hpay
 exact gjI.amB.not_ge (hr.trans ((add_le_add le_rfl (sum_le_sum dGy)).trans hpay))
theorem aCO.nFP[Infinite E]
  (hs:aCO T₀ y 144500 63000 144500 P adI.Entry.aES)
  (hT:T⊆T₀)(hu:U⊆T)(ht:S⊆T)
  (hL:gjW L)(hI:gjW I)
  (ha:∀H∈I,nFT H T y wide (see H))(hc:∀H∈L,nFT H T y wide (see H))
  (hU:∀x∈U,eval (y x) (∏H∈L,H)=0)
  (hS:∀x∈S,eval (y x) (∏H∈I,H)=0)
  (hd:∀x∈S,eval (y x) (∏H∈L,H)≠0)
  (hl₀:∀H, ∀x,H∈L→Exact (y x) H (g H x))
  (hi₀:∀H, ∀x,H∈I→Exact (y x) H (g H x))
  (pay:       nFR wide see L I (nFG L U g) (nFG I S g)):False:=by
 let F:= ∏H∈I,H
 let D:= ∏H∈L,H
 have h₁:∀H∈I,H≠0:=fun H hH=>(hI.prime H hH).ne_zero
 have h₂:∀H∈L,H≠0:=fun H hH=>(hL.prime H hH).ne_zero
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 have hD:D≠0:=prod_ne_zero_iff.mpr h₂
 obtain⟨hl,hkl,hel⟩:=nFK hl₀ hU
 obtain⟨hi,hki,hei⟩:=nFK hi₀ hS
 obtain⟨μ,ν,hpay,hμ,hν⟩:=pay
 have eachL (H) (hH:H∈L):gjI.gj7 D H hs.aDZ 144500 144500≤μ H:=by
  obtain⟨hsub,hord⟩:=hel H hH
  exact(hμ H hH).plain (hc H hH) hs hT (hsub.trans hu) hD (hL.prime H hH) hL.degree
   (gj1 hL.prime hL.pair hL.agt hH) (hL.aeX H hH)
   (fun x hx=>hkl x (hsub hx)) hord
 have eachI (H) (hH:H∈I):gjI.gj7 F H
   (fun j=>extract (D^(j+1)) (hs.aDZ j)) 144500 144500≤ν H:=by
  obtain⟨hsub,hord⟩:=hei H hH
  exact(hν H hH).project (ha H hH) hs hT (hsub.trans ht) hF hD (hI.prime H hH) hI.degree
   (fun x hx=>hd x (hsub hx))
   (gj1 hI.prime hI.pair hI.agt hH) (hI.aeX H hH)
   (fun x hx=>hki x (hsub hx)) hord
 have hr:=hs.gka h₁ hI.pair hI.degree h₂ hL.pair hL.degree
 rw[gj4 hI.degree hI.index] at hpay
 exact gjI.amB.not_ge (hr.trans ((add_le_add (add_le_add le_rfl
  (sum_le_sum eachI)) (sum_le_sum eachL)).trans hpay))
theorem aCO.nFO[Infinite E]
  (hs:aCO T₀ y 144500 63000 144500 P adI.Entry.aES)
  (hT:T⊆T₀)(hu:U⊆T)(ht:S⊆T)
  (hL:gjW L)(hI:gjW I)
  (ha:∀H∈I,nFT H T y wide (see H))
  (hU:∀x∈U,eval (y x) (∏H∈L,H)=0)
  (hS:∀x∈S,eval (y x) (∏H∈I,H)=0)
  (hd:∀x∈S,eval (y x) (∏H∈L,H)≠0)
  (hl₀:∀H, ∀x,H∈L→Exact (y x) H (g H x))
  (hi₀:∀H, ∀x,H∈I→Exact (y x) H (g H x))
  (pay:       ∃z r t,aB4 (∏H∈L,H) T₀ y 144500 63000 r t z∧nFQ wide see (∏H∈L,H) I (nFG I S g) z):False:=by
 let F:= ∏H∈I,H
 let D:= ∏H∈L,H
 have h₁:∀H∈I,H≠0:=fun H hH=>(hI.prime H hH).ne_zero
 have h₂:∀H∈L,H≠0:=fun H hH=>(hL.prime H hH).ne_zero
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 have hD:D≠0:=prod_ne_zero_iff.mpr h₂
 obtain⟨hl,hkl,hel⟩:=nFK hl₀ hU
 obtain⟨hi,hki,hei⟩:=nFK hi₀ hS
 obtain⟨z,r,t,hp,ν,hpay,hν⟩:=pay
 have eachI (H) (hH:H∈I):gjI.gj7 F H
   (fun j=>extract (D^(j+1)) (hs.aDZ j)) 144500 144500≤ν H:=by
  obtain⟨hsub,hord⟩:=hei H hH
  exact(hν H hH).project (ha H hH) hs hT (hsub.trans ht) hF hD (hI.prime H hH) hI.degree
   (fun x hx=>hd x (hsub hx))
   (gj1 hI.prime hI.pair hI.agt hH) (hI.aeX H hH)
   (fun x hx=>hki x (hsub hx)) hord
 have hr:=hs.ne6 hp h₁ hI.pair hI.degree
 rw[ndn] at hr
 rw[gj4 hI.degree hI.index] at hpay
 exact gjI.amB.not_ge (hr.trans ((add_le_add (add_le_add le_rfl
  (sum_le_sum eachI)) le_rfl).trans hpay))
end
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
variable{M M₀:Poly E→ℚ}{g₀:Poly E→K→ℕ}
def nFS(k:Type)[Field k][Algebra (Polynomial k) E](T:Finset K)
  (j:K→J→E)(H:Poly E):=decide (witness k T j H)
structure Normal(_:bGa k f j) (I:Finset (Poly E)) (wide:Bool)
  (M₀:Poly E→ℚ)(g₀:Poly E→K→ℕ):Prop extends Distributed f.aaR j I M₀ where
 exacts:∀H,∀x,H∈I→Exact (j x) H (g₀ H x)
 rule:M₀=nFG I (region f.aaR j I) g₀
 direct:¬nFH wide (nFS k f.aaR j) I M₀
structure nFE(_:bGa k f j) (I D:Finset (Poly E)) (wide:Bool)
  (M₀ M:Poly E→ℚ):Prop extends Distributed f.aaR j I M where
 nFJ:∀H∈D,M₀ H≤M H
 smaller:∀H∈I \ D,M H≤M₀ H
 full: ∑H∈D,M H=(region f.aaR j D).card
 failure:¬nFR wide (nFS k f.aaR j) D (I \ D) M M
 aE7:∀z r t,aB4 (∏H∈D,H) f.aaR j 144500 63000 r t z →
  ¬nFQ wide (nFS k f.aaR j) (∏H∈D,H) (I \ D) M z
namespace Branch
variable[CharP k primeK](p:Branch base I wide)
include p
theorem see(hh:H∈I)(hi:3∈H.vars):
  nFT H f.aaR j wide (nFS k f.aaR j H):=by
 intro s v f₁ R ht
 rcases ht with h|⟨h,hc⟩
 · exact p.ahF hh hi _ _ _ _ h
 have hr:=hc.1
 subst R
 exact(p.data hh hi).custom p.toGround (Subset.refl _) (of_decide_eq_true h) hc
theorem normal(hg:nFx I):∃M₀ g₀,Normal base I wide M₀ g₀:=by
 have hn:I.Nonempty:=by obtain⟨H,hh,_⟩:=hg;exact⟨H,hh⟩
 have hex (H:Poly E) (x:K):∃n,H∈I→Exact (j x) H n:=by
  by_cases hi:H∈I
  · obtain⟨n,he⟩:=Exact.aAQ (j x) (p.atoms _ hi).1.ne_zero
    exact⟨n,fun _=>he⟩
  exact⟨0,fun hH=>(hi hH).elim⟩
 choose g he using hex
 have hv (x) (h:x∈region f.aaR j I):eval (j x) (∏H∈I,H)=0:=
  (mem_filter.mp h).2
 refine⟨_,g,asq (nFK he hv).1,he,rfl,?_⟩
 exact base.abd.nFN (Subset.refl _) nFL
  (p.group (Subset.refl _) hn (p.agu hg)) (fun H hh=>p.see hh (p.agu hg H hh)) hv he
theorem advance(hg:nFx I)(d₀:Normal base I wide M₀ g₀)(hA:C₀⊆I)
  (h₁:C₀.Nonempty)(h₂:(I \ C₀).Nonempty):
  ∃M,nFE base I C₀ wide M₀ M:=by
 let A:=region f.aaR j C₀
 let U:=region f.aaR j I
 let S:=U \ A
 have hu:A⊆f.aaR:=nFL
 have ht:S⊆f.aaR:=sdiff_subset.trans nFL
 have hL:=p.group hA h₁ (fun H hh=>p.agu hg H (hA hh))
 have hI:=p.group sdiff_subset h₂ (fun H hh=>p.agu hg H (mem_sdiff.mp hh).1)
 have hU (x) (hx:x∈A):eval (j x) (∏H∈C₀,H)=0:=(mem_filter.mp hx).2
 have hd (x) (hx:x∈S):eval (j x) (∏H∈C₀,H)≠0:=
  fun he=>(mem_sdiff.mp hx).2 (mem_filter.mpr ⟨ht hx,he⟩)
 have hS (x) (hx:x∈S):eval (j x) (∏H∈I \ C₀,H)=0:=by
  have h₃:eval (j x) (∏H∈I,H)=0:=(mem_filter.mp (mem_sdiff.mp hx).1).2
  rw[←prod_sdiff hA,map_mul] at h₃
  exact(mul_eq_zero.mp h₃).resolve_right (hd _ hx)
 have hx:gWq U j (∏H∈C₀,H)=A:=by
  ext x
  exact⟨fun h=>mem_filter.mpr ⟨nFL (mem_filter.mp h).1,(mem_filter.mp h).2⟩,
   fun h=>mem_filter.mpr ⟨nFM hA h,hU _ h⟩⟩
 have le₀ H x (h:H∈C₀):=d₀.exacts H x (hA h)
 have le₁ H x (h:H∈I \ C₀):=d₀.exacts H x (mem_sdiff.mp h).1
 have g₁:=(nFK le₀ hU).1
 have g₂:=(nFK le₁ hS).1
 refine⟨_,ae1 hA g₁ g₂,?_,?_,nFI g₁,?_,?_⟩
 · intro H hh
   have ha:=nFG.before (T:=U) d₀.exacts hA hh
   rw[hx] at ha
   rw[d₀.rule,hLr,if_pos hh]
   exact ha
 · intro H hh
   have ha:=nFG.after (T:=U) d₀.exacts hA hh
   rw[hx] at ha
   rw[d₀.rule,hLr,if_neg (mem_sdiff.mp hh).2]
   convert ha using 2
   congr 1
   unfold S
   ext x
   simp only[mem_sdiff]
 · intro aKV
   obtain⟨α,β,hp,ha,hb⟩:=aKV
   apply base.abd.nFP (Subset.refl _) hu ht hL hI
    (fun H hh=>p.see (mem_sdiff.mp hh).1 (p.agu hg H (mem_sdiff.mp hh).1))
    (fun H hh=>p.see (hA hh) (p.agu hg H (hA hh))) hU hS hd le₀ le₁
   exact⟨α,β,hp,fun H hh=>by simpa only[hLr,if_pos hh] using ha H hh,
    fun H hh=>by simpa only[hLr,if_neg (mem_sdiff.mp hh).2] using hb H hh⟩
 intro z r t hpr aKV
 obtain⟨α,hp,ha⟩:=aKV
 apply base.abd.nFO (Subset.refl _) hu ht hL hI
  (fun H hh=>p.see (mem_sdiff.mp hh).1 (p.agu hg H (mem_sdiff.mp hh).1)) hU hS hd le₀ le₁
 exact⟨z,r,t,hpr,α,hp,fun H hh=>by
  simpa only[hLr,if_neg (mem_sdiff.mp hh).2] using ha H hh⟩
end Branch
end aaa.bo9
end
end
