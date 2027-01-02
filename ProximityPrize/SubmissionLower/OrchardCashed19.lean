import ProximityPrize.SubmissionLower.FixedTwo19
import ProximityPrize.SubmissionLower.PairTariff19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{ℓ N:ℕ}{f R ε μ σ:ℚ}{k:J→ℕ}
 {P:ℕ→MvPolynomial Coord E→ Prop}{I:Finset (MvPolynomial Coord E)}
variable{L:Finset (MvPolynomial Coord E)}
theorem aCN.bpx(h:aCN T y a w j V)
  (hp:aB4 D T y a w r t z):
  finrank E V+aDc a w (j*D.totalDegree) (j*idx D) ≤
   finrank E (extract (D^j) V)+aDc a w ((j-z)*D.totalDegree) ((j-z)*idx D):=by
 let W:=flat.frame E a w⊓LinearMap.ker
  (Ideal.Quotient.mkₐ E (Ideal.span {D^(j-z)})).toLinearMap
 have memW (p:MvPolynomial Coord E):p∈W↔p∈flat.frame E a w∧D^(j-z)∣p:=by
  rw[Submodule.mem_inf,LinearMap.mem_ker]
  change _∧Ideal.Quotient.mk _ p=0↔_
  rw[Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
 have hw:W≤flat.frame E a w:=inf_le_left
 have hv:V≤W:=fun p hh=>(memW p).mpr ⟨h.cap hh,hp.divides (h.cap hh) (h.adO p hh)⟩
 letI:=Submodule.finiteDimensional_of_le hw
 letI:=Submodule.finiteDimensional_of_le h.cap
 have up:finrank E W≤aDc a w ((j-z)*D.totalDegree) ((j-z)*idx D):=by
  have hd:=pow_ne_zero (j-z) hp.ne
  rw[←aDh hd (fun p hh=>((memW p).mp hh).2)]
  exact(Envelope.aDF hw hd (aDH hp.ne _).ge (aDv hp.ne _).ge).rank
 have low:aDc a w (j*D.totalDegree) (j*idx D)≤finrank E (extract (D^j) W):=by
  unfold aDc
  split
  · rename_i hfit
    rw[←flat.azT E]
    letI:=Submodule.finiteDimensional_of_le (aDi (pow_ne_zero j hp.ne) hw)
    apply Submodule.finrank_mono
    intro F hf
    refine aDC.mpr ((memW _).mpr ⟨?_,(pow_dvd_pow D (Nat.sub_le j z)).trans
     (dvd_mul_right _ _)⟩)
    have hf₀:D^j∈flat.frame E (j*D.totalDegree) (j*idx D):=
     aCi.mpr ⟨(aDH hp.ne _).le,(aDv hp.ne _).le⟩
    exact flat.azR (by omega) (by omega) (flat.azS hf₀ hf)
  exact Nat.zero_le _
 have hs:Box.aBu (Ideal.span {D^j}) V≤Box.aBu (Ideal.span {D^j}) W:=
  Submodule.finrank_mono (Submodule.map_mono hv)
 have ht:=aDl (V:=V) (pow_ne_zero j hp.ne)
 have hu:=aDl (V:=W) (pow_ne_zero j hp.ne)
 rw[←ht,add_comm (Box.aBu _ V),add_assoc]
 exact Nat.add_le_add_left ((Nat.add_le_add hs low).trans (hu.le.trans up)) _
theorem rNh(a w z b u N:ℕ):
  ∑i∈range N,aDc a w ((i+1-z)*b) ((i+1-z)*u) ≤
   z*aDc a w 0 0 + ∑i∈range N,aDc a w ((i+1)*b) ((i+1)*u):=by
 refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (show N≤z+N by omega))
  (fun i _ _=>Nat.zero_le _)) ?_
 rw[sum_range_add]
 apply add_le_add
 · have eq:z*aDc a w 0 0= ∑_i∈range z,aDc a w 0 0:=by rw[sum_const,card_range,smul_eq_mul]
   rw[eq]
   apply sum_le_sum
   intro i hi
   have:=mem_range.mp hi
   simp only[show i+1-z=0 by omega,zero_mul,le_refl]
 apply sum_le_sum
 intro i _
 simp only[show z+i+1-z=i+1 by omega,le_refl]
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{ℓ N:ℕ}{f R ε μ σ:ℚ}{k:J→ℕ}
 {P:ℕ→MvPolynomial Coord E→ Prop}{I:Finset (MvPolynomial Coord E)}
variable{L:Finset (MvPolynomial Coord E)}
theorem aCO.bpx(h:aCO T y a w N P σ)(hp:aB4 D T y a w r t z)
  (h₁:∀H∈I,H≠0)(h₂:(↑I:Set (MvPolynomial Coord E)).Pairwise IsRelPrime)
  (hb:0<(∏H∈I,H).totalDegree):
  let F:= ∏H∈I,H
  σ≤aDE a w F.totalDegree (idx F) D.totalDegree (idx D) 0 N +
   (∑H∈I,giw F H (fun j=>extract (D^(j+1)) (h.aDZ j)) a N) +
   ↑(z*aDc a w 0 0:ℕ):=by
 let F:= ∏H∈I,H
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 dsimp only
 let v (i:ℕ):=aDc a w (i*D.totalDegree) (i*idx D)
 let tot:= ∑j∈range N,v (j+1)
 let prev:= ∑j∈range N,v (j+1-z)
 have hs:prev≤z*aDc a w 0 0+tot:=
  rNh a w z D.totalDegree (idx D) N
 refine h.lower.trans ?_
 refine le_of_add_le_add_right (a:=(tot:ℚ)) ?_
 rw[add_assoc]
 have hq:=(Nat.cast_le (α:=ℚ)).mpr hs
 rw[Nat.cast_add] at hq
 refine le_trans ?_ (add_le_add le_rfl hq)
 unfold aDE giw prev tot
 rw[sum_comm (s:=I),Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,Nat.cast_sum,
  ←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
 apply sum_le_sum
 intro j hj
 have st:=h.proper j (mem_range.mp hj)
 have left:=st.bpx hp
 have right:=gWn (aDi (pow_ne_zero (j+1) hp.ne) st.cap) h₁ h₂ hb (j+1)
 have adu:=(gWm st.cap hp.ne hF (j+1) (j+1)).rank
 dsimp only at right
 have hn:=(Nat.cast_le (α:=ℚ)).mpr (left.trans
  (Nat.add_le_add_right (right.trans (Nat.add_le_add_right adu _)) _))
 simpa only[aDR,v,F,Nat.sub_zero,Nat.cast_add,Nat.cast_sum] using hn
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
variable{ℓ N:ℕ}{f R ε μ σ:ℚ}{k:J→ℕ}
 {P:ℕ→MvPolynomial Coord E→ Prop}{I:Finset (MvPolynomial Coord E)}
variable{L:Finset (MvPolynomial Coord E)}
theorem aCO.ne6(h:aCO T y a w N P σ)(hp:aB4 D T y a w r t z)
  (h₁:∀H∈I,H≠0)(h₂:(↑I:Set (MvPolynomial Coord E)).Pairwise IsRelPrime)
  (hb:0<(∏H∈I,H).totalDegree):
  let F:= ∏H∈I,H
  σ/gjI.scale≤aDE a w F.totalDegree (idx F) D.totalDegree (idx D) 0 N +
   (∑H∈I,gjI.gj7 F H (fun j=>extract (D^(j+1)) (h.aDZ j)) a N) +
   ↑(z*aDc a w 0 0:ℕ):=by
 have hh:=h.bpx hp h₁ h₂ hb
 dsimp only at hh ⊢
 unfold gjI.gj7
 rw[←sum_div]
 refine(div_le_div_of_nonneg_right hh gjI.gj8.le).trans ?_
 rw[add_div,add_div]
 exact add_le_add (add_le_add_left (div_le_self (Nat.cast_nonneg _) gjI.ne1) _)
  (div_le_self (Nat.cast_nonneg _) gjI.ne1)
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
variable{E J:Type} [Field E]
 {H F D:Poly E}{I L:Finset (Poly E)}
 {β ι r t n μ:ℕ}{m:ℚ}{T T₀ S:Finset J}
 {y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}{U:Finset J}
variable{wide:Bool}
def nKH(wide:Bool)(D:Poly E)(I:Finset (Poly E))
  (m:Poly E→ℚ)(z:ℕ):Prop:=
 let F:= ∏H∈I,H
 ∃ν:Poly E→ℚ,
  (dLX 144500 63000 F.totalDegree (idx F) D.totalDegree (idx D) 0:ℚ) +
    (∑H∈I,ν H) + ↑(z*803242424113670751:ℕ)≤gjs ∧
  (∀H∈I,giE wide H.totalDegree (idx H) F.totalDegree (idx F) D.totalDegree (idx D) (m H) (ν H))
theorem aCO.nKF[Infinite E]
  (hs:aCO T₀ y 144500 63000 144500 P adI.Entry.aES)
  (hT:T⊆T₀)(hu:U⊆T)(ht:S⊆T)
  (hL:gjW L)(hI:gjW I)
  (ha:∀H∈I,dGQ H T y wide)
  (hU:∀x∈U,eval (y x) (∏H∈L,H)=0)
  (hS:∀x∈S,eval (y x) (∏H∈I,H)=0)
  (hd:∀x∈S,eval (y x) (∏H∈L,H)≠0)
  (pay:∀p m:Poly E→ℚ,gjX L U y p→ gjX I S y m →
   ∃z r t,aB4 (∏H∈L,H) T₀ y 144500 63000 r t z∧nKH wide (∏H∈L,H) I m z):False:=by
 let F:= ∏H∈I,H
 let D:= ∏H∈L,H
 have h₁:∀H∈I,H≠0:=fun H hH=>(hI.prime H hH).ne_zero
 have h₂:∀H∈L,H≠0:=fun H hH=>(hL.prime H hH).ne_zero
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 have hD:D≠0:=prod_ne_zero_iff.mpr h₂
 obtain⟨kl,el,Sl,hl,hkl,hel⟩:=hL.orders hU
 obtain⟨ki,ei,Si,hi,hki,hei⟩:=hI.orders hS
 obtain⟨z,r,t,hp,ν,hpay,hν⟩:=pay _ _ hl hi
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
variable{M:Poly E→ℚ}{θ:Poly E→ℕ}
def aDI(T:Finset K)(j:K→J→E)(θ:Poly E→ℕ)(D:Finset (Poly E)):ℚ:=
 (region T j D).card - ∑H∈D,((dNi*θ H:ℕ):ℚ)
structure nF0(T:Finset K) (j:K→J→E) (θ:Poly E→ℕ)
  (C D:Finset (Poly E)):Prop where
 sub:D⊆C
 higher:∀A⊆C,aDI T j θ A≤aDI T j θ D
 lower:∀A⊂D,aDI T j θ A<aDI T j θ D
structure nF1(C D:Finset (Poly E)) (θ:Poly E→ℕ) (M:Poly E→ℚ):Prop where
 high:∀H∈D,((dNi*θ H:ℕ):ℚ)<M H
 low:∀H∈C \ D,M H≤((dNi*θ H:ℕ):ℚ)
theorem nF0.split(p:nF0 T j θ C₀ I₀)(hc:C₀⊆I)
  (hm:Distributed T j I M)(h: ∑H∈I₀,M H=(region T j I₀).card):
  nF1 C₀ I₀ θ M:=by
 have hA:=Subset.trans p.sub hc
 constructor
 · intro H hh
   have h₀:=p.lower _ (erase_ssubset hh)
   have h₁:=hm.part _ ((erase_subset H I₀).trans hA)
   unfold aDI at h₀
   rw[←add_sum_erase _ (fun i=>((dNi*θ i:ℕ):ℚ)) hh] at h₀
   rw[←add_sum_erase _ M hh] at h
   linarith only[h₀,h₁,h]
 intro H hh
 obtain⟨hH,hout⟩:=mem_sdiff.mp hh
 have hsub:=insert_subset hH p.sub
 have h₀:=p.higher _ hsub
 have h₁:=hm.part _ (hsub.trans hc)
 unfold aDI at h₀
 rw[sum_insert hout] at h₀ h₁
 linarith only[h₀,h₁,h]
theorem nFI{w₁ w₂:Poly E→ℚ}(h₁:gjX I₀ (region T j I₀) j w₁):
  ∑H∈I₀,hLr I₀ w₁ w₂ H=((region T j I₀).card:ℚ):=
 (sum_congr rfl fun _ hh=>if_pos hh).trans h₁.total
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
namespace Branch
variable[CharP k primeK](p:Branch base I wide)
include p
theorem amU(hg:nFx I)(hA:I₀⊆I)
  (h₁:I₀.Nonempty)(h₂:(I \ I₀).Nonempty)
  (h:∀M,Distributed f.aaR j I M→(∑H∈I₀,M H)=(region f.aaR j I₀).card →
   gj9 wide I₀ (I \ I₀) M M):
  False:=by
 let A:=region f.aaR j I₀
 let S:=region f.aaR j I \ A
 have hu:A⊆f.aaR:=nFL
 have ht:S⊆f.aaR:=sdiff_subset.trans nFL
 have hL:=p.group hA h₁ (fun H hh=>p.agu hg H (hA hh))
 have hI:=p.group sdiff_subset h₂ (fun H hh=>p.agu hg H (mem_sdiff.mp hh).1)
 have hU (x) (hx:x∈A):eval (j x) (∏H∈I₀,H)=0:=(mem_filter.mp hx).2
 have hd (x) (hx:x∈S):eval (j x) (∏H∈I₀,H)≠0:=
  fun he=>(mem_sdiff.mp hx).2 (mem_filter.mpr ⟨ht hx,he⟩)
 have hS (x) (hx:x∈S):eval (j x) (∏H∈I \ I₀,H)=0:=by
  have h₃:eval (j x) (∏H∈I,H)=0:=(mem_filter.mp (mem_sdiff.mp hx).1).2
  rw[←prod_sdiff hA,map_mul] at h₃
  exact(mul_eq_zero.mp h₃).resolve_right (hd _ hx)
 apply base.abd.gjZ (Subset.refl _) hu ht hL hI
  (fun H hh=>p.ahF (mem_sdiff.mp hh).1 (p.agu hg H (mem_sdiff.mp hh).1))
  (fun H hh=>p.ahF (hA hh) (p.agu hg H (hA hh))) hU hS hd
 intro w₁ w₂ hp hq
 obtain⟨μ,μ₂,hμ,h₀,h₁⟩:=h _ (ae1 hA hp hq) (nFI hp)
 refine⟨μ,μ₂,hμ,?_,?_⟩
 · exact fun H hh=>by simpa only[hLr,if_pos hh] using h₀ H hh
 exact fun H hh=>by simpa only[hLr,if_neg (mem_sdiff.mp hh).2] using h₁ H hh
end Branch
end aaa.bo9
end
end
section
noncomputable section
namespace aaa.aeP
open aaq aaq.gT8
namespace gUc
open gUu
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infix:50 " ≤ₙ " => Nat.ble
variable{V E:giA}{G:gwU}{p:giC}{B U j g:ℕ}{wide pay:Bool}
def bhv(G:gwU)(V:giA)(p:giC)(j g B U:ℕ):=
 let l:=G.ghR p.right j g B U
 let r:=G.gTY p.right B U
 let s:=gjs +ₙ G.cost j g
 let t:=gUn 144500 63000 V.b0 V.u0 0 0 0 +ₙ G.cost B U
 let k:=m p.v j g p.s B U
 let z:=m p.v j g p.s 144503 63003 +ₙ p.eps
 let h:=h p.v j g p.s
 (r +ₙ 1 ≤ₙ l) && (l -ₙ r ≤ₙ p.left) && (t ≤ₙ s) &&
  bGl h k 0 z (720 *ₙ (l -ₙ r)) p.f (144500 /ₙ V.b0 +ₙ 1) (s -ₙ t) p.slope
theorem bhv.sound(h:bhv G V p j g B U=true):G.bhv V p j g B U:=by
 simp only[bhv,Bool.and_eq_true,Nat.ble_eq,gUo] at h
 obtain⟨⟨⟨x,y⟩,z⟩,w⟩:=h
 simp only[gwU.bhv,gwU.abe,dLX,gjo,Nat.zero_min]
 exact⟨x,y,z,bGl.sound w⟩
def gUw(G:gwU)(E V:giA)(p:giC)(wide:Bool):=
 decide ((cv p).primary E wide) && decide (gwU.amB p.right V) && ok p E V p.left &&
 fuK E (fun j g=>fuK V (bhv G V p j g))
theorem gUw.sound(h:gUw G E V p wide=true):
  G.dcl E V p wide:=by
 simp only[gUw,ok,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at h
 obtain⟨⟨⟨a,b⟩,⟨⟨⟨⟨⟨c,d⟩,e⟩,f⟩,g⟩,i⟩⟩,v⟩:=h
 refine⟨a,b,c,d,e,f,g,i,?_⟩
 apply fuK.sound _ v
 exact fun x y=>fuK.sound (fun _ _=>bhv.sound)
def gUv(G:gwU)(V E:giA)(pay:Bool):gwS→Bool
 | .skip=> !decide (G.valid V E)
 | .pay a=>pay && gUd a (double (gUw G E (gwU.aEe E V)))
 | .fork u l r=>gUv G V (E.giS u false) pay l && gUv G V (E.giS u true) pay r
theorem gUv.sound{s:gwS}(h:gUv G V E pay s=true):G.dLS V E pay s=true:=by
 induction s generalizing E with
 | skip=>exact h
 | pay a=>
  simp only[gUv,Bool.and_eq_true,gUe] at h
  rw[gwU.dLS,Bool.and_eq_true,decide_eq_true_eq]
  exact⟨h.1,double.sound (P:=G.dcl E (gwU.aEe E V)) (fun _ _=>gUw.sound) h.2⟩
 | fork top l r hl hr=>
  rw[gUv,Bool.and_eq_true] at h
  rw[gwU.dLS,Bool.and_eq_true]
  exact⟨hl h.1,hr h.2⟩
end gUc
open gUc
universe l
theorem gTt.c7a{V:giA}{A C:ℕ}(s t:ℕ)(p l:gwS)(pay:Bool)
  (h:114≤A∧1400≤C∧0<V.b0 ∧
   gUv (gwU.mk A C s t) V (gSZ.scope V) pay p=true ∧
   (pay=true→small (gwU.mk A C s t) V gwW l=true)):
  gTt.{l} A C V:=
 gTt.dLS s t p l pay ⟨h.1,h.2.1,h.2.2.1,gUv.sound h.2.2.2.1,
  fun hp=>small.sound (h.2.2.2.2 hp)⟩
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open gsR gsP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
theorem gS0:gTt 200 1500 ⟨14,6,174,75⟩:=
 gTt.c7a 1 1 (vo Rs Rs) oo false Kq
theorem gS1:gTt 200 1500 ⟨14,76,94,110⟩:=
 gTt.c7a 1 1 (vo (vo Rc oo) (vo Rvb (vo (ho (vo oo (ho Rm Rc)) Rc) (ho (vo (ho (vo Rm (ho oo (ho oo RO))) (vo oo (ho Rp oo))) Rm) Rga)))) oo false Kq
theorem gTc:gTt 200 1500 ⟨14,111,54,145⟩:=
 gTt.c7a 1 1 (vo (vo Rc Rc) (vo (vo Rc (vo (ho (vo Rm Rm) Rc) Rm)) (vo (vo Rm Rr) Rc))) oo false Kq
theorem gTm:gTt 200 1500 ⟨55,111,94,128⟩:=
 gTt.c7a 1 1 (vo (vo Rc Rc) (vo (vo Rp (ho (vo oo (ho (vo oo (ho oo Rm)) (vo oo (ho Rp oo)))) Rvb)) (vo (ho (vo (ho (vo (ho oo (vo Rr (ho oo Rm))) oo) (vo (ho (vo oo (ho Rs oo)) Rc) (ho (vo (ho Rs oo) oo) Rc))) (ho oo Rga)) (vo Rs Rp)) (ho (vo Rm Rr) Rga)))) oo false Kq
theorem gTn:gTt 200 1500 ⟨55,129,94,145⟩:=
 gTt.c7a 105000 3572797 (Rw 0x301d9cb497e9839b42a7a04b7fa86e2c15695ce2866d3f015dd04d54bc2b872b85b6) (vo (ho (vo (ho (Rf 0x617a20a32b88cab781a33af09e096903ba700b03feef617eae5e0e083ffc92fd104b429b6101c0529e85de8bb10136834cec59ea06969e37b8fe0296c732ee96249a687503da72e02a639125011) (Rha 0xce3386e4496ecb0880f91bbb381014e083500d064a251013285895a82e0123ff7097981afa01205c17eb96f1d39653895687c10a0586bab5e060044843e421b08a3e383267b9e0c07d42f8fa03503f214a3e169e6ce6899ff3ce1c048be4cd30ba)) (RI 0x142822920ae8b6f4e8064169a9c36feb601e0140bd06c0b556f9e99f00819fe48f2bb60dfe706d0fd2bd07afa15150b009d01a4081738aa09407710c669ff72d82ab0e00a7dd0a9d1508fde4902c14fd9f317abd8e757011e52b0e416ed900f925b0d12eb6f8381cc99f013c0959c90f04c136202513e5ca45399b1d5608137ae24431409e4ce74890c58c93067848e6fc81a5be7df50cbce9088baf)) (vo (ho (ho (Rha 0xb1229e533a91b1de00eacf2e061eb58dd4b0170629eb0018871c8b902e122b15a12b3deecb04605b3a25f78c498b0a88bce2874e0b3c030e614f05649ff1cf360e19c82f4ead47a1174b005606406bbddbd78966faab0922fc43e6061fcd4ae06c) (Rnc 0xe5090224b0538e1000dd88d950231925e1401307e9db7f1e5bc6bf802c34d9aa314fbcac5c02a07667fd650616f4a488f91311840c9a7b6e709a)) (vo (ho (RK 0x9c21fc9188583baf82af00b51e175510a9304b0923ccedcdd04892e097c658c050e3b4cd3d0820829b148fd3697b5c8921e1a3680d7e00a0f1ee) (Rha 0xbbd6185404990b9302a002204d19a46796d019089f733898f2852e38868c09aae1230cf68406907e58852567bb092a11cd3a882c0cf8e15ff1aa07f77ee55e1435a91887d3fe2f5116a533ee18c072b5b70a0ccd8d44913eb0db380c63ec64a1ef)) (ho (Rn 0xf27814d62a0af99800cee836f729cb4c1a805d0c331d18e7afe08ae0152f15845204280e541700febf04cb3f47e52880d8aeeac02564e92bc0f8) (RWa 0x10c9693a10d40c09000cb3e20052bfa311880b00d7bef67642d3c220814e08c67321e6182ca10f)))) (ho (ho (Rl 0x1753e5f1077b3908f804d349210448a04ffe01f11dafcb7cf24a416c006e6f28ba3229b1670036) (Rnc 0x1c9e5228a74c281d78043c379104fdc7b91600e133b4b0cae71463a700639d72393cc3c88fe02d113f7ed3040a90fde8081bcbd9b31f869bb30b4)) (Rpd 0x1cffa2d4470a0fa308040688885572b7b92d055191148f715b290ce0804d4628694bb0ec35d08317c7500bc4a2292d60077ddde083b6a526cb11618077cd22f98fc002805d20b94144666efea037159ac1b1eabc511b9807a9875fd3832a326e054)))) (ho (ho (Rva 0x319a7b4645990e1178057204a906b3b0bf5b252385a9815da8fd003c805561f08c729c75eed0c030636d7155886829b005f40e87066672d8532522e329ca922aa53b2e806b0b87075daaa6f231a83716a54f9c9ab759e805e0492816d703d29b0c02f464fff5ca65e8c90069577a5f6193315872522c50cb775349d570e8066e1d92856bd4ce27bb3212713e9da59103fd808a3e1cb5489cb26fe26617adfc5c3fd51a35f8095ed2d9c367b907625061fac87b5d6f64baf50088b95145424faf0c8bb215370ddfb350ff07180a5a7a4ff31260d2b950612be69c5c37f202f2009761d7e4314bf2a80bb118c44c017985b0a9100e20739da198b3aebcbb0) (vo (Rl 0x290e9d0e958660f60804e3d696b591cdca8a00c1f6954fb874e0cf6900533a76b449079b9b401e) (ho (vo (Rh 0x2ee68294e466fa0a9005360b88c672623a801a82dad8b29f02e877f18059bf086862b1dd64e1a8) (Rba 0x32e658631a1786aa7805075d6c6700ed081d252)) (RRc 0x293fb6d602acba62000428f0a2e658c4c5850d82ff8b5d9a2ad7a8e40056cd2da96b20922d9061)))) (ho (vo (ho (vo (Rh 0x226d00b251f0c3d1d80393db0415b6ed3fd90211f8550ca2ec039e2c00403513db539d3190507c) (Rn 0x2a2e166373415748d8031184bea6f13339c801a24a1869e9e0862d5b8034aa02a966ffaaecc09028fee8fa64065844580385ba2b064e7cfabb04f)) (RSd 0x26bc12dc753954b7a8030da97f66ae87b5cf024226240a1ded821d7b0036cdac0d60ca3a962041)) oo) oo))) true Kq
theorem gTo:gTt 200 1500 ⟨95,76,174,110⟩:=
 gTt.c7a 292772 6274255 (vo (vo (ho RV RV) Rs) (vo (ho (vo oo (ho (vo Rp (ho Rm Rc)) Rc)) RV) (ho (vo (ho (vo (ho (va 0x6912f0160703e17114bffb17048) Rc) (va 0x6c13b0126d639984c084591b507)) (vo oo (Rrc 0xdbe9e01dd512c51b8b1b1644a0e6cfaf00f8eb8338938b48cc2507))) (Rrd 0x164f26672978a565f2e125a5bcd1bf913bceb59d438393807398e8fd52ba411e802296161e81f50e7152d5229a2e41607fd03a54bfea6)) (vo (ho Rvb Rc) (ho (vo (ho (Rw 0x2c54dcce7f78babecfd3bddb5838cf61f2bbc17227053300d35ebc0a6435155c524d) Rc) (vc 0x168da66116c619797e54b2a9958133324270282c5)) (vo Rp (vc 0x1693e649c696fd883e5186812209b4530ba3f33ea))))))) (vo (ho (vo (ho (Rf 0xbd0d90e934c3a78b85fb6fc6c709250ddca00b087ddd61c39485fed0fe9da686f0492d785b01c0967377ae8d85d07089cc9e79fd064f92859bb4052b834368b7447b496861bc422029b20fbe011) (Rha 0x1894726bd77abfb268440f70b120f46c9ae100d0e160bee805cfee778d2c3635f4092f84d270120d525db09c7120bca272cb6c5d605654298d06009f9a329b102e13730e1eee95d807a3b4a1d03508acb3cb3b58f891d230f8a012604757b3390ba)) (RQa 0x2383fc3d87dbaac6881684246f1349b1a9a6014266fad946371f163081fc1c0720198a6dbe501d1d4436636b77621e5826012411d141b90e0402c213b0b934b77a873483243be234167e2e93200f162edcd2c5eda18c003a190d3220ea0fadf90251e981ca3c2a6722440368c7351213913d71125b13fc657f29357e40884d97acbf80c4cc3b098ff)) (vo (ho (ho (Rha 0x169fd7195b47a5d58841ae68ce21d73337180170eb6572fbc33fdc9a0cf2c8f76512464e6590460bdc9d90903810cb61c66be158c0b0c56f3214f0cc777060033b7e2b0cc36c7df811163f5790640f6d512f85ad1ca6526820256f305f83606006c) (Rnc 0x1cbc04fd9f99b727703ee01d6d12178f311f01312b2bfb449355e9600cef3e5159146dad60602a1028d16f73ba4b672a0445fe5aa0c5d096b609a)) (vo (ho (Rl 0x1692e2421b7da33728ca3257e4116a5c67e504b14780020a93a1248c230e6b13f20dc9f25af082) (Rvc 0x1aae2ef9fb575d8fc8c6a6cc98818d2db61701911ad56a703b0642ed1a8fb6ffc511e4f64450690f5857175186afa6ab2b51dcb440cd3bde011aa1635190641b70660aa3832829ba0ea629a1d18c)) (ho (Rh 0x232f3f5be12b4393903cf30b860258dc17d105d1fc6138e5c0a8fcc083dd79179c2396365fe0f8) (RWa 0x21c37aa8eac5e2ad903a4d68e5829e7f54980b01c9415c4ed0b145bf0612df0d1c208c32e2e10f)))) (ho (Rf 0x334567b33292be98d011a06da3f4b4fa733300e2a7fb706e1838b8ad81b6a44cef36879d55302d29c4550d28117be538132e1e12c41154604a01f215a5180120c58de101d3c29db02fad979a9036) (vo (Rve 0x2d188816b22742888021b917afc380a1f47e1162cec5b393e78a7a048199670ae3408f5434603729237ec3bb0d752c98224986052351e8860a054) (RId 0x38de86d750102ded98110fc75e2502bedf5b055))))) (ho (RDb 0x50abe155ea998cc3500c79df5ae6c8cb7e0a0235ff7bb138591846cb00f0eaa68e7c56816160004911dd9be32b7d3ff812d07e85f63cd9cac00014224942a035ac657100e95b7280562c9eccd00c3454ed85192e72e4f010e62bc5a45f6e5fd301e5a92157bc9d0f98f7811039dcfa7227194cb00044d15e02495cc34418157531af45b09b3e500015573ada6491ae7ab580df5ae9e86a62a950b0c04058d44c94170508a811eb8018b5428216d51a83af1399eb95bca27781be1764b54399955870052f527678c54b23e79017d8695ef409c0763126635384a6bf6f59885c820c3f12ac1ea64f8de25d) (Rkb 0x42d9ff54683c7c1a600bede1918669622cd30243c2958fa1dfc78aea00db5f03505b6d7e6870414b9c462f7bea8340f80afbec2f669865f95201a3c903e8e117e803ff00d6f731d756479c623021))) true Kq
theorem gTp:gTt 200 1500 ⟨95,111,174,145⟩:=
 gTt.c7a 71167 3526249 (vo (vo (Rd 0xb9326031cc1f2045c33da1bc16e58b13032affadf1560674263002) (RF 0x1a5a9c033ed44896ca88e3146400c661602076da34798e32bc6376a6582702527f7e84830160abd07d)) (vo (ho (Rw 0x2c94ecc3eefbdadeba06b423787f67233bd9433a66c19f00c381e3e85755c70b024b) (vo (Rd 0xdc7fe0113b57692cbe3c1d5576c6e0df00a16f2298e52fba9a224b) (ho (vo (Rd 0xe0f16010a14fb36385097606186705fb009e1a8f3ad6f08e6c20c3) (ho (RSc 0x2cb74c9dcd208af10c88907a8b3a512433487e97e596859533f8ee5d21168e0f59066c3478c68d8f84b1663273f4c70b69ce17b5aa18c0e08c8a4d3867162b36545df8a169375f9c11614c00b15aba33529) (vo (Ry 0xb17f3225be71cba9c3c67c889441008ff00d320c962e5649504989713a1b167d29170391c7b6645bf) (Raa 0x165d3649ae602d7c863534252b57f572500cb4a0c)))) (vo (ho (va 0x7091b007238539b610b568cb0c3) Rc) Rs)))) (ho (vc 0x17e49e62b9dd25d23b8e85fdc1651d16472405b92) (vo (ho (vo (ho (RGa 0x5b3d19341031a64b197b95651ab545cd5c0658a6cb4b1f27b04cb4c352e2a8aca44b0669620a499e29694ae55557aa182a4688fed67676e128d90dcdc3) (vo (Raa 0x1697ce4a1ce8b58aa53de03d2e011672fa7807b8e) oo)) (vc 0x1754de479e5cbdb63cdd6611327b25b510b22a480)) (vo Rs (Raa 0x173bde373209a1bbe2e01d70de3427f55f659864a))) (Ry 0xc0da717abece4faca38df8860d996ac1286775cf18150e3ce22279e5ab7a515d08aa98974cbcf2448))))) (vo (ho (vo (ho (Rf 0x73f9e18317c3d2d0023179ea9a0980c9ac800b050719038552b664f05df989cb004b938a3101c05f0257fce12e356603d32d4f8706ad26e018fe03239f774d9a3e45f894a30344b02aad8d19011) (vo (ho (Rl 0x581a9c2d208a3aa604ba899b3707d8b39f5035050b852e918ef65840d9011e4e9048d0b4d20ba) (Rvc 0x7fb0c8eaeb1ee082845dd37700097e74d0d01205e1e077d7710b3650d09ea266006aab5300060053036d97ac24102719333b36dd0499e0b0cbb7061ba79da771023038da52b21e8051c535d047b)) (ho (vb 0xa48757c259f8e40601a2bb049f0d2e0e02a095) (Rn 0x88e71733057ab02d01776d35311c24e962647d0a053e4bf365ee4e0023e79398b0d4dcaec347c0c4e20dd0e14374b68185a7ed410edcfb7c9174)))) (RI 0x17410e3de161ebaa700855ebb9437d15285f0140e144b9aacc9686bb80b63fdd6e2c19402ce06d12a00ea6a0a4db97600e126977c1771c234b07713486a47fecc07cda80e0ae9333155ff252802c16d4e88da1da65c74813aa637a017a0c9da025b0eb07085bcb05483e0178d3a6160f57b84fc025155352f456963e4c40145e153a814b73ac0d4890d8051da228efe4a7822a3df58d0cd12f8fe8ff)) (vo (ho (ho (vo (Rjb 0x812366022c7f177d046794cc8312b98bd4f0460558c860e9265816f8960907d340d667ab4f14f04de37315307a2ba092c0932c9d09668d827bb907197c7a3ed4969d8048265f8ff117a2cda4064067533fcc87e0aadd8c8aca69090a88d9f3d47f0679d6871754f4eca0d0d658ab50704075d847e05ce3ded47339081e1a221ed23804dbd2e33bb8) (vb 0xd94fa5212dc58cdf01606145571ed5b7181017)) (vo (Rha 0xa412fd2c9f2e7c5a843ec77db91501d663502a07338e2661de1b0d48a84fe14b70f0b0913609a0671309793642574014ac398e000a9dff654bbb063f860f9823ef2bb89f585466c0e3a92f9a90105a34acd04ce616a293bd5c908d0a0355ff2bba) (Rf 0xee8b6ef97a2eebd9814636aa572582c32090130c4e89426b2e9e3dc02170659a21d017be1233a0d3789afe49258533014e4e74712347920d12d30af0b2c20d491960f8221e3deb21b52e77cbbbc))) (vo (ho (vo (ho (Rl 0x83425409aa079eb50b0f4332510fd86c6c51ee074733fa53ddc29a1958e4bb8fc0b36e17bdbbd) (Rvc 0x9409e08b8a4b3c7b0b9499c96e10a32ed7508206ca355c4733786cc92b8ec71a70d00d17622c906df8bc42031960df559699c945097ab4673bbf079f595bb5f5a701015bdd137020b93eb819bbe)) (Rh 0xc7198c8787c45d9b8423d1a661177dbdc3804b0b49490eb00834fe08430ae91971651addeabc0)) (vo (ho (Rha 0xa5857cee41bd53848c15434ab5116bac1e118c078f5acf6fdf2f86593735bfa3a0d9d66be81ef078ba51d4928e794557963333c609ef4bbeebc3072bf0cba59717d4e931721de230d4f51b07bc207351f97d16566df7d699c1660109b5245debc1) (Rke 0xb63f306e91a6c3620c78bc2a091243245240690ad26d04bbaded6120c3b7547e211dff3378bc7085b06223c61706fc94261edaed0e386ae241aa083b60571c61df666597bf768150a62d3c6cbc607f46627c045d6d9113cdab1a400deb17ac1bc507e312fb61c4109e9588c3075b30a292f686bc4)) (ho (Rf 0xc8741670cec809cf83fede3f5819e27e0febcb0b650f5f52e7c448b069838b9811592eafacbca0bfa248c71f08917504043d19ad194aecdbbbc90aeb0b3a213938bca86a0794886151644b73bc8) (RWa 0xd16a68b3bb966fb203f9db0b511a7966f9dbcd0be0c45f74c7d84d20690820bec160eface9bcc)))) (ho (Rf 0x129020afeae527aa10139da631a29ec171a305d0f3cb3717ff066aef02064b5f192052cb57b17010b12d9fd98da3749813f812b0a27b95c0c20f80dbd6df1d157379ca820df6fe6a1eabe63a3267) (ho (vo (Rf 0xf90b0063b25e61da81f7398fac2328bd99e10f0df44f33f8cb8d33d02b42e82e11e6a41e2fbd00ed6c7d39d88dbf8601fa6d398722545f282bcf0d519c25c4202bbcd82b82bff3e1db56adecbce) (Rac 0x115027c5152caf7970180bd2181281c3cb333471240dc3dc6fa71ccd0133af83742c2938b41480107dda0048eabccbc81836fcbd227262f9a0bd1)) oo)))) (ho (ho (Rvc 0x1b2ebce76e832370b006c89fcfd455e1fe8d01f11cb293d514be1d9d809ef096fa358feb79e03610017c28ee07b43fa80cebcf12f2c0e3c721481124e6a340275270a980a90f62292edc07f21192) (vo (Rl 0x16ecbbe5f54f75a42809297efbd3d2eaa81a02d14b9630788f98ed1800c11965cf323fdfd500b4) (Rf 0x1e7079ac8b0e84e4400613d2b9f52a69b45a00e1a77058e27f4119e28075592b7247ba5d8d20f91b41c3416d513b355006607832b4d261dcef0cf1781946ceb3881dda807a5cd73e4322eff871ad))) (vo (ho (vo (ho (Rl 0x149ed751c73dbedb280b968d34937849d9ca14113fee937e45d2a15200dacda39f316e0c97133b) (Rvc 0x16f3b342ef2d50bcb80b51b72a43aaa034cb05414f50db153284e52780d463c3d53554b5e5a142131c945a7b327eb8000fdc250a5301b84eedbd2150bbcad814cf731500d86c6be932e4bb44d482)) (ho (vb 0x19887fafb30584a46008e206709412061af30ec) (RWa 0x199975eb1399fd619808b76e4be44127bf30162179d72fa78c00cdb2809ec9dd863e89190bb230))) (vo (ho (RGc 0x141c8d41a5c5d8e1000fb7e98f1315be29a3483) oo) oo)) (ho (ho (vo (Rn 0x1c3f0f7f6ccf7c13d0070e45b584d4bf2a360831a359d4b4c116a690007dbf8c6847a8015492371bf0fb94273a28197007336a0ed4a11f4b01348) (RWa 0x1ed5cefc8f447b404805f1275a9564b077cc12e1cbe57fb569b4ae1a80681b080150962824c238)) oo) oo))))) (ho (ho (vo (Rz 0x2377ec8d1d9d23c7d00937082c44b40a265626619acd32faf992e0e900c85fbc0037bfc1e87902218e2a51e8a2df75900b25869fa43b0da12026616c916b3a994f132400db09659b321f6a84b902140a9e3f597da44c400c652daa63174a55755061a0cb666ccda921390126b4c97a1a0cddcc8bd3) (ho (vo (RN 0x2c4e09838a3b80b1e80799e1b9c593eb45081a8) (ho oo (vo (vb 0x3134aae2356da0cfc806b8f54536608292d3252) (Rn 0x36ff66109fee41c32805c7b015871d9b1c0b0c03309ee6656fcdc3cf0061ddb3776cb870ad3508375745e4e3ebf2f90805fb1e4ff6e84f5b400c0)))) (vo (Rn 0x2d054cb9bc1c6af7f8069ec57c563516b5a01a826498014c6275dd2680780576bd57b619d1d9032dc6c1e373d1753be807103bc045db20d9951a8) (ho (Rcc 0x34c5c63b3916ff9a5805bb73bbb70f2be2fe50833e5ce473702d5a76805ea8482b6ed5c185850832d58214d7dab3d6900644513246a2412fcb252) (RBa 0x34868edf90659d501805e2b73576e3ee3d34252))))) (vo (vo (Rh 0x210c27e4856194144806422a2794bc49e67d01e1bc3a3c79bbb8822e00977f30893dfbbd5c3073) (ho (vb 0x25ade6b010896d1fc8091ab2ff8528761150040) (Rn 0x27876aaaf40c1ce9a005591c6c95ebb5815200c222923e353df1db61005b016f3256444752521e2675b6be428e679268067f1ab3b573dcaa48130))) (ho (vo (Rf 0x2fcc181702f1c3491807cf44fe26b1f239d300128c2c6254e7f68c828087444d4c5f5140f831e72e7be0f761b4d26388086e109716648326a500127a77383c84f8630c0070f693b95bcdaa8b9903) (RUa 0x3047d24347503f62f807ab6c0e36d3d616ba004347f0aabfa6dd2d568078de7cbe7044365e0003)) (RNd 0x2d8b5b012c017e62b80517aa7ff67ab4d3c20d83162fec3ab7aaa1ba0062cf1b397053b0a260612a8e83f49cee43ae20064cbf6176403e71c9139)))) (ho (vo (ho (vo (Rf 0x2433f2495f75ba0ee004e01f3205f0d659540212021b4d922c6ee61d8057790de254a8457000ca20f3f0b60f678dcd48055d473b856ff0492c07c1d2934d6db130f14d805f5d3be14d7b32dda150) (RNc 0x2d038cb59b57e9d330043f992ed6c9d37f3114329a4cbe5a9e4af5c38046adaebf67ac49a8c0902bb912e75320b09280048d7eb9d681282bbf04f261282f8b5b0b9d6b804e870b10603b1e6910bc)) (vo (vo (ho (Rl 0x2182d75970b87f2f78051aeddc65cf81bd5209c1fe9dcff8dfb336d28057710488572f53473161) (RK 0x24c0a42bc4a0c7c96004d2598816411a1fa304122a94636afc872d458052d554cb5e16c08b111a210668b2184e5d7bc0054f362755acf03c4c151)) (ho (Rh 0x2746d1ea8ba0e9679804815dadc66accce540a0257de7e618275f486004ab49fbe635181cd612f) oo)) oo)) oo) oo))) true Kq
theorem gTq:gTt 200 1500 ⟨175,6,255,75⟩:=
 gTt.c7a 1 1 (vo (ho RO (vo Rm Rm)) (ho Rvb (vo (ho oo (vo Rm Rm)) (ho Rc (vo (ho oo (vo Rm (ho oo Rm))) (ho oo (ho Rc (vo Rm Rr)))))))) oo false Kq
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open gsR gsP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
theorem gTr:gTt 200 1500 ⟨256,6,335,40⟩:=
 gTt.c7a 4736080 4823061 (ho Rs (ho RV (vo (ho oo (vo oo (ho (RFa 0xbfa831e184f6570b96f2ac6bbd4) (vc 0x284edf0b71bca5023ebf57636c608d8d2fb4e773c)))) (ho Rc (vo (ho (vo (RVb 0x2800bee362851903be5a72faf014b04d331f9b353) (RVb 0x27f506c77fb5090cf387e1a296093b0da124f7ecf)) (vc 0x284eded3adcd411805fd6d16bb8a58ae34fa61f71)) (ho (vo (RVb 0x27f506b403de95169ad243fe56b791ae1513244a7) (RVb 0x27f506a2a87f95203dd7c3b61e0d9c6e88dcbe859)) (vc 0x284326a8e098e92ad45b13ee313c22cf166066315))))))) (vo (ho (Rgc 0x3fd1fb1091c15312683b62860b32f7af6b3001454c42308c721aa9260678386107158b6ae2401d30abb7761d4e2f82f83c289ea5b13ff6f92e00f1aab016a953995eb902d88490ba1361400af016121f8f1778df5705d054cea18500c348a01701b36ac3dd4b3102c8c410ac5bf58f0d866741500d32c03aacf1879dab5426dc9993d067d3dd3f0122610fe4ed241eedf7149b079552067d772d900b09f5c9cfd345249a58f249e979e06132fe2701008483334745d8e866b4b1a3db7e02846dcea011) (vo (RPd 0xccf6727be5c68c1ce950725b6361b80e49f6018808d1dcd292e5e901950e3d8f0c167992f9001333096407636fce61b910631f5ca1ac197ca701744bacc7a06e56b538c26f5659d907d0457d1022) (Rn 0xb1058e629245140db03dddbdc8a4e5ca303c0289a7a5e336bae36f5686b442447138d31222302691676fc54fb94c08f841fb3f3763af1c9a8100e))) (ho (ho (Rzc 0x5d1450dc98d823ca580becf111d6e5230c1200045f3bf0a7002d71c680a1e0de5b69df8836900034f179d60dd63830000d41df206536232a26001396fbea5b33fef4e20167894fd842c8e22e90052728bddfc56437ec581219a3dda4021c6dee0052dc023e15f161294e81a1065f861e36399e1027) (RC 0x88d3accf8865971d280e42db4347c19dabb104a6d11f32b79944b76300d4ded675766dea7760007074f70b50e4d5974819e0fd5934bb121f3a00c)) (RT 0xbd5efe5f89d3f2ceb81af38878c66f9e021204d931d547f29bfed83381a8aa39e95a66d4e0901a))) true (by decide+kernel)
theorem gTs:gTt 200 1500 ⟨256,41,295,58⟩:=
 gTt.c7a 2260417 3283227 (ho (vo Rs Rr) (vo (ho Rc RV) (ho Rc (vo (ho Rc RV) (ho RV (vo (ho Rc (vo (RB 0x27d9e02ca76644406a43a5b3219) (RB 0x2870e028358d7b42ceabf8b6219))) (ho RV (vo (RB 0x292870227a473a48c6991ed9bd5) (ho Rs (vo (Rd 0x52d98039dc80e09abcce3fed7ae2950401da5b9e54c9154c479bd6) (ho (RB 0x2962201ae172a14ec176a503317) (vc 0x5312c6845c9212d337051755f119baf10b06e4f9)))))))))))) (vo (ho (vo (RTa 0x2087e0115377dbae687dc2aa9c80dff9d08d00d1dfc141ff276ae46a9f4602e85706b32da4b0120cce460c633f14d4907d976bfb708bcf694e00b0a3ce82dab2524ccf9a49460f20045fa70b701c0668657be6b12fd6188088bf12f0619db387010050dcb54da0378d379a22b8de26028a6d28f011) (ho (Rna 0x21e2fb13af31053e001f2d3aad9143b34edf00f139672d0a8534ca8981a39f1f461365653d30160ccae1117e301a70302f6e57fca0c3b1c15d01b) (RK 0x27d209a8b85b8f97001cd67374430ddb50e30142f471d7b6ca11b50403169933fa172a3daad01d20c5e46c728fc842103140204d112a7b573802c))) (RUc 0x69038bf34a6a19aeb01d1a9ab5452abf80cb0285aaec9890262f255b032400aca83bd541138026567592d8dab9de7b901f39c69503e41d7a2100e41011a0137e552a3781f34ad26436d89605a01f3e6634c129ad508a287fed8d62f25292b544018370546a0a7bfed6a0a0168bcd3912c57cd950194b5345ea71a713fa289e38aef0017b80930b0131e53434ba444f7dfe0806f7f0f51b7a030c9017285e63b1426b51c419f31b913390819622d4022)) (RMc 0x57896e0f64f40c02881182dd50b5a6f5dcb302451c74ce271d6baf7d80c603e439613c9c88a01a45255a5397aef63e881176530834ecdcb4ef021492834d38794d678e009513ca20673bf57710234878973bbf82087918072130d7a7a76f5ed70003776e7615caf26461009607d64b6205115f40013f9e977067fc385d080c5b04cd851072eece00c360c7fee38763a14081168ea8614131a4c7401e3f398a20dde7255d6006a88f54a7206bf5130002fdfea45f3fa88f29008b8bf73a5aa4c36e1001350bfc9c4750ed134806201099e6a25f9e1c00028b332a3deea36d90807f74238653274d3dc00129f40e2b4056fbedc00c6cc41e6430c87a580051d98479a9ad7ff0e380ac72a01440060390e00514de9b4f8d5df410a00f8083a172fdfdf96c0071de05b5ddd3283b2380e37b79821cb9a75b2027)) true (by decide+kernel)
theorem gS2:gTt 200 1500 ⟨256,59,295,75⟩:=
 gTt.c7a 786325 2516758 (ho (va 0x2981901f6c63f5528d7bd20dbd8) (vo (va 0x2392d0625fc67d2fa662c1860a9) (ho (va 0x2cf910152d83ea68ff0eb38d509) (vo (ho (va 0x2874d0227483344c3592a828bd9) (vo (va 0x26c3b027d6876b4399b57d07219) (ho (va 0x293af02002c760506c83d86cbda) (RP 0x14bf29a7f7c9c4cb8d8dcd1594033f3d53e966c60294ab37a7df0897de378aa2bba962b7953df53b30506f6723855cd28587aa3d5808ce44ed46150a03)))) (ho (vo (RPa 0x158ee1b231b0d4ef2a800775c464713ebbf2a9b185493203646089ab0bb62ff277b62aec1018263d585ccd79cf2937d) (Rwa 0x1683a1606c6c553c6bbef7e4b71ad5c2658e150bc2c12830d8372aa2b9ba9f4ca6ab2d08121acc1638596a060c47b3d48b1fe39294aa0737042907ab5a)) (vo (ho (vo (RPa 0x153ed1aa920634e396b15375a3effbbe553c941905447a0353fc8e4afafafb5151402a9f301a51c21f5a70b32e8bbdc) (Rpa 0x15d9c19550f7950d093d76755e254ac04e46978d42b324324c84629f77fcfb4eab134ee7ecdc1dff00556fc6a007db93a1beec71d67f22c2f9f2194907)) (vo (RMb 0xabc58c1cfd00a7f5189eaba8e5aec1fe0f52d4ca154bc9a17d16f4ecc328f4857f2c22beea223827c2abdc32cdc76a9e414ea424abbcb847e3013f81c054c7e6da532053809bcee9571f92cef90057f4c0) (Ry 0x2c2742e284c4ca502326b8e9c0cc5f8375b3420e057e7460ad027d46deb4d8894747455044413c5b7))) (ho (RGa 0x16e6b15ac128155c576dc4a4a121024412532e5542ca842dc328cca67473aede9b9fd6284458425d5058d045f8e5ec9494c92a53545997b7057fbd4f0d) (RM 0x2e41227e227d4aeea4d188687c32718afcb9685405a98c57f850715430c9252d2a8a4dd0ea941025d)))))))) (vo (ho (vo (ho (RL 0xa42a17b39b79dd980518d9dc2908ec02fd000b085a8ca2ec92efea9923021edef04734b1cd01c055671b4c11753d8805a2e9d59b062b2db05010037da39b832d473bf90f682c66702e9a717601101d9dd93522962c518f3cfe8f4c020ebbb791fa) (Rke 0x18c2cedef2eb9227a84ef84653d0eaed872100d105419a8da287c57484fd3c5aab0c162c1b10950ed6523f61e4818ae910abd51ed08e5d4f190120e30403253575040935a9502ed90543a2fe00600a0b7e6a9e23b8755913efd791b07746d6f003508c1dab52e80ae190abc8153156045f3bbda0ba)) (RLc 0x1e165302963487c97812c3f1aa933d8d947f0141574f79d98c5f3cdd0133a5254b2a25530b22151541ef9cf72227f0801eb60ef9a2896e78fe06d1cf50f7d476afb4a102a21aaaa514f05543f07716ede0f22131fc95581eb0bf05a14500a5a702c143e91a9a4ea2b54f82aa62713010ce612391911643a29a66427ac6481449efeec167ccc3a100f10cabe66bd4754b9902146def890e678f33e025113fca51ddb5047530138c508a313c47a4d70160b18c0d7b40afc3c4022a443ba50c6dc76d601b)) (vo (ho (Rz 0x1ee4441769b7e360304fe2f06e91fd68306a0131c5adef3d3757504a9434fd6e310fe7bdc6a02a17b14fc476cdf6cc10505b2b87a1c3470b7901715d95b6c33535f85414084eb9b30e23101800460cd34b7a9f8ec7a1c8fc449c18810b8a95c4064109d188b3943fad19357598942205d043e9a06c) (RG 0x2f8b8092ec7a5d5d784f4b2246e26d9f420101826de6f35440a014d884f8c58536235fb852b05d296711a806ad606a293fe34bc1413aec25b601922b8ca8bb27d0d1a09415f36f4411cdf681404b)) (ho (ho (Rl 0x287966adb0115a98e01288179b53de85fcd801f21ad1b74cac4f97e981fb9ae1c32d4c81172036) (RDd 0x2f1dade5a88ab1fb7012087b99149299a14100e2a158ce459e2e6e5e816f5a5e753fc16dd2e0f92d0ab5cad5d71289c8127703f7242ec8fc810cf257fc4abff528af4c01e3fce3fb36abb505802d22eb046363cb7e86802a509be512d0840e8a0b4)) (Rpd 0x355f9e99c71e9c234011fc5bc004d549a5760552fa995b3c45968b28816e7a1c8c43585da7708330f97141428b2597682a15eec06349dcd89c1162fa73f6713201760181e205ba913cb9e67de0372c447a2c2b127f82b02a2598c71320488b0f054)))) (ho (ho (vo (Rz 0x1ef9c6d9c7832cc2a008bdd835b481ca34e100516d741d0de25745ec80c8aef0be35cd391710071a5f12a35203c38f2808352027741411aa760051271d0e5f1a19156b00bb14ebbe30ace23b00070f0b3cbdac88fbf7280b12ada292f9a4d3b200713f417f929066f9cf80d44621511927dc4b5039) (ho (Rdc 0x2be099862b788557b004aeb2e4d6ebb06dff00028bfa93ef1dfc3c63804fa6225368abb623c0062a3e90719e76f17130049e108c26c7104e7e000273268323e4182641004e84eb426675153dd00627284d49c6f90c7ac8055074bec61ea7adc90032367c76835a6334368061a56bd755993c94e001) (vo (Rh 0x2930800a2d3a5f1a58067701e205d80b8f55001264593df669cb766c8064a75313598e05d9a001) (ho (Rcc 0x2be708d573d1c93630051cd3fe46d16e754d0062a5142a813839f98f8050be25046ae1a33120062a3a61504b049040d80576ce29e662d2d3d9003) (RBa 0x2d5b8721408d4c15d0059aa05fd6a6d8af35003))))) (vo (vo (Rn 0x263119e89e44638e700b46addef46d35220801e22fac81dc5553cb9400d9caaead3eddb6e8e2531e6c1bf2ced71972580c00fa2e63a26cb8a1073) (ho (vb 0x25726ab0ae201df8c008d6c19aa4e53bed5d040) (Rn 0x2eb5fc23b43b55a4e808420c150570cd963f00c29ca598fb433c8546009950ac994f0ee1a6b21e2a83739f25290513f0088bbf741514a19984130))) (ho (vo (Rn 0x2ce26c981607e00ff006b6968b866b08f0930012705fdef8e83cde9a807b2d7b695b342b3821e72c2762a9c017faf3f006a04bfb1617196d52001) (Rba 0x308a8f7d225e9a769005bc1bf846eabd8c13003)) (RNd 0x340846720b0f5fd4700734fdb576067d71d40d8326c0bcc30c25810c8068cf895e69e6365270612d224cab68c04a33000764ed6195dccb79b9139)))) (ho (vo (ho (vo (Rf 0x31f278184e08dfbe180b11e444e54f2e84980212db23b8672e6cca0d00d66b07b04b9b3a2ca0ca2be88838bf9fb77ef80b26610324e871cde107c282d2d6e008c7894f80d7be496b45d6baa97150) (ho (RC 0x3603b606a9f6d3c0400821aaa446014847ef04f32992d5c430bd99b40082e723cd5c211f42a1db312916ad06eecd6d60097459bf056eed39310bc) (vo (Rh 0x373903843522da5ea809607293d5e534564f09033c9ee86ceb2b064d00969c1b255ad19de981af) (Rba 0x355ba57759c600e04808a7eba7d5ff72ca0d250)))) (vo (vo (Rf 0x36accbe27875216af80d123689f584c259ef04134cc71cd0f791e3a580e8c5dc7752cef055611a30cfa2fa701713b0080d1e81cb752a32112609c2f2bab05d6977e9c080e99223de4d7758595161) (ho (Rh 0x37c31d316e848b14c00b02cd9465b92f59db0a03485caa29dad48f9580b09f9da3586b36e1912f) oo)) oo)) oo) oo))) true (by decide+kernel)
theorem gS3:gTt 200 1500 ⟨296,41,315,49⟩:=
 gTt.c7a 2220733 3519054 (ho (vo Rm Rr) (vo (ho Rc (vo oo (ho oo (vo (RB 0x1f5db18ba241ec08c7efa54abdd) (ho oo (Ru 0x4ae0ad4b757a79d93bd891ac4867721808e71ef0020c1f0515a4f99246c1f9c45031)))))) (ho RV (vo (ho oo (vo (ho oo (RLd 0x4b6d4d37246329fbff772d5c0a51ea59af4c2f67a22f4704bb0444a28cfef29390314b26fd3e2a9849ea9dcca75c1feccf98dc1f2b84221db304d7f5e74269e6f8bc0031)) (ho oo (Ru 0x4be27d30cc5f8218f70350d3f6c39d5b0f2c1916024c9304a2e13e62c7648a2a5031)))) (ho RV (vo (ho oo (RLd 0x4c57ad1c4a42da3ab8e6fc83b51dcb5ca848c9a3e26db2039c8ec3635d884e45e0a34c28cd26f706b22a580ae54bd7bdb85be2406533825e2704800671b2ea6285a91031)) (ho Rm (ho (RXd 0x16120e04c9f2ebc87924ffacc1842792b0358f96db381117138f0a3) (vc 0x26434684156bbd2a574ca049b993592ef07a35021))))))))) (vo (Rgd 0x5e54d8dc7ad5a6c2d8158651859508baf14e02850ef115288ef47d690253669a5d3a59209930264eb47ecac2b8f91db0170e1ea473c79146bd00e364807eeccfa7344185ed1e82612472efa640182e2707862cb15f61597bea65e7f127c6fd6c0194299b8248b1505eb30752584bee171af2daa01319a133285a412b6dd85eff46ae01b1e6a3140172283a005f96b47855171b2280bf07f527ce302222e0bb8b477bf371a01527bb7c7302d9c6600142e2b81b7bde12064f0246123886160271dbb01d1da1140e403cf48cf81689191db141d6873f00f10d45d52bd41bedd78128ff75f0136352c070160ad762ca058b680af821c3314140c37d37cb01b1c4330ced49cc3c7485cfbd75880dc38795600d196b79c433496c39997263f149106986ce02012146a20d936c082856073f25538e06968157200b053a78a3bb72d074785c7c48c720616867740100411adcf48301abc793166a3ec702876f42f011) (ho (ho (Rzc 0x3db89708a8823f793804d3374376e5a81efd0002f7f97ac0c77bdc958044b82d2f69ac4237c000234ffb428a1c8dcc4005981d1ec5344c52520012483b565ba25f9b07008dd029bf42eabd76500519819d55df662df1080794e83214013e6b8d0051e46b770dbc6713e300ac47ec221e32d22a6027) (Rqd 0x55d6034b6c801af0480567cfc167c707be7904a46a91599658118201805397c57176913a0e6000385225b4843ff2fcd808f9f171b501203ce600c2fc34eafacd34166200cb617643404f7330d01e)) (RT 0x6b5871204a4dec0b60098cb48ad6964a505b04d54c69a8ea677d77eb809802ada35c1c588aa01a))) true (by decide+kernel)
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open gsR gsP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
theorem gS4:gTt 200 1500 ⟨296,50,305,58⟩:=
 gTt.c7a 789040 2821069 (ho (vc 0x47a8caf2760ccf3537b7ba63e2d532c05f92bad6) (vo (va 0x216fe06135997a28af5c22bc062) (ho (vc 0x4ec9c82ce5fd5141b488c3db6900a0dbe904f4e1) (vo (va 0x2632a034757a8d37b47004b31b0) (ho (vc 0x5266c7c4e8af524a7c7b145a1246d8e9ca303421) (vo (ho (vc 0x4fc3c7df13db11c424ca7d5a62e560e3ed1654a5) (va 0x28c2e026ece49144aed8427b178)) (ho (vc 0x53656729701d12b9e8d047d80f0da8efa9542875) (vo (RJc 0xa568c07e728ba12b1beafd5105c528620413612089412572d564a82909f020d73d9e490feb72f050a) (ho (Rwa 0x14c03197da42f4b751f168555cabc2bc648189f882963c358a722895e80ea140b40659f7806a2ee760531f06aca5ccd2cc52174f16723a5ef0a8e83434) (ho (vo (Rpa 0x14c661a2b6f024b734ec16157f563fbc6e663d2802963533fbdde2965d3d53daaed79bb786a7489318524c46a87da012a59ae960166201d8ef059fc963) (vc 0x53730659de34d2fff2bf1c555edee2f3631c7c88)) (vo (RM 0x29937329e7666978cf20ed4aa2981f7969fc8aa5052ac867b314052cb949e2b15c6e45af104d016b2) (vc 0x53a1462d7944d317a6bba014c6f0daf4a31a78d8)))))))))))) (vo (ho (vo (ho (Rf 0x9cf1f1e9d0abad9584d2c0fc1108c02d49900b08089c255f4c84531927d9668df04605570c01c04d400c981103333384fa0c0d49061ccced301003b9532e31e338f7b9017393f4b028b07e7e011) (Rwc 0x18b813b66993b41a204d101e03b0e3748b9300d0ffdc70c6a2f2c2bb04d1f4f3250bc77a6440950e1d4095dcf2269be90c1746c3808bde53ee0120d1b21759868bb809b4deddec1305322eeb30600e75d001f0677fb75135016948305a80878a035)) (RI 0x1fd08c6c9b0b35bf2011b8791cf30fb858da01414c798e5e81deb3db01d6132fac27962165e06d1d0181a062db08bed028b3181761438acc0e0771a3ffeafc9e4292fc81e42efb3d12b40c40d02c150db806de7441806011d52020e16072e92d00f1015f04ec0506eaf581e63c2a220e153a9950250fe27945f07e242e20105b74f89137db5b960160a2b1139cdff57cf981d83bf7fc0c46f7a1a01b)) (vo (ho (RL 0x1ea30052c7d9b2dfd04e7d210f01eec108120131b3eaa8bea2d49bde13d4fade630f89eb7b502a17393ac13593534f084ea40aca21b7e8345201714e2fa253e8c02c7613fa6c34550dda046da0461a299cd3813448e3613237e2763079ac1eae0d7) (RG 0x2ff31c4d5c3701d6204e49acecb257fdddd501826e85745abcee730984e6012bb8223e5d4ec05d2865697b53112be1213adbbdac113275fb1001921a593501a7405f8f13becf6c23115b9998304b)) (ho (ho (Rl 0x287cd71a20485d91e811c33b6233bb9889d801f21a4df740fb8102b781ec04a12f2bccf2abf036) (RDd 0x2f7c1b56a9f404f17011685e97d466ec16a400e2a583bed6286cc8ef016428dfe93d7ed15fe0f92d46ee2021af27984011c7a58474071d244a0cf259ef1eea926cb14281d72f0c4134da22c9002d22f1d18da1dda09630295f02e982b97f23140b4)) (Rpd 0x36111df550dfc4fcd0116b73f5d4a447bab5055303353f49cc8c9cad816458957840cfbce6308331a6285c176b1c14e0295e6f92932a97e3271163043c6f0beedbc05b01d77612713a77730280372cb7cc14c23d861240295db9a0d303c18c8a054)))) (ho (ho (vo (RL 0x1cd928609d8ceb6800076847a6446e15123100515394b45e238cca2a80ac174ee534f3f84190071831f057169c594d0006bd31cd94060ea99500510d58eaefecb6db2d009aea0791301863f1d00718b0621a0df27252f008e7f753a1cea56aaf027) (ho (Rhe 0x2c08859addafa32e8003d5a1aab6ae5078da000219523fa182a96445004fbeb60e53af292bc001) (vo (vb 0x276a41231d6325a010056f9e2915b2f8ec88001) (Rab 0x2a4d12a0adf0aa9ed804af215f7687b5e8970032f968619f627bd1a5003ffd2dd26f2779fcf000)))) (vo (vo (Rh 0x292de47aac968c2fa80ab9d55f342b07aa9501e1d284628dd793c70f80acca175638c32a0ac073) (Rqc 0x300a00ab96d9ecc06807a0c5fd9532baaafd00c28f78a0b578d0fb87807a9f89d24f1cbba01130238e05edb17449c1b007bf74b504c93c35f2040)) (ho (Rae 0x2d8894988a3dec9aa804d9116186c75f6ab30032d97862e8e680fc73805d3d38b5629283ca3001) (RRc 0x328760b0edf83a7898067f2785c5d86a4f270d8329ba352a9c3101cc805d04cf6365f359c44061)))) (ho (vo (ho (vo (Rn 0x31c9f36f75efdd6ff00a708467651dd6038a0212d9f9906db8c1cd3f00cb98b67648e45632f0ca2f8bef49743daee6880aba1621d49dc3f15607c) (RNc 0x391053e8c8a911c878077fef91f606326434143379a146c3319f2219808c9ae4c55a8b7231c09035f9312f771bd90890077fd65d85c70e945a04f308db91341dc8f383808c88558c53f9ceac30bc)) (vo (vo (Rn 0x371e802863b8f83bc00c860832b54d6930030413540c0021ad37677680dfaed2274f950bc7011a33d449f23ded6616d80cbcaa3314e279cf3309c) (RAc 0x3899d87061319dcf280a732c74b57b69b36f0a0)) oo)) oo) oo))) true (by decide+kernel)
theorem gS5:gTt 200 1500 ⟨306,50,315,58⟩:=
 gTt.c7a 1180591 2310828 (ho (va 0x23dd2031fd44b83399ddf517bdf) (vo (vc 0x436e4a674fe78f194b642ce1bc8b14c40adcf0f2) (ho (va 0x27932020e6ff14445dc05430be0) (vo (vc 0x25d9ce8201eadd24d59ff671b16c782ead4a47f86) (ho (Rw 0x4c2a5cd57f75d270ae229cb2cd2f5a5f019f61da0273ba0246e1e323fdb6fd95c13a) (vo (vc 0x262bd6786182c1397c55aa2193102bcfa720385a5) (RMb 0x4c57accc29db22907693b672addd3a20adade62b098af59b6bc48a50371382c45bfe1e6bffc0033675307db326498ce9fe552b786a9622467f2c46c326a60fb66c43d11d386a4cbdc16b698dcf8da0fc786))))))) (vo (ho (vo (ho (RL 0x98bc96a66ffed4df8482c1b5f908c362d0700b07deaeca1019c694711c735686a046103baf01c04abc795e2d2c69e984a136ee83061fbd37a010031712cadb2c29f180f30d84e3202e3c6096011019dbc493c37bc4fc8d2bffadc5020d23fc11fa) (RK 0x18fe5a277c95c5c280482fb1f750e076ef9500d156f2660773c2d08711fb51ea3306def47420120e130567864efe206121a6eba9405a8d0a6e035)) (RQa 0x1f1cdb70a13857b28810926d810311943f270142542c0d51a271c15301c607bef3174463bd501d19ac812e27a6c513d81c4d308cf12c05aef802c14825fb24e9e3f00b8109577091161f5b49000f0fae33949742bc46601c58baf7e0e2063ff60250f6f8f58b0a3cd09f80f26929fd1395e806401609de959d168d944de81b60f98a50c52c7c4a01b)) (Rje 0x420d892fa54c9f574810af97df34bccdf11e044466262ba9f424125701cd7540a33c451ccd90263881f8772ccbd181201cd4dbbeb36e8015fe037334e9f4aff2303dd0810a96dc3d44446b0cb00e2bfc6d5ef90dc86a501cd20b17c3174085fe02d27a4901df3d9fad73810a0bb13c3bd81cef201f20ec3486ed083a7d481ccf124be2bdc8b5a40362fdd27e7d9fef60b2049671120c2533afafc01828ccc59f0c28c51eb926a645dbd12c7bab8d0191def01f758668650a04998981451ef0d677b0131a80c321ad2924a219297a3eb650f8af0d5402a16a7f7b538ac4f481849b7dd46d1b8302c140171e75b1d0094416d1511e67a0e7c081b35e91022)) (ho (ho (RCd 0x292da369e14ba893d80456946ae691d46c800032c1169c6f5140540c803ab8c79a712dc720500026130334707cdd8bd0042c0d1e9651dfb8ff003265ec6345298654b8805098a0be5bb9881f200128b52cbd68dca3f4880385444276ce5955e5000230adbb8712ddffe0003fec3efc611b445190031fac628d11a0984b18049bc26f354e336b180011c11b82fb05a700ad806de46b9d473dde7a800514a35aea30a084b20009fb97b15352e70a500071782727d216ecadb90063b68fb740bb51fac00510579788e1b6c8009008f5d0fa53050a63080070d1e1b18c7f60256a0083e97fe42f5fba3dd00711aeda1a4362f4d20809ec2e2df18fe0af95039) (vo (RG 0x302c705c8e536ee128071cf1f6a52ebbaef600c22a87bd5edafaa21d0073432cb34cefbfc000402844455709776c8b100a0475e0342ea06a8b01e1c70419abb643b38880a0fd12ef38fab551b073) (RQb 0x3965c1fa3883eeec18055ddc4fb68ddcb95b02331606b5e38b8b5f40805680d675667be8c930612c595983c65c797e80047e8216b6d198643b0032c6e46e736c751a8800568fa039631f2c5d9001))) (ho (vo (ho (RG 0x3fac4ad0c467b80560071dd8ff462aa70e0701a37b1563bf98ee0b198071c9bc5a5b7e056fd04f353d43f08280130d700a097ee84500469ef80212e892a65be335422d80a06cc3b14a171a50d07c) (RSd 0x40015000a4c310314809c9b46765d19ed6690243aab7effcc3021d5c80beee442652e481489041)) oo) oo))) true (by decide+kernel)
theorem gS6:gTt 200 1500 ⟨316,41,335,58⟩:=
 gTt.c7a 2185485 4194180 (ho RO (vo (ho oo (vo oo (RVb 0x2787a6a206fe891f7ef0420a16993bae905639a48))) (ho Rc (vo (RVb 0x281ffe92700201465d799ffde7556d10664693451) (ho Rc (vc 0x287dbe7b7642556aede4f8d59cfca2721e49d7447)))))) (vo (ho (RUc 0x21b0aff7ea00d78db01246ac61f31548aeed0142cb324d6c68b1209281f7a60afa16accdbc401d1c4919915d9862ae20135db8a8714a3aa66e00f15a95d5469f4e06288110babdd012182f0430161b86e9225aabccb500508ceeaf90e0f3c90500d18ea2af7a915161611411fbe2dc06b6ad98301213bce19828b3d0a8a06465015da06bfe9d4800b04faffb9995ab795a84f53b0a1406259995901003ef583d93e8069189075c60c9a028cd748c011) (Ryc 0x5ba743f7c1747a8e7012a6473be533673bc20284ed00c4f5573d8b3c02042793293c1d105800264c4f41d3f0e184a8a813f80382b3e82928df00e351a889901a63281085239e45c5253e3112f0182d692c5ca541596cc1496e3f00c12c9f853d01940fb402dacffbe89f865a4597e417d0e25970131911441308dc9b05f8524f12cfd1b8bff85601721d713f72a62c64249409cf3fba081d093ba022)) (ho (Rkd 0x5616d205a968002c5004a2a79417b484593d04a40002fb887e2b393400822614354f2725b7c00c3a9ed1f23da13808f8041d44c3b6f708bcbb000327841b7a9364f112003b56ec5466e99480d00022b8cfbd83a4d8f4f0079454e9544908167e0051829a22ce9081116700672a5fba416eaa0a80051cb807488695f4d238092af3f431ef541bbf027) (RT 0x6796c519cae25201d00841578176d4ed8deb04d51a242c51f2615cfa80834081fa5f4a1ad1f01a))) true (by decide+kernel)
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open gsR gsP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
theorem gS7:gTt 200 1500 ⟨296,59,315,75⟩:=
 gTt.c7a 679714 2210934 (ho (vc 0x524f290453e4d26207acc5a14fa6a6e712e9f38a) (vo (vc 0x476ba9052f0b50a5943883dd7c14e0d6fbbedd39) (ho (vc 0x59bb2683fe9614939a72ad55f6fd97048c8faf12) (vo (ho (vc 0x50fda6ae315a52b6e0959c56714b38ef10b80196) (vo (vc 0x4e0326d4cc04923653e81456e3f8b0ea266ade07) (ho (vc 0x52d8a67800bed342b15c4015c18fa2f6625db0fb) (vo (Ry 0x289b330f4a1a29854ae252aa461e247a22b7f88e050b6266a394e12d0ea467c558f3612f13d43504f) (ho (RP 0x14db9982d108d4df93a55c55155594be610b9a9f029a0131b22f989b2cbcba9aa744e0d7c1b6cd0218522d26473c4f9329f605cf151ed308f57f1de70b) (vo (Ry 0x293bd2e8b8ab099326f07b09c5fd187ace1e8d248524965f8a80f13463eafdfd412826af6fddfeede) (ho (Ry 0x29d012e9b83629c896c3a409cb0c767d4975cda68538e65ea66691390989d6d53e4d944fa7af45f9e) (vc 0x53eea5c58826138a353d2c5365e1b8fa63555312)))))))) (ho (RM 0x2d93827bf3abeabc550177486b9e4c8855918c48857952626ccae544785c6d114bd7f7702362db8ed) (vo (ho (vo (ho (vc 0x55a12631292993df115cec54dd4c18fd8e9a1c80) (vo (ho (vc 0x54a726363a9e53aad2f229d4ecd08efb3a549171) (vo (RM 0x2a074309fec369cb070120aa3d79997d2d50bc5a05394263a1b4ad36f3679b994f87f7af88328b1b9) (vc 0x5488e5eee7e6d3bce45f165400cde2fc321208cb))) (vc 0x55bec5cb1cc594103f53d6538b4043002a519c1b))) (Rwa 0x15ea11510e92b52ae28f1a1473c1aec1e1eeb39f02b59c2c2ea232a2ef3742d8953882481ec8aa50605749857dd7dc1474c70784128e372f04a3d7f856)) (vo (ho (vo (ho (vo (RMb 0xa8ab8bd78739a76c425bce27e11201f8155ee09814f6d984193404e3d30e4f851a4bf0be8cd4827d42a22030126e049d51edf0faa1f220a7db503ee09053c9a627b6e6938367897e14b97d42f9929d768d) (vc 0x54f065dff0e553dfc7330113cce6aefe0671b145)) (vo (RGa 0x15291176ca5064f469fa6a24ede066bf5f18aeb782a0a32f695e449d4798d9fc9f865a67dc6650b58853f7e5fd015d139c201e4414272806fae015659e) (vc 0x551ea5b8256013f87a3645d3442d44ff53a7b250))) (ho (Ry 0x2b0302d2d79cea18270207c985047680ed1dc34c855f445babfbbd4246cbf685352ea830139a4ec6e) (RM 0x2b09b2ba6e5d4a230dd029e933493181810dec1c0559905960e0d141f4b711d92d3e4a7012ae55975))) (vo (ho (vo (RMb 0xa9ac0b4b26aaa7df9e538225ff5869fe26fa40c01516e971e78c44f0d4720dd4dbf0bfbf3df5a72fc2a6222ddccd549f1f8506369a5a5327f3991c10385449e5de6f4f53bd1eef1dd3be06b0fc9be8a58a) (Ry 0x2aa832c230f42a0b4f500e49492bf88075526a298553ea599ad18540ac141ea12db8ddf004a572cf8)) (vc 0x262bd65bc3782d535df3ac3d34add3d0f8f60ed30)) (ho (Ry 0x2b4322b22739ea34fa3344c9147ecf8271674c7b856748578e65a545e17e0b7926fe709044283e04c) (vc 0x26201e559755d956a8cca859204f6a911f138986e)))) (ho (RSc 0xb07c0a2d5a6929ce1ba0e4a2615d0615513bf1721603f14dfb8d1533992d168468f8e34256f181b802ba4a2aa668caa4cb8f70008fea41b837d24a5358571b057887b85480c4c5635278a28705ad468aca) (vo (ho (Ry 0x2bbd82930edeca5bc76e7308ae136d8448834e9d8576945395e8dd4abb49058119ea6b107f0d2dd98) (vc 0x57c9851aadfb14cd145c4c91344b5909bab4bda6)) (Ry 0x2c5f22703b238a904f2055a83a4b6b86d812356f8589004feba615507fd46bb50dd5bfb0c63d096bf))))) (ho (RM 0x2dfec249ff4caaf6b66aca67c5abe08b6a84851c05a1405069a1b955237b8d4d104b33f0f78230c1f) (vo (ho (RM 0x2d2ea261d3634ac37c1b0c2812500d89210951fd0596884fddfcbd53961d76910e4564f0e93df22fe) (RGa 0x16b76124775125701f6d5353dda2e2c5524d537482cd9825493d4eab7175bd487df39db88af07050e05984c4c56e7455559177161020ac851011e114d7)) (RMb 0xb98e0859d06b2cb72398c59c544d56394976f7e616f49117844b45838255bf83b2fff5c63dc0cb6382e23622c18d6ab110d3a0967616b8f8ccf18242705b52048c7ab115d48b088c8f6ef95515f02d5d85))))))))) (vo (ho (vo (ho (RL 0x93387d75508269c0040318ec3308f24d72000b07bc7f0aec81d092a8fecb643ca0474a1cb501c049b922d6d691ecd80446340bf50630ff3a3010030fb1fb41c4dc4690da3846cb002eab4fe401101a27eea859fd42e98c92b47aa7020fc0fb31fa) (vo (Rf 0xd5183dd30c75e5fd0db4b5ecb308e7268290120c8cfec5a4c74ce5d2b379c1ac30543f784a06008e5fcb1a4b5c31ae8dd236dda207759d32c0350817e1da0b4b9991ea695946f50045f8854c0ba) (Rqc 0x169a6f3cf1e2a3b6e03f3f3a9090ec66a7e300d12645e4048e49c28503f63ea4920d848860f1740ee07ca1dcaa9390203f8fd0fa70c1d05f1c095))) (ho (Rf 0x13ef6fb748dffac3000f5895d4616ac1114100f0f1da1e7de32fdd47019b08018e0e7d5a91d0250f3780cce8da4e2cc00e6928da013f415f1c01609ba0f001644bddd6019c7dc1d00c851351401b) (vo (ho (Rl 0x14f71a7b102bb6fce018154d06d1466af4df02c1282f8e71d1d7aa76021adacf9010dd60cde191) (RK 0x135857c74c67e7ec6018516664428b1b1d3c06d10f4628801b142e9d0222c5fb5b228572c55419159490cef50f803310219c8a964134215f6c418)) (Rh 0x1b89269c51676228f00ec2c13ad3410ff55d014135fea39bab69c90a00eeece8192a59e95e5215)))) (vo (ho (Rz 0x1c64674d49e1a3c188403b38a701fdfc805001319a20c72710f719559040dc49950fe9bc60002a159ed599700e9c13584076ee8c21c3d3503f01713c238872292c55dd1063e63a480e24f0c9b0460bd0f840f8c0175d30dd035e46310ba1828a0640ec0628a817a17fb2ab176bc0eb05d09b1b006c) (vo (Rn 0x1a492ab5bdcf115ef8dfcf0744217ff82ec90191821d149033703f13abcf168ae20ed7cb95d0691f8b6f2836dab08d8102bd5a3ef11d00918504b) (Rpc 0x27967f3eb557b52770400216512254eaa6bf0b023ec7135a310600fa8400fd71d623696a75705d))) (ho (ho (RG 0x241dc96a5769afc3a00eb234dab3ee091c1b01f1fac37074ebc661ee80eb8baefb3a057462a2aa1ed3b74fe3c1919998195013bd02d8e7b5d60361a45c13007f64335e8195ca5fae2a792221d192) (vo (Rl 0x22aee521457bf6f0c018300704136c97a04e02d2040388fe720b9940021eb8e2772d1c1dc000b4) (Rf 0x2bb594e673192ff2980e59a83c84964fd93200e26fee489b2716312a81250c75d33fec672d60f9265605d9f6037206900e5d315bd450ae59aa0cf22020de8b2d58c02201255593813c4b485811ad))) (vo (ho (RG 0x2c1442dc1a5e0e42c818279c1ba3cf9eb0f90372726e6a16a1db11cc8182ba321339f512f360ec28d77e7c50649ff0c821dd0be9e323be488f0542452a0246bad91b36021e43143f2fbf9b2ce141) (RGc 0x27e621227dc50067782810be705310fc0df615e)) (ho (ho (RKa 0x2e8870a4f4724a00800e583c03d4b8b6156d12e2c4cbe67b02668dbe8124d40a4d438450012083) oo) oo))))) (ho (ho (vo (Rz 0x1b889b44e98f2e2b80067ca28e848d226edf005143c0d689f4c7e88f8095db79ba3640169540071740588a1524f8bc0005fdee04b41f306ea7005102bf5edc9ea06eea80892ef1ef311bd211a0070d11a10110aadc638808023fee1300393aed007118b29367e88881618099d98b6e196f6b0dc039) (ho (Rdc 0x26df6afb725f8f47680365c473470284197300024129a61540e634650039d1207169fba9032006255b4902e942add2d80356773536ddc5ddf200022a1f5c1ec41c16da8038c7047767c33ee5b00622a90b2c093ad4f00803dc74fa56321703b40031f5201b3a4349ba1280471923a656a074720001) (vo (Rn 0x22d0762202cf33458004bba302e5fd3b881d0011dc43f4706095afb40057a7eb0954dab5a8900821fc930af682fd83e8049e0adbb5a97eef05001) (ho (Rcc 0x27012ac2c6ea2fb6b803bcd4d5d6e6a3be840062587baa4881168e9a003ad325ed6c334ebd000625840a1cc9dd2a988803ffd7727676745c9a003) (Rmb 0x27fc244c55637a8c780421129536bf58a1c20032687c1fdbea16e24f80410c6ea269d3d9fac003))))) (vo (vo (Rn 0x22e422cee2061ceaf008c3689a9473f8d87b01e1ffe0e898aac6fc6980aa1e28d03f32c543d2531b7110cfe0990fc04009316a84a3a930b070073) (ho (vb 0x21a5abf35ee0c88a1006ad284554f0739c88040) (Rn 0x2a933573e39daae730065c2081657b360e8700c2620ba79a818bf15e00769daece4f95e271521e26843c4d3c352fd4c006888b1b951f4fc334130))) (ho (vo (Rf 0x2834f1f31bfc2453000502ba2c967bdf7e9600122f0fdd2808fb0697805c3e17a65c10ebd4b1e7257c9bb312bb66382004e06670063c9d5e8e0012027e483e44487068005a67b1da5888761f8008) (RT 0x2aefae51d2ab659f3804401c31470373809f0032974297716b75a49e80430d80db6e16a6a9a003)) (vo (ho (RC 0x2d0179bb701736fd3804f1eb5086b375e27706129d22df0ad8b0077c005036223d69c93d48325128c9b3063fbf407228059cbb57a5ea0a2855139) (Rmb 0x2ed7c56211b2a79d7805866d301617b140810d82b814195e2bfbad000059037f036032bebfc2ab)) oo)))) (ho (vo (ho (vo (Rsc 0x2d8585183b906cc25808b25afb355b1fe9e60212a93d0ffbffdb8fec008b536e725284f49252ac2a2e878a192f705b900a912fc924bf3c66640ca2855bab79cd7e80f6008b86ccfc4ef5b27b807c24ef1e4b6c15a9f8380a976885a462d82754150) (ho (vo (Rh 0x2c77b832ada1870598075df76b357d7c48e40bc298178c65f59fc65400762868d3543c5c61d318) (Rab 0x2dc9b75e81e42a6bf006c285a005cddcb6d721d2e48ac92dad90edbc006545adf05cc9fb74a1db)) (vo (RNc 0x2fc24071a4f089c420074b29e0b5de867bfc1dd2ef11ecc8a54dea0f007ea4df5f5ae143b7e2ae2e708c6384f09f5578074ca2cbd5bffd64861af2be7531de1bf8b171007ed2d0f95787eeec32ad) (ho (Rre 0x2f25556f48ea649b1006c09cc035edd56eca904) oo)))) (vo (vo (ho (Rl 0x2d2b1d115d1fb1a0200a5e41e5652fbd2d6a09c2ba93802c0e471e1a00b8efde604dc56aca6161) (Rme 0x2f5d0912d220d992680a5d15bfb56230f2f519c2c3bbe7ce127f2cb600cb841e464f5cb55bf1472dbbc527f27db4db400b8dd52ec50c521eb3151)) (ho (Rac 0x2f6b36fc7224beba38096dedf3057ef9363d1d02f461c05f19aaea118089eb7bfa598568b2312f2c91ab9a51f42e60b8096fbf7af54eea5c802af) oo)) oo)) oo) oo))) true (by decide+kernel)
theorem gS8:gTt 200 1500 ⟨316,59,335,75⟩:=
 gTt.c7a 1035852 2711070 (Rqb 0x28ac9e6351cfa5aa03b23a4d4d1091751473abef54e24ed0471fdd27c681b365b568539e0040b05d06293910169c46e3584941968e900) (vo (RRb 0x3bab5f72850558f7580d103d9a44fabf77290443f73e41881a3d269d81682c4e583f5837990026330bc643ecee0585e0168669b1a397fdc2aa0372e78fd44de20fddc980d11984f947702c7ed00e27d557121f8130a1e0168bcedd53393e602502d240476cdc417d178e80d13b6b583e5e0f44c01f1de818487d7dc41e9816946b0dc2d88b64ec0362b5d5b387505dbade83937a1f63269fa46da018255af52932e69eeb18e6269bb0713550023a0191b41f91934a3a621783973e59ba1fe90a5200131867d5edcbb4cf0458e891c24310febbab9602a14b1f1e133f3d7fe90399def38a1c45f69870171bb952ef7a1b83c570df72810890863046e10221c5f42bda56d9bf2d80d1799f1f33040d98a01421cc793e643c240d60164adb8c4185ba61e001d17692be05a69d81db0165a19716138341e9b02c12fcd0a41b4193e8180d6de9d7e16daf42c200f0e6cd6c36785a0d99016a713d6b0e93055870250e6a1f87b2422392100c7cbdb141423410a301609320f26cb65ae2fe0166becf960c9c342b901b16b114ea388cddbdd8387419cab0e8bdaa7500d139548d7f898ac3d30e0aa9fff00713fb48d0120cebc0403ead546ac8e283f007005cd2407c03508c297dd72f2aef84839002111c08f8937db00b075b85caa4ee55ccb8e61d4cd130475f812f01c0454f22b86e0b238b03be654ef10636cb515010035c8c6156c66158e8c2b0b09a20294aff31011) (ho (ho (Rde 0x2fa346d7187c67e500032b95c4a75b778dce00023ca640bd06c96eb900424eab655efe9e96100128282fa80b97abe55802f3216136e31dd5c60001e9ab6a757ef85c64003d4b4b8056fd047810011f2e87cac140480cc805dbd85d546343659600516047d5ca8677eb738052c28dbe42a3182500050f4992dff0fe167c78076a0b85e3189c97b90071686b7d7e8b75ce36806dcb73731e0ce546c027) (vo (RC 0x2c3544797e8d1d2e1805afe1a655693de6c200c2016466fd64b43f86805d6ed9024fb920af10402738e9064a2e4a518007f4e392f448e6e35201e) (Rac 0x361adb0eafa6dd69200450e4bad6d0356da9023365d54d7aff7e023c0035d6ba177e5ab4b660002946d50858ec27b0c0046a38e1266e5222f1001))) (Rkb 0x3a0d6ecf750950032807b54077661d31f58f024352d41ae759b9a99e00961a1d5b56f813bc70413bb4fcc3cfda3db88005a4f860066efca41001a320221add470a698d807ecf8c3f5323e52b2021))) true (by decide+kernel)
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open gsR gsP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
theorem gTe:gTt 200 1500 ⟨256,76,295,93⟩:=
 gTt.c7a 602206 2484291 (vo (Ry 0x24b50364f19288dc8b14efcb3d600671a3d2d42103ba50713577fcd89ee6f791b0fc444ab3524f679) (ho (vc 0x5bdf05008d1995408a16ad115165150931b93dbb) (vo (ho (vc 0x52b10533528ad38158fde051d04a40f6851a3286) (vo (vc 0x5178855d479d13a6d1a175523dc716facf59cb96) (ho (vc 0x561c05231236148b1345dfd19948450470272c62) (RP 0x1623f127d048f55fc6b1a303f03ff4445051dfa6c2bd4227eb6186a877ecc1ca88a45e685ad4d97b5055a7c518f9e514af76994f1164cd75076845b0b6)))) (ho (vc 0x62ce04f2b5d8975c9270a95112656f258745b1a3) (vo (ho (vc 0x5e2a850604579678b7dd631144c9031bf33111b1) (vo (Rpa 0x173d3124883ac5a31a8d4dd3e6641b47858f0f0d82e06a27484e9ab0e22562c486be2e08c174020e6859dac4f021971595a1403310ecac3311c4968cdf) (ho (Ry 0x2f69e23ccdbb8b74898d6a27ad80e390f17ed42405e5384a5f9f6d6ad2db6640ffe17d51ebb72f20a) (vc 0x601c045253f4576189ccbc4ec9841928360a0d91)))) (ho (vc 0x647124347a88983f27c1598e94a4a7317ee9df69) (RGa 0x1987e8e744c72648730169e32350d4cf5cdb06490319db1ec7971ac294598f4a69cde5b99cf5efa0406253e422f52857e28fdbff0e4c1c232db886b190))))))) (vo (ho (vo (ho (Rf 0x8606476618dd8dd7835136e752091ccb2de00b06e8a7f5d12f5e06e0ca4f3f4f60487ba26101c0487c640fb2d52dac0403e7b161063d50987010034bda1e1ed6261a78b80c68573029a89db0011) (Rwc 0x13dfdd5e9ac2ec6b703123545ed0f2d409f700d0d2a4706a8974393e8326bf898a0c6ae81eb0950b9b219e246b0d50a8a7553675909100dba30120afe4379701d7115420bffba65e05560bd2a0600bd28422766cf3cdb8c2d82117505ee1a04b035)) (ho (Rf 0x1370a2a966b12ecad00e8d2d7bf170f52a0f00f0e457e0e431a41ec0816be1aa580ec811b030250f71497c323bf84f380eda8770b14273e55101609ccb5482cdc54fe6019c631a5f0ca29057c01b) (Rha 0x1ab3ee331d44cd69a80c3ad5c85344ed747501411492fd648f23e057813b00e16d29ade149706d178db8e0b94e3593881aa4213c915b44d4090771309c00db927c74df81424e931c14f7aeade02c109fee9c88e30e9ae81b8b2e9061153bb781191))) (vo (ho (Rz 0x187f3de0bedcf3c1b0311e9b3b220cc61b2c01316357baaf489a913b0c618171fe1049cff3402a12cd2d64753a2c47b831b445aeb1cf4b9f43017113c7484ade7f356a8c8bb9932e0e6fce2dc0460a6f83c5a0d6293008a94f846e110ed736ca0640cdfe609622d2e8c0a08dad100105e5fc62406c) (RG 0x25ad834259cc4adb303063e65282840e01610181ecf753818d7f81c8830b3d24ea248d50b6305d2073fce1ee5e30bdc0c33096c19143b5a7130191b34eff4126c106548c471b850712451339b04b)) (ho (ho (Rl 0x2136819c455ad0f5d80bda2c9614041859d101f1b4348a63b528f5a9013f1e1bf32ee4b3746036) (Rqd 0x2a03b3bffa85a5e4b80ba0a6eb04a10a2f8a00e24d5bbdd2142a668000bbb20b8f4592742690cf1e33cf8fc74db885c012e5cc1113897994bc02d1bf504423a82ab75001a40285ed2e8c001e40b4)) (Rpd 0x2b6dcdf4b752580f580b547855a50913cbb40552691231e7fa4fe6da00e5721e5f4603f8bd90832720dadaebf8d185c019e4d5acf36a6d0db3116264c7ab3fec514949812b03e0d53f17ab47503723645855e5078a121819fe1837e33e1556ee054)))) (ho (ho (vo (Rz 0x1b9a1e1cd2ae70af88068c0caae49c362315005142d33e994c4a5fe6809435124836eb87cae00717da343ff5cf6678b8065f0a168428860755005108fd7f5dc4b7db83808fd57e6a318256ed20070da3d7ec14d79e001008c4b69703046e63ff0071229cafad4550ed2680a75b1c5c199f14224039) (ho (vo (RN 0x202b47803c1403184004c3c8294576c8f118001) (ho oo (RC 0x28f304f4556989cb8003aff3bd770966dc180002790fe7c68a5a1eb9003aa4cb626e26f294a00023a41cdf42d014d698042b02235640a5df0b003))) (vo (Rh 0x24edb1dcf2e7373bb004e25f7875fd09829b0012287ee05dc6baec38004d3a9e2f5b9f4e00a001) (Rtc 0x28c50af15254f398f804439d28c6d18722070032bc052b8e11de9615803baba3a5757409c8d0002a582bec0e83ad98b803b56d2207305730c4000262f4c13d19b9200100437ba9a5689238440003)))) (vo (vo (Rh 0x2363985bd2e8f6a0d007ba74a444762ebd2801e1a2fe2bba0178e1088085d167a33bce56b42073) (Rqc 0x2a2840254c902137a005bb2ec9e58e57982800c24c05e636f84895cd005faafef953e0a4b2313020cb3b691c289d0000065c36b7a50807ef5f040)) (ho (vo (Rh 0x29d157d001836f14c004fca98be682f821d3001275bbdb9fee1fc897804f001f6b64009c6f5001) (Rba 0x2b647de4a730c18708044eb937d719d3d46d003)) (RNd 0x2cd719cda46d1e57d00502a3f3563c63b89d0d82c3824f5bd495a746004b898b226d277d520061274d88eb2cd2a43d880542f167f60b319105139)))) (ho (vo (ho (vo (Rf 0x29a170705e7f3c0670073f91796585279d0602125d9cd57b8d3cc8d0808b08fc344e8e0d8880ca24c9e85b80272109880761abc9251714b7b607c216f7445f6a554ccf808d4750e84864b8517150) (RNc 0x30cb6346bed04bd5b8056c04bcd67ed93c1a1432ed7d0b536d43e772006312327061dafc3040902e7dc1478ddd4224f8057cb14e363697944404f29762c50d406df50f80651bd7df5a3c7f72e0bc)) (vo (vo (Rn 0x2cf47e72b045483638085e3fa2f5bff704f40412b4b13a4f794d3afa80945d88a8564028b3011a2a93b50e292d5b0270089460ba7549e3e71609c) (RAc 0x2ed2f5eabf5ae978e00724f75e05f1a393550a0)) oo)) oo) oo))) true (by decide+kernel)
theorem gTf:gTt 200 1500 ⟨256,94,295,110⟩:=
 gTt.c7a 672504 2316884 (vo (vc 0x4b6d457da5e25342f0155c5685d66af5b42f21df) (ho (vc 0x63be4350711e1832b3e6784bb709cb2c69650271) (vo (vc 0x5e7843687ce597e0c8cbd24bc3c1052de25becef) (ho (vc 0x6aad4346b556da5cce2e0ccb8956af497574d363) (vo (ho (vc 0x6492c34b001a191ef33b750b88ee4d3bb04cb775) (RP 0x19c1a0c147f5d6869479aec29f70155239123efb4330f819c732e0cd34afcf5e5a26778a1664d7b24063630340b170991a4db3bb8b546fe53cc56090a8)) (ho (RM 0x35a5f14c862e8d9818e13b24a3b1acaa563aa631868aec2ffd73c5a46b988a60a96621549aeb53d0d) (RGa 0x1ba048a3c6f7a70f00e4115244bd2858acfd755643591416291a8ada0fe70e804d5b2deab70db27a106a3b02f3b7ca5ace50c58e8a60e5dd50ca8f8a5a))))))) (vo (RRb 0x2bf501a69592cd882806fb12ef8562db7df60442d762b7fc56ff9ed900b7b73e1744c05a17d02624def611238ed289d00ba541eef3e04d3c7103722b57f47c5a049f46007274f78a4caa24b9300e1d141e86aa55bc32d00bde1d1f5373b38f2702d1b6a3844bce1304ae80766f94bc4265c323401f16265f973510ab61e80c2fe59453059dda680361e72c8fa998af2cf101c6b008d7293f44f5301819fede508cad62c7a871b0ab1cb1463794fc019135f30f445c5812ab81d22e21b221ae2818f013111e3b82d8a36e7dd07443b365510a45cce502a0ed8708a3661f304e81db4469e71da5dbb0e0171364918bbcc25bfcf86e851077608e908fc202216427059048e1ee90007d251eed35e6887ce01419a98affcc6081d3e00c76d05b41a18ae96301d126f9f89d756eb28780d52ccde514a47138a02c11074a3ebd9220faf00a5e618ac17967196600f0c2b60417d965330c80f58e624a0f21027510250de71b248b542575e00b8d5d6011482d114901608bd040182ef85312013df0fa9a0cd3a31c001b10838872f3bc1b73201d9e2c0b60f71f349100d0dcf4bcc3a839bef98708d87d2307762aa670120938caf2f4ac6067e873c768aad060f590c903506d33052f3f967203021d0955e20949f264d00b055ddd0955a18547987a5adab71049ab350e01c03dc58c50a7e1facd82e243546d064e41ab301002c29ceeeb8e45c49883c0d327e02a239b7b011) (ho (ho (Rva 0x24bbf5512c33a4ef68033ea952c6f8e6b5f900328237764dfaf47d77802e326e2375dd144510002299389c47e3b8da7003425b8f06ac89596200322124d5939f7b9ff9803b6cef19615e7bb9e00125cd741af88df1ef3002e6ec6ee7149dd89c000207e6c900333916f000346b90156601a381d0031e36d6f9509915699803c48609658785941900118afc9054c069a015804f13954b4b4a21a2c00511e6eb21cc9ce0ab0806e88d9c837f4adb0a00715a72b495386c33bb005064ca4843b7cba6c0050ee84dbf3f58c9456006f2b0b0e3248afe670070c652aaa182374b65007008be5b30e7b947400710923b50cd687fbda00851966541a0db7974039) (vo (RG 0x253d4530e5a6dfae5003e0eae415b294e27300c1cd20daa4939a89000048c808435280d82c50401e109146c77c04dd300517314aa49a8a5cd801e16a0ff54bc37d44a7805c45da553d53dd2e2073) (RQb 0x2dd694741b86f5bfb8031f9a3a770039618602328de7d430c0a93fee80361fdafd6e1a91fa006126e5ad541ec9bc5c30033b79f2f743739b030032621b22bfea9e00db803ae1df886a2f0f489001))) (Rdb 0x2c9d50d819e519d6580472f2aa1692f8f2930242867716cbe306329a0054c19c765d77b21ee0412eda1cb938e9cc1fe8038ab9d056c27fd8c601a29d6db51c9ab9d7c2803acef13c64b99dc0d04f27557defab8255a24004baf3c4758dfc3399021))) true (by decide+kernel)
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open gsR gsP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
theorem gTg:gTt 200 1500 ⟨296,76,335,93⟩:=
 gTt.c7a 514973 2098907 (vo (Rwa 0x12e9014351c834b626060e1436b5dcbc9696e63f81dc382f162992778e71441a9ace53e61541c79b483beb05de2add4e1389ac185618d1bab278bae83c) (ho (vc 0x5c25042b811f15de8604d5ce48bc6311828d9beb) (vo (ho (vc 0x53f104673e91d4608561ad4ef485e1023fa28247) (vo (ho (vc 0x4fca847ee817d39ce16a138f36f8c0fa55381c99) (RSc 0xa5b70831dc4f2971edfe959baa2d5e1271c3057c146fa11cba56250d1849f913c40fc14090719608027990217b76589eb034fa6c70d03317f323af83c04e150489bfc5535182b8258f5558def76f0c9275)) (ho (vc 0x57d904578d8e958fe1a093cebf29f512212d2230) (vo (ho (vc 0x56238462588c55449a8fa20ede420f0f3dee8ee2) (RP 0x15b540f3d93e756ff5df6ec338232ec56f41c0c542b2341fc97404abec9a307c6b943df8920c59aef8550e0407e61595411e631acda01b510fb8025602)) (ho (Ry 0x2cb0c20e4aa72b0f0c86ff66f9613f8ccb7442d1058d3044a27bfd5dbabf8ae4e93d6d916188b7c0f) (Ry 0x13db431e50ec14cad7ab90a466a74a2a1d651fbc9859f003f0e1c3d6607575510d592aa91d142ff9cc)))))) (ho (vc 0x640e0421697998463980a74e1acd1d31ccec5706) (vo (ho (RM 0x2fb2a1febb028bbbcab91126ce736d94ad3f5d2a05c3e0436ed0556a00b7e2e8e58a6991f1b463782) (vo (ho (vo (ho (vc 0x5b05843c2c1d5663c340c10e67f8e31c95e14f23) (Ry 0x2daf21fa9e420b50c3cae2a6b73a878fec2b52a505b17040bc8ddd680531f480dbdd73b1e193571dc)) (ho (Rwa 0x1730490030dfb5b8632001d3680f4548a395934ec2e23620d594f4b5cea6a60c6fabb499056ac0ff205cbb0431b7c896c5f32dbc4e477ddb211739c09b) (ho (RM 0x2e8431f572e12b8162522386a952ba9226e54fb985c8e04040d9796db0ebab3cda5537f226cdfb27b) (RGa 0x1753e8f54a3605c8fe2eea6341766349833eb578c2e5a81efcb00cb7cbb353a2692a3f99203fb41f405ca343ec6b97d6ed1de7e50d52797923612af926)))) (vo (ho (Ry 0x2df661e5bf09cb71f22d16266dcd5391aae6e79185ba583e048ead6c2b7f8d30d249d17219733b12d) (vc 0x27d9ae3bc47ddd9e3507c61cca8b4f34a287e9837)) (ho (ho (RSc 0xbaed47644a892e84b227f219162a324f4f4c9e50175938eff70d85cd80d803132ebba049c040fc3ec2e7e21e4a3e8ab8d538296466b93ce92e3723b8585cea83d78105d70e507fe8cd08ab6925203983f9) (vc 0x27ed363c6c86b9a1e7330780cd0ec7b4c96dba0f3)) (vc 0x27fcd63b4be555a6ba812ee0c90c0dd50a44a8c1f)))) (ho (ho (RGa 0x17e6f8efce20b5ec9b885e333388f54b1e055ce682f5941f5391a2bb1ff367946ab9ec294616db55a05e6b43ffc01e9742c2b5048da36711270315e646) (vo (ho (RM 0x2f3bc1d55b134bbcf1077f663faee594f8365d5f05e3e43d51fc01757d806888d0b328328588896df) (RGa 0x17afb0e5c69f65e6c44b85b30e650a4aebd9b13442f32a1d988038bbb1e1b32c649840b94f9c2fabb05e5383bf16f65769e5075e4cbd94e5294cc3f683)) (Ry 0x2ffa51c1cfbf0bf81130fd85fcd45697dd1109c285fad639694acd7cef42e12cc3d50392dfb291ea2))) (ho (vo (ho (RGa 0x17c180e12fd035ef0f1ce242fe0ccdcb5b87f233c2f5641cf2145abcbb51de1c624e9b895d930b4be85e9ac3ab815ad78b14fc438c78230b2b0bbf4478) (vc 0x27f8ee39bcd291a895ec103cc436e5f5197e72daf)) (Ry 0x13f69b1b14025ed5be7eab0e5c321a3a9d745cd668603be371d88718114ccc61cbba2e493178dae1c0)) (vc 0x281ffe38b3a0c9b3154c4460c08741d59f63f5f43))))) (ho (RM 0x3253b19117be2c9635374f0565667f9f02ee6ff506284a391e761d86b8ce22b8c3afe5534e9b0c7b8) (vo (ho (vo (ho (vc 0x614c2395a7e3582f36260a8c457c633263c43e85) (Ry 0x30d271aefb2aec367212e385bef0bc9ad2d12cd08615da36fb018984bb862360bbd7ba533e6bb85d7)) (Ry 0x31a4e19d5042ec7452f5c9a58721039dc22957cb862bb435b1b5a18a6502d5f4b84a379380674dcc3)) (vo (ho (Ry 0x13fc7719f6f160d911f064ea588778fac552086a6861ec234d4919988e0c39ab0b42060f37644a7301) (vc 0x28088e3307953db6f224e270adcc1375cb341d832)) (ho (Ry 0x31d14185466f0c931b4e33a530d9369f624560e10635b431991fe19051670254a97c7c33d064ee89d) (vc 0x28088e2ff4fe65bca376ce28a3a9ec160e9e02425)))) (ho (Rwa 0x195b20b612ead66a5553a1c2728b25512796e804c325c7183ce438cafd8ae4065331dd7a0933b1c27865a1632565ea5978245cb54ad40e1541fcc9a4d6) (Rpa 0xa07ff8b478bda71feadc6352694707da5b80166f032fd815f3a9d8cf5c56821a4b59273a40d37628c8654762eb3c18d9a1f060d049fec4ef44a302a1af))))))))) (vo (ho (vo (ho (RL 0x7c9304516f9f701102c9ad1a32092918c6e00b066ec5e2a4359d5368ae6f6ff7a048a5b11a01c040f873b063da564703308ee2bc0648ccb410100298131b8407860fe09a643196b02f3057eb0110185177cdcfa95fdb0a843b7cee02138525d1fa) (vo (Rf 0xae7b1bbe6850948c89204ff0920912a46550120a3f89c6fb589cd899caff99f060556b293b060074f9559024b37b8c094421cdd10792de0b203506fd4b0feaa220f6d1c89267302046c3e2140ba) (Rqc 0x12b98a80e5832647e02a80c507f0f4b3b92c00d0f4835aa7976d089382accdc0180df3c0cba1740c695376930060d8702b2fd9cd60c783aee6095))) (ho (Rf 0x11c9174d02ad2b5f780b824f80b176b2d93400f0d2f14bfec189d79581288807cb0ef26f3fe0250de71d29a49a6347000b575941614843ce5f01608cef1df1258ad579013efbd9760cd03ddc801b) (vo (ho (Rl 0x11dea282914d2fdcc010d55f94615237935b02c0fa519ed62c6cbccb017417ba961170c88fe191) (RK 0x103f45dcbd217fe4c010b3df3d429e1ffd0f06d0e255e0f91db70369817485b5e1236cce6cf41912201d361bb28d7d6017003ffeb13f206fbe418)) (Rh 0x176bedfaf98dcf2d700a45a881235f86531401410bb140c8165956b380aa6839732ba94cbdc215)))) (vo (ho (Rz 0x175479944cbbdc3a402ad1d19a420de5e65a01314f95210d9bf1ae118ad4ef6f41104db4e8c02a11d0181cf668da68b02b2979c181d05cbbd401710317ceaf924376cc0af38abacf0e737b61504609d1de3a558b32e84897cf9c2f510f047f810640c08c159ff33996429c8e85835605e6a83e206c) (vo (Rf 0x15704cc1e9d24c7630943c40e5518750fb1601913e8ec405bcd35bee1da976d9e60f0830e2406911d8f237c70a1cd35895141f2bd1658ca2a404b10e800812969b74c51dd8ae2db80da75a604082) (ho (Rh 0x1d31a13b6d915303f82a95e983c24c46f1de05d1a162ba1e4fb9e56d02ab30d7b022e4d28590f8) (RAc 0x20700b6dd58821e0382a7ca6ce726a0a499a0b0)))) (ho (ho (RG 0x1e6965bca5018b9c000a1333ba64168c5b3e01f1ac7cb2fc6e50d4da00a27981fb3c3f802102aa19b408e09900256e5811238fb852f416a0e503615f8544f89442a8718113fdf2a12bf40dfe6192) (vo (Rl 0x1cc79d9e8fadcd18e8104c7440638d11045102d1aa72c8519f192207016beea2452eb2678320b4) (Rf 0x2493985e2cd23deaf809c3195ae4c829a1a100e207e901e2b6d1f3e200c663d5e642793a3a40f9202bc5117a7a6539a009d05297947d4932b60cf1c6855ea4153a8e0480c756f76a3e91fe9e01ad))) (vo (ho (RG 0x2473f894c9b4cf8328103167a5c3f73215d2037206dc8486e20f141a8103df4e1c3c34792880ec21a8669494bb4664e8169c6a0a7342aa86c80541df8fa6cb0c2490e1016aca0e73318139caa141) (RGc 0x20c91cd0556733f9801aac8b1dc32d59c35f15e)) (ho (ho (RKa 0x26e3f9694dc0316f9009bd6a2d64ed38b0b612e24d6363d5b8780f7380c59b8be546586befd083) oo) oo))))) (ho (ho (vo (Rz 0x1903583620c7d57708050b1e7d14b24b943a005124635d3d11afc2258073297c0637cbbbc1f007156b6e5d20f7ca65d004cd67dab43e3b3ce70050ed5c22663af2211b806d0f42e8325b95f2f0070c1b9d60bcf75574e806878e4a23115ad24d0071040f6e49857ee7be807cf1aea21a2ae2274039) (ho (Rdc 0x23fa9d186007b0a93002c0c899173355cebc0002160a09fd3233437f802ed260256d812743400622af64ad442ef4644002b9423b170f281bab0002025d74018eeb536a002e4f11096b237ccbf006200df5b7c0a2c30668031f2a1f66667b2b250031cee5a3d5a25709be8039430056596d3a11f001) (vo (Rn 0x1fc381be412548f1b003b7e150e6315908b10011b1afce36b5598f2a8044a613eb5796e50ea0081f30512968f1aef44003a9f423b5da4704d4001) (ho (Rcc 0x23dfd3e3fae7066cc802fcc45a8723ab290f006229eaa745752085b9002f5164da6fde35f68006227b589b47e48aacc803308aabc6af4bfcb3003) (Rmb 0x248aebb4fc4dc887b00340d2bb36fc8330c1003234f93cb2e1c5fde180338dc9526d82a007f003))))) (vo (vo (Rn 0x1e238db62aebde4730063dd86004a1030b0401e1b77af0623f99f1578077fecd7a41a408b192531828deb6368688fb7806bc1dda03ca02c481073) (ho (vb 0x1e0f6d0556876f765805054e6ce51dc62bd4040) (Rn 0x2533eea06ee82e8fc0049be4da75b544069a00c211ffef3b4a83a6ef80553697c952ca22d8121e21fad0c7854a4f535804cd4dc27552ab1146130))) (ho (vo (Rf 0x244e1575d2b27c96d803da6e9166b80961900011f6fac1d76bda6f5280467f15445f4672b231e7220470898411eaa36803c9c611e674bdd0580011d1dbe527a68063a00045fc1b815b7d1c2da008) (RT 0x270957bcbf393d4d30034ff2f0f745202c4700325c8e0540343c5d670034883e58720d51b03003)) (vo (ho (RC 0x28334a111cb2b0d01003b91f98e6f6a638da06125990970d1d5b4529003d27c7e06db8dd7ed251243704eca3d3ecf1f8042e7c3a1624ca6297139) (RRc 0x25f84d8cd1a1c58f2804494523860932b944416266a341b9b2d1d1858041a825c0641476e782ab)) oo)))) (ho (vo (ho (vo (Rsc 0x26d08a77cb904347d006114357f59760b0f7021246572fe77a7276eb006197c7c2560d085982ac23ca5d8835a2406e18075187aa04f382be600ca229416cbf2e9ed3c580622b827752460c9c407c1f7dac96aeb7ec9d300763f728e490bcf302150) (ho (vo (Rh 0x2652567a2a3f64f9000538c8b675ba1a96550bc23e398d91829d62a7805436cf2557c2e0887318) (ho (Rh 0x27e50a2bcdda188ed0048c395cb60fcfdc8e1db26a6e6b53b0367957804921dead5ed20ee15905) (RBa 0x279074a9e50ed8d57004d08a41460e15f4a821d))) (vo (RNc 0x28f9e4f77111c5f99005234b3db6210d96591dd281feb097791ffe0f8058b9dc055ee5650d02ae27e6cafed909c23f280527581876007845571af25a08646eb3c66db280593b125f5b4bd2e632ad) (ho (Rre 0x28abcf8650bcf02b6004cbe48bc6303d221c904) oo)))) (vo (vo (ho (Rl 0x262bab034e924866c807260987056997fb3b09c24cfad8c1e7e9b4d8807f0d4133511f4df75161) (Rme 0x27f3b00f43609ab5300720481ed59f14b7a019c25174067af6ce59d2808ae210fd52bb17a27147267db1873670580f5807eaea66f544b819b5151)) (ho (Rac 0x2829840386fa35eac8068521a525bd6ad4621d0283757d0c24a95ea4805ff599a55d7e957cb12f25d344b75193226668068ba68c7589dc25d32af) oo)) oo)) oo) oo))) true (by decide+kernel)
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open gsR gsP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
theorem gTh:gTt 200 1500 ⟨296,94,335,110⟩:=
 gTt.c7a 381419 1975551 (vo (Ry 0x26d3a1e27b910a3789f3e7663daf3b82b752c0fe03dee44445f3ecf89a5894990a6314ec3e17fa8fe) (ho (vc 0x640442da1ed4d8dc8929ea89ee121f3553c464f9) (vo (ho (vc 0x58e242f14c1896aaca0bbcca1fbe411db1971ed5) (vo (vc 0x572cc305098516c47a96d88a4e47fb21de13045a) (ho (vc 0x5cca42e938f097e25b12400a049aa52dff8a9fe9) (RP 0x17f6d0ad5e310641c44c51c251cd574f5615121542f5f2172c2cbcc3f0873ba44fc32099b1270690485c4d42f284b0580617aef68a1b6beb312bec22dc)))) (ho (vc 0x6bed42d288335b548c3c9d89caa4ef5673293e9f) (vo (ho (vc 0x664fc2db6c031a376081fb89def7d14a644c07cb) (vo (ho (vc 0x63dec2df9e4499bf95153609e8a7774570005809) (RP 0x192410a41ea7e68fd4ec621232727f530b344d8343200e153db8b4cfd6b08f0248f711ca4498253f3862c942ae89d559bed676248932d1ad46169d6950)) (ho (RP 0x19e5c8ab462c56b1109fffe24f12645472e6ee10833845162d058ed3fd4bff684cc1cdfa717e2794d8661142d8afea9a495e059809d4bfc34bfdad50ae) (RSc 0x50111c500156e3a9821bf16112e3b4ae55ffce6d41a0968a55ee196c233f3a382392890d559a9a28013f88f14769770e68bdd4c22463a4b0b67440edc88663442a4cf849a84a4deb4c9166f814f212fa700)))) (ho (vc 0x6ed0c29a680edc75f9d6e9890ca09b65a7f8f414) (vo (ho (RM 0x35ada13492c30df3d5f40d24329816afc985888086a2d429d409a5b7464a39d49119d815a26e6e3ab) (RSc 0xd819845b1cc1b8ce982a6f0f0acca6cc9e6fff501adf9090096df708b668d8c1f2ce7a58ad688f91140a2312dbe274eeb057811e40f4c52bc8eb655dd86a50426f2d9a5bafa25ace486681835d4a40a53d)) (ho (vc 0x6efce245f0371cea5e64c907f1090b6bd55d12f1) (RSc 0xddd603e445c13ab1db9a070d82a3aae36ce285e61b9720807fd4674521e45a61bf7c46db8759a82d836bdf10762222e700f5bc0638feaa6b60170c12006ced621fe939dc9bb27ed20760cb6f6869928b18))))))))) (vo (ho (vo (ho (Rf 0x67d6825503292fc381e0824dd30956047da00b052b3a9e484b1fc37070e50b34c049d496da01c038231bdca2fe65cc02575a8fb606599f23001002a74552e0db0204307a76442c702a48e198011) (vo (Rf 0x8af7995afca1837b05cb14fab50939c81b6012084c64ae2a8c022c89355d2b6330567d9ed206005cf96e6db456f39605efd058d007ad01e7003505888ad8163c88c72127c4ee7b50477d73190ba) (Rqc 0xf600f39ab00f9a6d81b60c05800fbe1745800d0c905c9d87760694c01bbf06b3f0e535d5841740a3a987143645b85f01c3c2de200cc5ea6f9095))) (ho (Rf 0xfc7ff9c2e4d932c4008812fa9a17f04624d00f0b6b84095b48019b100d15a818e0f4a699fb0250c9c1235ebc0acd36008d75f92c14de37a0e01607e5092c21384b97080f3deb0620d00a440301b) (vo (ho (Rl 0xf2786c2c5666546900b6e9f93c15bbebc4002c0d2175f19be90edd800f8b7978211ea5f342191) (RK 0xd80078e0e37e501d00b1501a172ae1b7de906d0ba1f257e362f191380f4671ac82432720c64190f1ffc9b3d21ca04e80f31981d2148557c4b418)) (Rh 0x13d1456d55532187c006ef3e7373783e28ec0140e56ce71815e01e7c0076a169a82cae330d6215)))) (vo (ho (Rjb 0x12ea69807cb32f80701b3e1b78c21bfac77b0130b6d61d9e3bbbd8ce05eef4f85f147a2a92902a0aef0a10c8e40c9331302507f5b0c6019f3d09a0e70fd152cced38df01b9fd55b71db687b880170ce2b9dc666f0d92c06f487f7c50eba74d6004607bf14cc86e28ad5d8613b2bf2e112185a8d06409fc08b8f09d95e949444c0e73005fae10fe06c) (vo (Rf 0x10f8d536a876c7dcb85d3b25d4718e07dcf80190f935eff6bb37391a92ab8b20500f34f51840690e1b45d2483bd21b185df7bc40616b2e156d04b0d355e3731767dfa992d12881e20dcd250ec082) (ho (Rh 0x17ab7abde7299d7a681afa8379925d70970205d1525c564fce6923b401b1ab212923de23d4b0f8) (RWa 0x1689b289179204246819ce092b52a2e3f1810b012b1461a31da6c9ea82c389063620aeedd7910f)))) (ho (ho (RG 0x1981c9e36397d8df3806abaac674383a655f01f1689d34c007b2b7fc006c70c4f23e14eb7cd2aa154981dba427780b900b276940030b3cdf2a0361239e0888ab69a5da80b4b31be52d34c40fb192) (vo (Rl 0x17b931b15a157ca4e80a8aaacf83a9109da702d15d665ec09ee364bc80e9b4ac9d301441d9d0b4) (Rf 0x1e8449105aad5783600665fbbef4f234ab7e00e1af40837d82cf7c930081295cb744a5dffdc0f91ae4fe6e4684c72d4806781e18e4a2b2299f0cf1798ff2eee0ecbd770082718594408098d661ad))) (vo (ho (RG 0x1dffd8d9b133d512300a66620534198145a40371ab4b769cfb2079f400a77242f93e261d3cc0ec1b8cbde7dce73355e80e6f52d1535db71e84054188ac6638d38cacfb80e83c83133309cbf4f141) (RGc 0x1ab6bac212356ba11810f52997a3465dd82a15e)) (ho (ho (RKa 0x206b5b1ab189bbb5f0065e2246a5199c9bb612e1e84a5db5cae1bb8e008018df8148c41b0be083) oo) oo))))) (ho (ho (vo (Rz 0x1697d5ee0bbb9c136003e13a13a4ca46f96000510619dc4ac547afe0805771a04e38d0cb7cd0071399d0b61a65447a4003d162c42450d2912d0050d7d62da3fd0b6f308055f02855331ea419a0070b1a23034ef967d4d0054939a8731b3e32ad0070ef4e2e8ecaf906a10064bfe31c1a974002c039) (ho (Rdc 0x2122d61278ea9163d00236e584173f58aeaf0001eb8b18c627609ed88025a2ac716ebd2d18f00620099a5a643c3b4db802350041171a6d0f380001dadf0254cbb1d34c002581c1e56c7c28c6b0061d7d4bc155e9aa322002814b42967ef8148d0031a94364c5433be44c802dc396665b144a046001) (vo (Rn 0x1cd73178a1cfc4d93002e4b8e47652615167001188bcbbaec80921a880353ca1ee5956cd2ad0081c7a9e77cd37020de802e1c7c005f833b9d7001) (ho (Rcc 0x20d54de096ff359bc8025e1fabe733c4a4e80061fc5d93d4626fce398025c2bf7d70fd335000061f89c5da7206b815a00285b04cd6c4e56092003) (Rmb 0x213ea0a3f4aceba7800289f180971391753900320352ef0ee8ad36e080287e6c1c6f0af10e9003))))) (vo (vo (Rn 0x19f475ec7e66b5fca80456ed7604c4181bff01e177f00b78853ada4280526c2d994393244b7253152b0994faf37ac94004d7c7c0c3e208f59c073) (ho (vb 0x1abdf670da0ce6427803b8b27df53d46e240040) (Rn 0x207045d3899074c4380345d6c6d5e0f2d9ce00c1cb3fb25b48ac6d1c803bdfe5f5553e5ac3a21e1de307a6bb47742e1803778337157813b478130))) (ho (vo (Rf 0x20a6870aa60a2f29e802edd273d6e020d7110011c27a2d7346efc20c8035375692617268a701e71ebbae439454dd7af802e96ab246994a3e980011a3ae1ba5d0ea249d8035964a895d6e9c005008) (RT 0x23572a1f4e12da47a0028dd9a9175933501f0032249fae7a5cd38c7c0028bed05373667fcb9003)) (vo (ho (RC 0x23cbed7daad5521c5802c36ef1471b6a318a06121ad74f748df15de6002e0b3840706541a2d251200e723db094ec69e003113a6ec64eb1a1fd139) (RRc 0x2133247cbe5cce7f68031087c97636b0051941621d5e8ff5b02fdd81002f9a851c66e72a0922ab)) oo)))) (ho (vo (ho (vo (Rsc 0x210b720dd495d59448041c6d4815c7eb4cc40211f0d623c15a50e51e804275d99258e0ec8202ac1e4d3b6ee251d0d91804e95f79f51e2579e00ca1d9411d597baa858e80433a9cbd54e8613c507c1ac58794b0117399880501fb4954b5bc7210150) (ho (vo (Rh 0x20f87f8ec909ad5890039bf9ea35e997ce710bc1ef7c9746a1cb19b9003a9abf4a5a7f84375318) (ho (Rh 0x22a031101ae9b832d803322a61b6408b6a2c1db219ad3126cea9e4bf00339953ed61bca9e1f905) (RBa 0x22227780546f7f150803590e42c6400c471121d))) (vo (RNc 0x231d217be6567b37d80386308c3655cd6e121dd22409444a18a27961803c70dc42621ca933f2ae223c9b1d3545133e28038b8d05d6336873ca1af2031435f2e5f004ca803d1c4cc65e4aa2f662ad) (Rba 0x245b7f7bb8b102fb40034d52ed8683df8e30250)))) (vo (vo (ho (Rl 0x20322f848295040c4004c53106e5994459c709c1ef70d3ab40e98f7b805460700253e61535f161) (Rme 0x21a494d8b59a06d20004bd0f2eb5d175fa7b19c1f04429380a0360e9805b6bfd8f558f2c2ae1472053a0c48293223d90053da63b9573a0b46c151)) (ho (Rac 0x21f73f5bd548fea4c0045e090235f0937d621d0222a797803fc58ab18040cb42c060b6f255912f200b1e3ee7cf832a580466f55755b9eec4d82af) oo)) oo)) oo) oo))) true (by decide+kernel)
theorem gTi:gTt 200 1500 ⟨256,111,295,128⟩:=
 gTt.c7a 491325 2173267 (vo (ho (vo (ho (RCc 0x22622263e6cb48b5be89ec8904cdda6d138608f1) (vc 0x2938227c53ce0ae68b6981c85c0ffc8a6899df6f)) (vc 0x3feca267e0d99079ac579109310ea4ce0d11eaea)) (vc 0x4db1a2842d9754e2750828c863618109144e751a)) (ho (vc 0x6c9a2263194fdb711e8fe58923ea99530ca74a51) (vo (vc 0x64662259df375a76129a30087bf0194cc444f641) (ho (vc 0x73892254d0d69daa665ad34880b0e970de7a8d86) (vo (ho (vc 0x6bf7a2525782dc1061e1da4857adeb5ed56dbed6) (RP 0x1b9ad88928df1744e318f391e57bf1db1c0e0705c36c1f1234cb00e4dfc3b1f0410fb80b312e7e5f706a0c62478c1e1be1d0f644082005fb5dfea6adaa)) (ho (vc 0x7630c23241db9eb24441fdc7f5aeef7eb88c079e) (RGa 0x1dd7407796d737e658c6f331b2197b62bb11e836439c201032538cf39949107c399ee27be873247e88729c8226f3969dfb9972f5c7bb7d3776c3e8e912))))))) (vo (ho (vo (RQa 0xde0404de82ba75288130ef1e4d0fea4efe200d0b576a61ba84009a1046b15e52707a852c4d012078b883313ef8c1ee049464a6a50631ca49c03505c7aebc738ef348e816d0acea20978d6ff200b045eb27a4fe0b3f5204e9b608b904ae7665901c0375dd7cd63e84870824e9868dd066000cb1010025678ca7a970a0a285ddee3e3002aa452c0011) (RI 0x1332bdcbb8896f7eb0054c863db3789787030140be70e027bafe581a008314523a2bb871c3f06d105da03c818a712e680ac3300c8171ece9450770fee5d3d4561a03fb009054bc3615497d04202c0f4eeca7ca772978f007f5135b618224af3100f0aae308e33146380280aece2f8e0f7d020900250cc6d89420c032f3a00992aef1014e21134601607fea99d5349df98881070cfc510d06cf63301b)) (vo (RTa 0x194f05788ab991eab011d9f21f42a9202ad7018152eb88e59e6e4aec846b7f156c14eb53631019100bc8eeb7482f60701273bf49b2296f0b340130ddb96db6cd3c08a0048994b3a711022fec602a0c46bc12ab19438c2012eef02c91e5d02d640170ff9dd1aa8025119c84515025b5092ca4126022) (ho (Rf 0x1da0f2ef1305d89a0004afccbde4f70535b000e1894d743cb8283652007a5f6134392249d6502d177993774e39f6196004e9b881744979ae1201f12bd72b3c7d69b4c3007ee909a831d917d5c036) (vo (Rab 0x1d50e016123188051009b35d6843d3acc29605b1f27f6ce69fd67e1500773aedf940566de23037) (RId 0x2140e6d1ee98dec348049a2db83549ef9055055))))) (ho (ho (Rva 0x219ef6f6e9e7ce43f0029192e6470bada77f00324f42d0ab634dae6280251facb176c5815260001fcff5c6f29608c4d0029d6d3236c4aa52430031f3014b070d2b4c9d802f86b2076301c44d700122f7e3761e2fc2e630025d8569d7218bc0f70001e07c8a30dff431c8002ab143fd67d7a1df70031bf62038abd15d93180320c26845a3ccdf7e001168297465f3da236b003eeed16d4cdf68ddf005103cf47c86e8b3cbb0057438d3339082d0ab00713fdbbb8d068e00230042b8ae2b44f360e2f0050da7838559f22368780597d988633176c8f20070b72687d8efe15187005cf1ab38318fc95e20070f58188987ff67858806e5ca0811a80e5cbe039) (vo (RG 0x20e623615eb41ff52002c213c705c72736cb00c19ed25bd6d83bea7880376a2bce54921e9df0401a4d3be3fc3e8ce6980389bd7684bfda460e01e1412aa15e0c414fe7004348cac83ee608f80073) (ho (Rae 0x2374104c310d0b3e580287223b775289372c003229be77e709ca95ae002de0c1996b59abed8001) (RRc 0x227848c71549763e18027d4386d682aa972d0d824be640eb6b01ef6280289703e66f2889115061)))) (ho (vo (ho (vo (Rh 0x210b56cf4804a1d3b003347a8e75bcd482ce0211d8190fd77623266980356a0e34550e813d107c) (Rn 0x26eed64f52aaa31b28026f0db196fecda0c801a227372f7c70448610002c22f0c66792be6a409024bdcddb58d515d5b802917d2f965e93063d04f)) (RSd 0x267c30f7e18179fe3002f9afda16b0a36ffb02422b96aa480dc41a66803839804160c8a7683041)) oo) oo))) true (by decide+kernel)
theorem gTj:gTt 200 1500 ⟨256,129,295,145⟩:=
 gTt.c7a 471573 2227830 (vo (ho (vo (Rxd 0x2a0db807562bcd0eac3346225f692160e1ce39c1893dc0392106fcb5e073286574ff) (vc 0x141d961d5a2fa91db722705c73492cede547cec3b)) (Rw 0x29f3cc3657352acc19b7de10c7175f235a6bb0a4e5afdf00d8e8b3530e36ca42f0a9)) (ho (vc 0x1751e61d572e95e97fb426a873babb37871518144) (vo (vc 0x16940e1b7efd49cc014349b0665d6b367fc68805b) (ho (vc 0x17c0d61ba238e20df988574c67c921196fe6c494a) (vo (vc 0x1766fe1b353cea006c2b13dc643618d8fa49a2022) (ho (vc 0x17f7861b4b51a21ff32aaed465026fba60b169bc6) (RGa 0x6080985c8e7ee8c2ee1e416156275eed0871a2ba0bd80f0c83ca3b0bf16210fc2d5ca5ed0a1bf4df797aede1aa0b32a114e703294617c3c79baf7cbb01))))))) (vo (RRb 0x20552ea043349f45c8030771bda5a93c5f4804420ed349a6e24ccd7a004cf2e0c2494b047760261ab7eb1be41edb193004ed8eab742740ba27037199daf6b5a84651a1003291d1dd51f8ff0dd00e1514bff94a027191980516612713adfd96e402d14576f006e5fac6ef803595ce3c469a346b401f101387a7fa623710600551a78fb3338c0029036156752770adb4cc9580b9fcd8f62bc88959501811984ffae19b6c91102d9ccd240156889ffd0190d85444d1dd07e7cb80c1828d05236d4e8ea0130b6f76177826b342282ef5843c61158facb002a0a52ebfb7f53053c100c7982dbd1f061c8e80170d677684b995ade1f82cc691af8096ac029302210bb2212370c184d7803acc1869390a19ef8014131b4296957e7ac1d80597b02201bb9da20e01d0de88bedc9812eb6d80640b956b15e0e6b6502c0dd10ad80940e50ba8062f0c00918a386a7b00f0977d4d3e498353fe80811ddd740fd1fa12d0250bbf4c8cd1e763672807f04b82c153a7e4900160750ac58e9a226d7d00d9ce242e0d366de8201b0bd611fc4236decef00ca91f6d81058cd8ee00d097c489769e3a3e6082dfeaeae607d68aec90120648e3378064b9e3d02ff6eb4210651a556603504f4174cbe4605d3500fc3ab31509a44f4d200b039e87c63d4e1c28b03414770b804c0d4fc001c0319d5eda673a567701d9e10c650670969e701001f440080975410a684072438e802b1c828b011) (ho (ho (vo (RL 0x1491200d117575971003263f8724e56a75010050ec46b99f14f7f5bc004582ad723a07ad72a0071276c6127caa9fbc1803768f0854618556740050c8688b636de5a0760048757f6c33d7b80d5007135e542e64f543850004be2ce9f1f3cfcf43027) (RJd 0x258c2fb7a903dbe92001d0f530679efd6bd100023c874bcd5150e9d2801de9d3857532d01bb0001c97a779e6f518cda0026317f7d63b34ac6e001220b448a61ca637c9801ee508917073ba32700019e1d1aac20cc444600298fddf85b0a6a4d1001)) (Roa 0x2591e9304585993b9001b4953147155f226e0232755c15097b94c807001c4f99a67eab0942f0001f7ed4a2e8adb35bc8023fbceee6c3171e080011ef76f92deec910f30020973f3a5b397442e00c18c20c5134a46715f802848c54b4b93d1e9b01e)) (Rq 0x2493b0e91089d98dc8020fb4a166889c1f5e024252f0b9dcc220ced3001b8ade5b6d96fac2301a1de42e060406645b8802386d9915b85cd637021))) true (by decide+kernel)
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open gsR gsP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
theorem gTk:gTt 200 1500 ⟨296,111,335,128⟩:=
 gTt.c7a 289400 1868468 (vo (ho (vo (ho (RCc 0x21ae221aec2dc8f0f7b0f6875d1c1e703be1e073) (vc 0x297e2264f568cb713078edc8011ba291b4200361)) (vc 0x4032a21d0bb5d11375138e476c61acd623a5f0dd)) (vc 0x4feba27326dd161bc8c3f58823b0e7197d869a50)) (ho (vc 0x6ce0220d9062dc27835ad6474fdddf5c9a487b83) (vo (Rwa 0x19a8088463dfa6ef9dddd3f1cc9b93577dbafee742dd1d10c18472c824187da239e33299e6bf367b305ed022129b96193df4a528c73c21493c76b108c7) (ho (vc 0x74c9220735a1deb0fd375e472953e57e9e5bb3a9) (vo (ho (vc 0x6db4a20956c7dd37f22c0e8726e5c56e50397eb9) (vo (ho (vc 0x6a88220a609b1c9285d871c7260563673f82d1b4) (RP 0x1ace6876b40ad745bc5cb8019c7cf35b8e9828e2c355590f4a092ee6812f6d02354ba6fb540fe927f068b721ebcdef9c6615471746af029765dd09880c)) (ho (vc 0x6fa8a2082166ddd81dfa7947227ef176b163b189) (vo (ho (vc 0x6d9921e7de97dd8a3bd08406a66b3d735600d6b5) (RP 0x1b7c787423223767bc4e967193a388dd3121a0e0c36d550ebe6a1ced483b08da3352b54ba7b825bb986cb0a1d91e225d73ff25fe466d831b72a49d7c7d)) (ho (vc 0x6fcba1e678b35e15ca962146a3253979f4dac4c2) (Ry 0x381230e7f55f0f20818f45c3269a58be34671ba406fdd21d72a619e3498e33f8668f91f7b96153568)))))) (ho (vc 0x77edc1ea73fd5fe0e76b7ec6c711478e903211e9) (vo (ho (RM 0x39de60e4541f8f929eec97a32932fcc331436497871d341ead252de8178ef90c6c2fec77eadd58b17) (vo (ho (vc 0x71f641ccc128debf1e6b2e864e0fb781f10a64f7) (RSc 0xe399835100c33dec327d278b95a8e709bc51a2801c61606bb94807b4ada164b178e91660c08134ae0386c00dbd7a4cf4e4280a982fe8580c05584321807090c1be659f5e80dcb4514616f5117f28135472)) (Rwa 0x1cfb006496d6f7e79a023e316120b3e3335ac13d0397ba0d03fa66fa648d78102d9b3b0c479cc67ce073dfc1ad2f5f1f62d804d1c5e5518d89a53a453d))) (ho (vc 0x77d8c1aa03fee0548c1fc885ed609994b5b9eeab) (RSc 0xef0b82d794ffc184d9d2788a09415f351fbcb4c81dbdd05d9ef1c81eec81bdc14bf37f65b5fd700dc3b2be0c27f4c7026a70d5782ac2978ca88c35d96075c941908c3d20068bd98bc5864d4b91593c356c))))))))) (vo (ho (vo (ho (Rf 0x58eda3f9860f2511014db4fbd00984ada0f00b0445fd0cc6fa7f9da04b14a98e604b1019d501c031fe45091f4b726901d1697b83066b3ed75010023dc060285358a7985659220af02ac928bb011) (vo (Rf 0x720dc5844b40b71003c82dbebd09628752b01206dc2042e098ad6120d438e3dae0579c905f06004c0ebcdbb53d74a883e98a9ca507c84fb5a0350472deff2cb19cf5b8c0a6c6f4e0483fe7110ba) (Rqc 0xd047b8f48327f8850122e013b810343d95500d0aa4e8eabf4a4eeb48128bac6550eb5f49a417408ae5262b6710b37c813095f5a90d16354ba095))) (RLc 0x113618590af1d5a88804d4fb097391afb4c80140c94cfbd6e57a499600552f6ad32dbc1c6992150b8a10326512335e7807962d9652bea242a706d0ff5b983b5c57ba1100a1596ec0173b8bf9e0770d2fb18cd766dbae780803e00ce1658e8ec202c0b53428e8bfc54b5500ab9b535f1267b1a221910e41b21ac85bef0c70067fbb031187a1e58200f0a1bdc50db541018180986546790fa575c950250ba4eb3132cfa1e0e0074fd8b62153bddcf50160740c5e7b4e5c728800c943f1dc0d332212901b)) (vo (ho (Rjb 0xfd39b788a716b985811d6a49c722a7ff69a013094620c8dfb79eda483d94b3d6814c6b315702a08bce0e1b914ceccd0c4a6f24780c809807709a0c12e901f6d54773a01233180da1e6d4a8370170a8d0a8701e13f8218486a657d90f042d831046064161f2c1d9729fd83f7c5b704115510646064080cb53403eb7b07d0d204ad776061000e3106c) (vo (Rf 0xdd6e40e32ac90d7703c2cb691919504cd3d0190d2e17dd8eafc64e30d7d4f26f40f63cd8330690b7a3d974437e4ceb03cc7d82ac1710c5ae704b0ac1b77e4737e9a1a8c934d4b700df4b94d0082) (ho (Rh 0x13d08713bd522896d811967a70b26f18d51905d11b22ecf689a4ab35011b4b7b7624def2bc60f8) (RWa 0x12d0d9efaab1cce44010cfaa01d2b51d32a80b00f725103bec6be62681cac17de4216a82cc010f)))) (ho (ho (RG 0x15ffc4a390ff1819d8048efa58345ac7d4a301f137d9ff241971aece004ab4cbc23ff74aa3d2aa1228f202669409d3f0077c71e8e3230597580360f90fd6f46fedcc07807a068a4f2e7eed731192) (vo (Rl 0x142913dbeae8d6e9380708251373c5d3776602d1274b1df071bdfc16009aae1859318028e660b4) (Rf 0x1a364f1af582e2602004540b9c951d4051af00e17089c041d23e90980056c3123646e0a9a330f917226df82be5a7a4b80466d7e5d4c90fdffb0cf142f987b0f60b21db0058147347427ca29dd1ad))) (vo (ho (Rwc 0x19783fde8c5004c71006e31b81b43ca675bf03716ae818a536b7e5ff006f42c1434024991cb0ec14ad256530219772e009440bbfb39af80180054142cbdf2953d5097000b2eae26f33549bdb114214bc43894aecb2b6c0099348247349cfe964141) (RGc 0x16795deddba3a005d00b1afaacf36010a40915e)) (ho (ho (vo (vb 0x1a0f2e4c02c365a528055aab3bf4b3e865fa083) (RWa 0x1aaa8fce3bb68195180444281b2555bb95df12e18fb868c73f30e9df004c1aefc34fa4194dc238)) oo) oo))))) (ho (ho (vo (Rz 0x14bc031a719e6e9520031ca80224e32b45580050ef463679e126bb1c804587f71339e03332600712333365ef8b7067b0032e52b9f4642c14a70050c727ec0fcecc12cb00461c9f8a33ea0cd790070a5281876a22198588046e8334a325949d5a0070def824614a38aa5a005439dd531b08244bc039) (ho (Rdc 0x1ed7f3e55e573ed13801d2d4c2174bfae1da0001c943f0f6015e3d85001ef8b7086f766e4ea0061de4b9cd85574b202801d4734e0726485a630001badb9ed27e27fcf7001f14e69e6d29c551f0061b6e61da60a74c3638021150bfb689b98d6200318b3e99994b92993c0025ad2b475c6376bc5001) (vo (Rn 0x1a8b6b388edf24d1300251fd92c672db9449001168be6c17f8dde4b4802a92a3d55b27afd570081a5461c1ad907b01d00255f88e660990a714001) (ho (Rcc 0x1e67026528b00d257001ec636c4740d1510d0061d7cb3cec7234b756801ede8dcb71c22ef590061d32139ccabea16bd8020d7f6666d10b25a0003) (Rmb 0x1ea1164523bff52360020883d687210f119a0031dbc9c8373112dd6e80209faf166fd785bf0003))))) (vo (vo (Rn 0x16dfc88a48661e3f28031d004614e82c33b401e1497e16bdefe7f799003a6ea58445906065f25312ea8047ced35189e803967071f3fadae8ce073) (ho (vb 0x18346f5af328b0dbb802d92110d55dd87c32040) (Rn 0x1cdf6e5e251651272802654faa660216305c00c196c7840b1fc1de40002b658c0f57c463ce221e1acabf7d20385af3200294051c659c82fe0b130))) (ho (vo (Rf 0x1dce9ae595a8405db0024bb0edb6f9853c6a001199f713f82a75612700296dcc2663b1e048d1e71c2a7b8531c9cb7920024e9f4526b6435b5600117fd2aca7a0442322002a53ecd55f7255cb5008) (RUa 0x1d5eb566962765c8100227c5c49725815ca10041f8716874c55214fe80207259fd7449af4e7003)) (vo (ho (RC 0x2066b2b1a8daae80b8021beb34572bc1c3800611ea1c1c61bc65ddde8023a4ef1e71c4c74d82511ce12bc1281a92f2080250a0bb166d214ba8139) (RRc 0x1d9d8d1fceed5a935802420a719656bada7a4161e5b1a5d6582acec500238842a56841377f62ab)) oo)))) (ho (vo (ho (vo (Rsc 0x1cdbf58f23f303f6e002e03d3b15f9a34c620211b2a1bf06fe6f9bb8802eb9ba955bc71983a2ac1a57c4361df3e0f13003673a2b7549d3cb9a0ca19edc23a6d2423c93802f86c693579c4a0fb07c17595b53547f1e14a00380c42144dbb62116150) (ho (vo (Rh 0x1d09b428f4dbf153e802931c80d61689a7cc0bc1b56b4c6adedf735b002a1566225d4efb16c318) (Rab 0x1e206ffea356abdb100266e3469667602cf021d1ef8b1e30080d7ae580250d170b6556d888e1db)) (vo (RNc 0x1ed306ca5547517528027ebce0a681ec4da41dd1dfad59baa104d2ec002a824c3c6567e9c192ae1e162e48a01383013802845cc6366162f8cf1af1c39f773e595b1dd3802b34af46615cdb18e2ad) (Rba 0x20039aae719e71c128025a99c6e6a259f1eb250)))) (vo (vo (ho (Rl 0x1be7fba3df4e42b560034964c665ca12f94809c1ac73a8c6467beee10039d9eb9856bde33f8161) (Rme 0x1d1f4c4d0f74f361500340d58c560502969619c1ab13d4c681611340003e1f3d9158749fab81471bebafe43b285170c80394cf0c85a3a2a321151)) (ho (Rac 0x1d8160cce3294f6dd0030544b00624ee86571d01dc9dde8e91881d4e002d2c8aae6402e302412f1bdf2d8da01779d1c0030e96c805eb2bf47c2af) oo)) oo)) oo) oo))) true (by decide+kernel)
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open gsR gsP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
theorem gS9:gTt 200 1500 ⟨175,76,215,110⟩:=
 gTt.c7a 419458 5316116 (vo (vo (ho (vo Rm (ho oo Rr)) (vo Rr (ho Rr Rs))) (ho (ho Rga Rc) (ho Rc (vo Rm Rm)))) (vo (ho (ho (Ra 0x4fe44029b823c2b150cf99929e6232f602141dc8c391fb26341132) Rsa) (ho Rc (vo (ho oo RV) (ho Rc (vo Rs (ho Rc RO)))))) (ho (ho (Rw 0xbaad093536952a86a7193ea4b0ac760a0b688e422b8fd00ecaeeb77d386f1c560ff) (vo (ho (va 0x2cc8500dbaeeb9833df0de5e0ff) (RQ 0x2d1ce00bb41afa883a9b0f290ff)) (vc 0x623884787626d6ca032d00115e94c7198877cfa5))) (ho (vo (ho (RQ 0x2e61e00b56ab998e738134bb0ff) Rc) (Rrd 0x656ba3bcea771831319c528e3bff952c78c77de918b3a0039820e75dcded32b1022864c2845ed218d794fb4d1850a64407242e285248)) (vo (ho Rc Rsa) (ho (RCc 0x67dca3b2400c58f40377534df660ed36ae1d62a2) (vo Rs (vc 0x69a1a3671c1e99a7ef0f7fcca57bb34023d3fdca)))))))) (vo (ho (vo (ho (Rf 0xa0afaf4663fe4a5b8471e9934409319ea8800b08006e67c7a4a4e6e8ea3ef04a5049582b6a01c063cc96b677483ef406fa8c2b3a06374865d0100430f2fba29b9267e902362383c029d8aba7011) (Rha 0x16f1fc07750da887003b6004c220f55775ee00d0d6b66b692e4b98f58c275c1e03093222f820120ce75592c1446868b254af158f50565eba33060095131b697802a4d00caf421fe007a6141db035086ab8a80a58ab011a1900795be04761521a0ba)) (ho (Rn 0x18724c1e499481fee018d5be13c16dea64fa00f11604fc345bba66848221218e960eccd8b760251b1f3bb7e6487092a81e2e3ace31219671bd016) (RK 0x1ee0be5cdf28a4b7f010847285e350c4ffce01422d9c742ad836fc7d819ab4048f19baf96eb01d197b5854f527595d301c1efc584144a597ba02c))) (vo (ho (Rjb 0x1b62f24ebe75f415d03974d853d218b03e9d0131213e881dcdc3b9c60c43d075401470dc4b102a0feb74044d7f5ef6f9f938a1d8d0c5dd147809a1551c563b5e292d4d83af68a4081d846761901713da365011be20f7a8e65bdeac50eaf9fc6c0460c5ac3932cbea57ff0c276327d511191f1290640f020de5b843ddafea4e17953fd05f8e414006c) (vo (Rf 0x1a0b0c42e98d646c28bedd7336618d654f5501918c6fadae4dad5beca4f671c1bd0f327d68206915f20e85072255af08c12cf087816a91d8d604b14353619eaf6a38ffa2693a896b0dcac2ea4082) (Rpc 0x2551f37ab4d19e469037fcf54e927955d0f80b0221331a007f0d779283864c639d257cf176805d))) (Rhb 0x349ead3545d01e82300e573eb2750a3c07030552f9d7369435d18a4301e370319f3ad96980a05b2a4978b68c44d053501677b247340cb46774037270a0af6fd870abd081ec2f0087354698dad0542f16d29a988f4900780e9ad4c3d4bc5c091b00e27baf6d158d9c7af0817d2c44fd36c4bb2e002d25a0ac3179d430b3100f4fd867141880bdf801f1eb10c8c6f775a973018b5ca8062fe83caa5036))) (ho (ho (RVc 0x47872332aa21c65508073e4caaa6f824ac2e000412b081863971bab08079cfacf16666769c200029dbfff9420374f1a00c400572d4523fb0950051fcbf30f7be6dad0b80d03c695440f80f539005249518a04aaa28b27011e2af0351ecc40b90027) (RHb 0x40a7ab15f623be3f000720ba5c06d991216a023471180cbd9ee8434480704ead797dca04f7200035e737c5a930b0b34808f3b232266028a99500135fad5bdf578ee69d8089a5e26657841712d00c2bfbffe66d009cda800b062fc9746d6c69be01e)) (Rkb 0x3c20b14a0e7f6341300947faf9e67797b7e90243691e8a295331ed7280af4365bf5c1fbbc6a0414137ff4a6e3444544007a09eea669fbb9c9101a35580347201c9eb3b009fdc4cb5572ade49b021))) true (by decide+kernel)
theorem gTa:gTt 200 1500 ⟨216,76,255,93⟩:=
 gTt.c7a 889656 2842325 (vo (Ry 0x239803b72772284c73c425ec5dba766a14b4ec7f83b5f087eecd18cffd8139e60cff50ea3e9658716) (ho (va 0x2dcc800d02a6147b413e798319e) (vo (vc 0x574d063e25751469bd22fd957cc90302a7590465) (ho (va 0x30c7000ad174209717d79f26be1) (vo (RMb 0xbcdb8adfed232c7b7a1f9525d29e2631bf09c8e416d1a170f5c3055abb337884fe55f0c3b79ff2f1c2df5a2d289fbaab19ed0f309e29c5986b3c4553e858c405fad302d49056c5a7d4db15f30365b097f0) (vc 0x65a224fed130d8135eb8abd193fc352f2d3f038e)))))) (vo (RRb 0x37ab0e7ab5433dc1e80ce9cc5a8525fa492a04439dae31fec6b5998e0155686a4041cd3a4ae0262f0e8121555ebbe4a8159ce205b3b7f9f3f20372c14600cca2cd83ac00d33b8237497ce67b300e253e683ce766664db815fc85a80352217bfa02d22e4c00a365a3b8aa00d9de79433fcf51e6301f1c7f459a074539f5d81685ffea32eaa3f4010362788d3e2822d22956834f72defe27e175f3101822a48fb3977254e1c8d40a51e1813db9a352019196b70d96fdf6e64103632bb8e420ba5b1d4013171a308f61a98323a8d8a88edf31045ea0f302a139bdce30eae445930372b0c6ce1ce39e152017197daa4289eedb3488ce0ec8bc108a3de0780221c506681a4dca803800e506eba533ded447a014208281d7ecfee941c816f49dfbd18fc8ecb501d1765f437daeef2d500186392f6a13d569d8102c1561e23c4df2cfa6201286a692b16b203f6200f0f7b6393645ca27dc01bc44e83d0e9d3952002511621d8a6015cc0d601419a613d13c88ab510160b12178a7e6be4b4882293fa1120c743b4ef01b155b4a29c072b82a2836e62a4670eee295b100d124c668c66fe996018d19c897730742534170120c59fb8643530f19a0d73abcb3a05eb1d4b703508f7f78f1a411151d83df1c49f009106ce1e00b07412f25af7e54b038dee348105048517b3201c0514fa1de8882eb100513d6f3410631bf31c01003997e5e69b5158978db15516e002982c7ac011) (ho (ho (Rva 0x2d71cff347c49d4bb005b64528d6aa33d6550033181a077ac82c31f100510c9b7a72479c3020002ac4872f1b1ea04dd005b7cac506621700800032a2e8230d10f91c47806857f7875d210b2ae0012e94267b5165724508051292f9d6d6fce4d1000282135e1285fd475d805b9eac9d619e60a3e003255334f00c0a3ae818068d8011e54b3d04940011ec69c18eb91b701c008b062d0b485b4df700051681740dcb9881a0580c2bcc0933607b198f0071aed8ab5dead24796808bd303474125d1cbe00512bbd2161f091859580c2d00c5030a54ddae0070f9e48ebfec03a96200c2ea00a62f749a80400714964e85446c8c41280e79cc61019103a763039) (vo (RG 0x2e8a7cd487e2e6071007033b7ec570b9cb6200c2401053aef60fb0c30081e738d94f1ea1bbd04025d3f6c9a0a4a440980941df8b2468a3b7c701e1c7ec1a8795bfbb3d80a62953503af9969a4073) (RQb 0x3901f9204df818bd08059f0c6d66d7b166f502332c820dd010ec851d0060d09ef469e04dfcc0613028339f51f38150c005b5338c66f23efe910032f48fc58548484c9100681f73ab65777a72d001))) (Rdb 0x3824214cada7ee1378082b40fee645d376020243303e1afdec8005f8009bf3052e5956b81ab0413a9bbf6df0712a94980674ae452693bc5abc01a34537255c6fa95267806ad1b4f860e28f43904f3170d0f4e6538430d808a83716554d4d3244021))) true (by decide+kernel)
theorem gTb:gTt 200 1500 ⟨216,94,255,110⟩:=
 gTt.c7a 779523 2617017 (vo (vc 0x4933462b001e12166d5215596e3ff2e5f2d90f33) (ho (vc 0x637843f33a611788dc7b8e0f1e1c07237e9e76b3) (vo (vc 0x5c3e43e2c41556a7aa164c0e057eb71d77ab3d13) (RMb 0xdc89870c5aae36450e8d35199c6e9ea7b59d3f621970f0f5f74fe63c10fa2ca37448e9ce4e2b0573c343461c4c5902ca77138312681a26b9dadd604f285fe7c3d7c2d4571c794a710dff570d20b8578ea9)))) (vo (ho (Rnb 0x174142d8216fc07bc808bca8e023579db8d40141a891bb65f927932e80d929a0dc19e9fe5df01d13458fdacf4a488a300edfe45b4147796ecb02c128fffda29ad5111780d29157f2173b41b8100f0d0140ae76e8ddd980120a99dce0ef728c0d0250f90a06b22335c6b580fda315ac1425cbf4701609d8d199727f1aa3c01b36db97b0ca601da701b10e8cb5fb8de9d6a101f620885d0f63bbeb000d0ea6a4ebe6bae809e073e5a2358074c537030120728bbc949bb169e88259ddc4a5093dd087e00b058452c6c6c707b91081558e6e604981bbf601c04619d5f58ffec52583d0dddc3a0642cf92101002dcb5ae2a4eb9b8908ca49db93029fe3448011) (vo (RTa 0x1ed699df816ae3bcf01d5cfbbab292c4aa7f0181a39389a7f54a10598741ad61df145f57ef701913b4e290b2c503f6a81e5c9e93d219c9a991013115051abd833908770773ca2dbf10a08c24b02a0f27bbb7a2fbe574581f29371ea1d952643e017139d0e369b9160ebe87184746d508e5b5ae8022) (ho (Rf 0x23bc8a588224b5b83007b8afbc04c384831700e1dc48442535eee55900c97a8aee370019f9002d1c64034eeca7e860580818c894541f744a8101f16c8a52d33a90b34100d102788e30212eb0f036) (RKa 0x2d11074c0c0570d51007766618055b843fcb0442ef17c455c9ae838080c065faf5443ed9f16026)))) (ho (ho (Rva 0x287eef9bad31ba0df004408d9426d2766fad0032c78f57ed3c570f5e003d81ce4774e9a74eb0002655c4100006fbdc80045459d1c68650bc6500325979c5cfa86696cc804eac58e25f529a2a20012a1a2667a5f5cda35803eb649176fca406b30002434cbd8c4f830d2e8046b1b00763a1e2b4200321bed5adc45fc19150052e22e1f5672022df0011b43b5574fe4a72f100682469d449e97d65a00513c8c9b24a4f4be6d809061317437152063400718423f665b305e9bf006e7d1f4d425b927ea00510ad1fb7fe9128a6c809418a556316f1dd350070e0e3cfdab02df7590099f335a030182cd27007129d301b5851f94cd00b6d08c62198149b48039) (RZa 0x323e85f956d75bd29803c60ba326e409c2410232aaf7129b9b4f6a558042f1e31471e90e1f500329ae1c29f75495f87004beb6623681e27ccb0012791c95f5e799bfcb0048e4497559e7dd5b600c1f4fbe1dc5bfabae2805b9e46c05127b56e504021c25a7812d239017005d56037a47ae8f90d01e)) (Rq 0x32536d9b75311381b004f939c3d658b1eb6a024328e294172ba11dea00408e24286a6dba8d101a2906d4a88e500fe6180548f159658065fd15021))) true (by decide+kernel)
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open gsR gsP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
theorem gTd:gTt 200 1500 ⟨175,111,255,145⟩:=
 gTt.c7a 163638 2675576 (vo (vo (va 0x5d09b017a2d3fe2dc6f61ae0085) (ho (vc 0x147e4e3b15580d1c0a50d9a4f194754dc986fb16e) (vo (va 0x63a1300a0f36f94dd0cdd563be2) (ho (vc 0x14dd9e33b516d13b6bf5b07cc2ba050f6e0df08b9) (vo (va 0x6600b007615926618644928b311) (RWb 0x1411b89b95d055308b51e83228cde041806704034cdc3600ba91572dd2fa68ceb7c66777b006890d646a89113d1e509)))))) (vo (ho (vc 0x1618763ac3016180e59c4d50f0ca70728c9ae31aa) (vo (ho (vc 0x15b08e34abe1056f4a6cf5fcc8c3a391e12000fe5) (vo (ho (va 0x6ac3700588825c83e6b0d2ecbe4) (vo (ho (vo (va 0x67faf0057149cb75a8900c98be5) (Ry 0xa85c713f154d2aca6ab37da47547da87810384bf950bde290c6aa957562ef4989374dd10d42941c33)) (vc 0x53f0626efe6a55c08fb5a488ac37a91205213111)) (ho (Ry 0xa9d3713f7b2f6b2c0a5a18a4794b0a8c1b37bddf953abe291e448d62ddf69888940da9f15f9fe84be) (vc 0x15480626f530c1658aa7d7488b21de91907526f75)))) (ho (va 0x6e0f3004d3abc2a5f9bea49cbe6) (vo (Ru 0x2b053c4dffdda2eb403c5399174369a4a4f230e826c0230046cfac1a172c88959be7) (ho (Ry 0xad1f314041c04bfb9932eb848162ef95e9bab27d15a4362942aa897ccf3d0c4c95480cf29963045db) (vc 0x15b17e27071289828eb887608c022372ee494d8e7)))))) (ho (vc 0x1677c6355b7631a0472bddeccd27099431545428b) (vo (ho (RSc 0x2c2c8c5801a12b28d6b46fa942e8112765e3f90d6584fb8bbd7947639eb401d12b8a784cd89b5c0a9caf3b315f52822c47211ca4a50682e9993c5bf6e915e50e2ed58eb982f3dd2e24ad541b72d70e7c9ce) (vo (ho (RSc 0x2bbcfc502955531bb9d65399215ee3e6d713b76ee577b38a553aa462ce2ddbf22579c824d1ebb760fcae3871407e57ac40c82ef32483e036992e7d018e95c75e294dc5598574ef43fc95a8ba9301f73f518) (RP 0x18325897b20676311e9ae8b21f0abccdac948bcd0af09313862bf4c79e8061e446335139c10a7952f95d4a6270bf8b18c4b5e8acc8c4751f3637f98350)) (ho (Ry 0xb06af140f0268ccb25535c848893a89fb7e74b77160dae2962a05196c03ed97c965f4513d31ce5331) (ho (RP 0x58299899f1d4a65c85919b222929bbcf8de8c6994b04e31388de96cd1d3d4c2a465ac9ca01af8908295f896270fcc2195c04768988c926293d06123727) (vc 0x63b7625f24ca5992bfc4500880653f40687cad7a))))) (ho (Ry 0xb3a0316152a76d5bcda03105152009a64dddf1131671ae2f318851a588ad1a88afb6c014792944d77) (ho (RSc 0x2cd63c505e911b60e7ffab612394e3ea1bbbc4dd859adb8a5efba06b73cb53f225cf9ed53a7d2491dcb1e1f14137070d2762dcd1048b856ba41371aaf3163c8e296f9cdda247bb2d6096d195745e896cc8f) (vo (ho (RSc 0x2c728c4d022f4b484df0f729152822e9001743f4e58e2989c5de7269891d519f234125f524cc2ae054b10eb133f668aced12a81264537d71a18d8cac459621362714c711a060871dc48cde28544d76426f2) (vc 0x66a5625f4f155a61f44dbc48846ddb4a2762dd31)) (ho (RSc 0x2cd04c4d0b0d4b6276aa6a5915b4c56a3a4fb698e599e189c72a736c6b118c112353afd547a9092370b285b1341aaaad557a710ba455bd03a6744307dc965016271a1a79abe85f94dc8d2a1cb4d8eaa00ac) (vc 0x166d7625f4db2daf5ddc4f748877a6d50e95ac7d4))))))))) (ho (vc 0x17b29e3aa4e3e9e5c0c8e640f07fcad74fac0ac3e) (vo (ho (vc 0x174ab635ecaa05d425969aacd0d74616a45936b72) (vo (ho (RGa 0x5bbab8ac7e80e71b686ef28287ebe4585747f9498b574f162115d4dcf150374051a9dbbabbfbf229996ac462f53c271b3f1521830b09c11f5275d69e69) (vo (ho (RGa 0x5aba789d0f42c6fe78112de23f5309571745eafbcb4723141aa79adc8cd98fa44905849abb38537c5968e962984c359b674bcb4f8978cd415528416595) (vo (ho (RGa 0x5a3d7896c0fe66f0f74aca022245e256840cc7ee0b3fcb1343d608dbe58675c2457e2faab5f50c41f967ef6271f2875b770293df08d728775645d3d519) (vc 0x16909e25f55449b92c91b7d888a45fb5847818f46)) (Ry 0xb52db11f3450adfc3b64a1a40d7f34ae851f2db796a60625021f35c1f0c3332086513275e5e25c3fc))) (Ry 0xb6f2311db33b6e8773c72804104f59b4fddfdc8396dbee25e32c8dcb03b694288b3e47564f8a4a65b))) (Ry 0xbacdb11b0284ef6325b4e644177dd0bf67dc879217550628427ec1e086ee4f8c985804f74c0c38560))) (Ry 0xc220b115ce2ff102c16734a42b0cbad31ac075851803de2744fab203f7f66a249be8aa18e59cef1d3))))) (vo (ho (vo (ho (ho (Rl 0x4a39674a23ea9e6303379e9d440656c461cbe802b49717b84ffbc6b06f684fa6b02af7f405011) (Rnc 0x687cd07bc4fa6df581bb9099d309989fb1600b036a3a59ab03ee44e84eac74b2c05dda8e1101c02dc685f2f1127e2a0c8f1ff4d803849fa5e1dc)) (vo (ho (Rl 0x54cac764baf369ac046357eb8807dd437e103504ec1bf0dca5f6e528cf60b197b048e352fb0ba) (RK 0x7c42f795d49595ba8421208c890983752930120760e201fd2ef5c9e0e0541b5a3059a779410600607e427a490cf15b8d56f2c539051d883f747b)) (ho (vb 0x9b318f52f9333347016fbece370d476ea0f095) (Rn 0x8249c85da9c143b88152a652ea1c4123eb047d09aa676c4aa056ee20212a2b56c0d5a86f0a47c0bb856f63440fa47f015d320d070ef71e025174)))) (ho (Rf 0x1284e3cfe1ffd2e4780cbedb7bc184c48ef900f0c81bdb372c567c1100f97fce9d0fa9f94b10251083635e96cff81478120ebc9d414e0abc610160a82cf6ee38285e11016b70e2e50d154a94fbe9) (vo (ho (Rl 0xf37f4822231618a800af7a5a481698482ef02c0ce2afd8bea40fc4480de952a8012a5331b4191) (RK 0xd172727f6b44f7798099922f742c7cce72306d0b1600a7b09864c3680c98b7f0d257d1a56d4190e8a4dbb91dd9e50000cf7605aa1571fce74418)) (vb 0x1532df06692d172380067ca50e038a3732c4014)))) (vo (ho (ho (vo (RL 0x7e2f7d032935da9a84370f32c112bf49265046079b7cfcd718b96ff0d263b5bd20b3ed4fa114f06ea9e7f1b4252fc9844b595ca6117fb97dd0640662f2c82a5fccbb60c4bf749080a8a376bb47f0812362a637136c450de2801e2205ee0987247e) (vb 0xd1f0c48a7bdcde368146ded4421ef6253cb017)) (vo (RK 0xa109f5b83df208d18417a77ae41507f394002a096e227e4cc08b2560cd84f39110cc23117909a088196c3ff7ad09820cfbc63b360c0192e5b901) (Rn 0xe777e7914c77e4600130f1a68c25a2977220130c0229045c1fb010881fbe82fe71d1142d3d33a0edb4cc22612003620140531089214d289b02d3))) (vo (ho (Rvc 0xc5b168cea21d63d004022c92b71761c943f04b092fba7ce485572c18b6f11848a10a484504082081b51bb876c4e2c41636baa9590bceaa8182c90a609c971f85899840cba398c550d810a7371ee) (Rha 0xece3301c8512e91d83f21f0b1319b19ad350190b68656c04d5c5c258c6dcdcb2412339378506909e9e82d2d4421fed17c66c424b0cf9ba6231aa0a46b6c7d59fd29878bf0b04a8d116d0931b18c08ff6657b1c6a12cf9703a9504d0c64c18d01ef)) (ho (Rf 0x1219fc35807c8f17281283ede0e2a0d30fbf05d0eed7e04f7697660d01efb3df94206341926170103d8b8234cc8c4ce812c3c360e27d9da9670f80d6fa991cc92ab4a781f55015d81ebc089ff267) (ho (RC 0x13f9434e6c3fdde968124dae7632c4d4f9560b012fe80d87aa3721520126814a912b3590f66480107b0aa20b6ee136f81eadeeeef22077222810f) oo)))) (ho (ho (Rwc 0x188fd86081d4197b5005be0030c46da1006d01f1602515163d1827388060670ed840e77f8be2aa10daff83c4c296ae6808bd2661635f6e987a0360f48423f260a6539500b9e37ef02c530bbd14811148804233af680b280940649c82f4666e77192) (vo (RK 0x15f1ba4fd439af35e0083cb41ba3d9a258ab02d13d3db9475056a05d80b0cb7fac32a55cc980b4117c3d1b0fe63625f80b4e03b992f7ef41b857f) (Rsc 0x1cc0352793d342e448054b0a5205387f052a00e1b122671b35f49950005615c50d50d6b05b9bea1931b101f88a9c19e0067d85b2848549f0ed0f919a758264604c81cb80579fb4df4df735b840cf1642ad1f02aaaa487006b0eaac243ba7ff391ad))) (vo (ho (vo (ho (Rl 0x13e5f6689b4cd2d7980aa31beb837cb04216141135b90eca3111cb1a80cab0e91031a68a41433b) (RK 0x1636abc9ff516b02c80a746f45d3af19e36e05415899b668fd006f7280c78ad5d03484cf8ae1421466ef386aba53da700c90f9314331da6c4d482)) (ho (Rh 0x18770b434899c594a0080d9fd12419bb661f0ec1717b72ce315fbdfe008243fba93fb082d3b580) (RWa 0x189fc5ca2e44ffbf3807ea6cb99447ec615916216c4d5fb5b50ee27080913622173ee1804d9230))) (vo (ho (RGc 0x13930f5ad9cbc9e8f80ebf4d98f31877b7f0483) oo) oo)) (ho (ho (vo (Rn 0x1afd495bb5f17234b8064a7445e4de69c55a083191ae4c68ee4ad59f0070f076da4829b9b252371aa8d4a5a77a6561100667755b24aad5660c348) (RWa 0x1d3fa0659d2fea9640053159ded571e6d7cd12e1b55dc56fd6016c66005bae4376514b28766238)) oo) oo))))) (ho (ho (vo (Rz 0x1c023c34779263c69806c9bb96f4d03fa39400514575fe70e44e05488094a1b9f339303c6b200719c7a644366514b85007e523c0644c82628c005119bef5fb5dd6b64e009f32b7a03304cc1750070f4b23f6e0c9e5b5e00afd9f94831624721300713e01b17a2f7c112a80d094834b1a641a4bb039) (ho (Rdc 0x2a78e525bca3c23170042f6b57f73abd2e21000276bb466353fffdfb8046ecd85f6e7c74e45006298d391334fe8532f0044cc1568714774b39000268c9b50b0e5a88218048e94faa6c1457c2100625f7cfa70a5a412ec004d6b6df267a7b5c68003223600db1540c2ed00057a8fcac5a8f8f7c6001) (vo (Rn 0x2389a9627595e9334804eb91b046574f8ad60011e43a9d3f720feed700597cc91e59af2f1fa00823c462a291674492f0052c672a75f683dc28001) (ho (Rcc 0x29330e1d69c6932c980436bbbfb7324ca4bb006284ddee750cdd25a3804519cca570d0f9cb300627aa962e9327c3e188049481ada6c3c1ce95003) (Rmb 0x28d7ee27c12cb83b1804434e613714ebabd600327f732fb62c2b9e758045c1531e6f0c991ec003))))) (vo (vo (Rn 0x1af452f7f7afed0970049d44cdb4f13e16c901e17ffaf8763a377610805311a4f5463566a2e253178a6c3a27e97212d00625b56353f934d9a7073) (ho (vb 0x1f01cfa714afed3718056bfd499553159019040) (Rn 0x22a6cbc6571e4f5da803c65b14b603834eec00c1e3b49293106bab21004213dcda58356d9ec21e20f63b268081d2380804548204859b8e5358130))) (ho (vo (Rf 0x26c1ba2a7ae45a641004843b5826f1c327050012135265afd23a0bf3804fd3088e629e2248e1e72521ba69a30e842cb004b3f93036a4e1f4260011facbc19c6f22230b80556513265e24e5fdc008) (RUa 0x26a995cf41fc378d40045640c0b719c7337900429bb01101cd11e8f18042c55cce73904deb0003)) (vo (ho (RC 0x28ca3feaa2a1c64eb003cad98b4726d6ce1e0612745a843cbc3ccc5f0042f771cb7159fd75425124026728ac38416d30040f2ea5866a7a5655139) (Rmb 0x2713aa1f3ff9d526500377c258f692f482af0d8253e7b9b2d70bb882003b5ff3a5682dba5042ab)) oo)))) (ho (vo (ho (vo (ho (Rl 0x1dec8fb4491729e9980429a60135890c6d6507c1ab3bd86fc0e90bc8004be867eb4eb642672150) (Rqd 0x20d7d7e00726978d1803e4af5b360a3e0d990211f1fe91afdf07201680403ded665ce7eee0b2ac1c1baa8c8a1f364bd804757282b5716743060ca1adb6a0f68ff0176e004d15b6a05195a391bbeb)) (ho (vo (vb 0x224b73fb7795ca5c6003b782fe3610b8ce830bc) (Rab 0x2338952dad1ed85ee003852f0cf66bd9209221d24a924c424838768c00383c796165860a0021db)) (vo (Rf 0x249fa8885d17e0cc300373053b46a0ce04df090224464e734615e686803a81969365e6b6f482ae22c1cd14ebe707c3a00391b1d5b6673476871af207f0153c633377fe803c73d25462707604d2ad) (Rba 0x251ef658582f0a83b803622163b6a805fe4d250)))) (vo (vo (ho (Rl 0x1f3c28466c863386b8043fb5ada5e35f29cc09c1ddaf18b713449fb18049abed25584712066161) (vo (Rac 0x1d781bd415b6ed4f9804d0631985a2dc56061471e2b837bf069d984b80480b06875c824323f1511bfb355a09bca38b8804e5fcf405718844fdbec) (RAc 0x2074048b35febefd2004294cf80620be2fe119c))) (ho (Rac 0x2121b575afe14ddf2803f34fb9a63ee618a41d021bb0266e0af1ab66803c85d7c0651a715eb12f1f772c304595579f00040bf31d9602729b3e2af) oo)) oo)) oo) oo))) true (by decide+kernel)
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open gsR gsP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
theorem gTl:gTt 200 1500 ⟨296,129,335,145⟩:=
 gTt.c7a 217129 1763288 (vo (ho (vo (Rxd 0x29a9b806fe93798f988d81cc85b91ed6e187388f89536727d085c6fc9e746ca5511e) (vc 0x14049618a92ec9254cf78b345e6cb00e4cb666a9e)) (vo (Rrd 0x1365fe1807373510a6da75ec520420cdb86567ec42a7b181bb1cc4a0533bb09885ef12e8fe18ae70f0e7ae2d1518535250eb950195f17) (vc 0x150026184abea977d884e81055bf4d529cd2c9900))) (ho (vc 0x1738e6187fde69f32d77d2385dfffef80a21ca25f) (vo (vc 0x6ad5e1811c129e083aedbb856e274b792fe144ae) (ho (vc 0x17b77617e19ce21cc7d05c64572521fa37893d339) (vo (ho (vc 0x172ebe17c4719dff5176bdbc5572f4d8ecee14c3e) (vo (Ry 0x384b30b348040fcec78591c27a70bdc62895b57b16e48617b78341ef1b1759a454b82ed8358d20fec) (ho (vc 0x7610e17b6a3f20b336d87b454f4d4198b2a348a2) (vo (ho (vc 0x7345e16569792036d0691f84f45a2b932a04f141) (RP 0x1ce7a8557f72d80cccf80cf12de059e4e25d4897039abb0ad7288f02b5ae54182659b5aca6cc4e6cf8725d615b676e20219c9f8884cbb6ef928a2d13c8)) (ho (vc 0x7633e16504dae0f3155e36c4f4b4f19c1302e7e7) (vo (Ry 0x3a8ad0aae6aa90507b742ce25bbedacc59277818874ce615ab64260b4da541584cb3ab9994e31148c) (ho (Ry 0x3b1290abbed0f0881f9f08825fa6b2cecfb6717587613615a7738e10292665f04cb25519ce6fd5bec) (vc 0x768ca1559dfd610ef0ab9a84b77a679ddd1d5412)))))))) (ho (RM 0xbf7770a53c725185c97cc2225b0d89da179c581d87ab4617b7884a1b670adb4855a7781a4252bfc1c) (vo (ho (vo (Rwa 0x1e22e0578958c86134e1dc9139bb5368a2a7115383bebf0b7b572709ba3eabda2906536cf75d3fbbb878c0617afa12a14c5e643e85509bfb9f893f6008) (Ry 0x3d7ba0a9b946111b0296428261ab39d572752ead17a3ee15e0499a1e978493404ef3c87a6e11da0f2)) (vo (ho (vo (Rwa 0x1deb98550fef385c28afac612e96a3687e10112083bba90afb03970a652bdda826fc20dd0264f6ef4877e9616496506157385afc04f4aaffa09bf8b391) (Ry 0x3c7220a77a0110e49d890b62546154d312b555a70789d0153d9cc21a4bfbb7484bcb69ba43ab443da)) (vo (ho (vo (RMb 0xeeb602a3981542d1aed77b0959b26f439932931c1db82855cfe3f84fd446a0a12fc018e7f66da1f703ba4a0aa5d8210ad9555eb025c488bd08a14644b076cee15a3cb0a131a3fd1744cae84d9f2141b352) (Ry 0x3beab0a63c04b0c92eb81ba24d8c2bd1dfbccca9077c3a14f5957a184b10ccc44a6a1a9a3070d6089)) (RSc 0xf039428f6b92c2b87eb994090fe593433d3866ce1e02b852a69078663459972124e05f690db1414d03bf1b0a92da870983f32cec255b727cfccd34314877d1a1555c85a16cc8685184b75efda22f130d14)) (ho (Ry 0x3c85a0a3a7ca90f57ac36ec244fbebd3f65338a3878f9814a23d2a1dd4939a8049554d5a7343939fa) (ho (RP 0x1e3a884f9e90087232f866f11a7a3b69a27a871fc3c7350a02d46d0f9ff47530238b5f2d434ae94bb8788541456ef521ca7aa961c4824c81a686b24572) (vc 0x79528142a6c0e1c4c6d9d1c47730eba682ec19fd))))) (ho (RM 0x3d81c09fb0faf139f407d4c23c2580d715f79a8507a0ec149689de220db8444c499d925aa461f7a16) (vo (ho (Ry 0x3d00009e9ea9f11f00460fa2342dd0d5e9308971079ee413ff86e223054f2c44473623fab19fc3840) (Rpa 0x1e91d04e3049c889fce0d751158e576ac863695043cfa309b4b8711279ec845622867a9d65e7350120797a013b6e14a225b902ca4460f5bbaaca13b33f)) (ho (vc 0x7b1501364759a293cabfe80452faa9afdb7a578a) (Rpa 0x1ecf004bd28358a2d8579fc10daa0f6bf0ab084fc3d7490969d2ef15122ecc36218c540d85142e4cb87a6ec131db63e278c1d7ca844101b1aeafb74fad)))))) (ho (RM 0xc058709b1d3851d5cce59dc2348ca6de481e47fc97df4e1494777a2f398fffb04a98f0db3de71d327) (vo (ho (RM 0xbe89f0965485918ea73e1b821cb6d0db110bf30c87bf84135cfe922c6f3731ac4582d5db211b54be4) (vo (ho (vc 0x7c09c12cf96f62e6d405510433dda3b3c127b206) (Ry 0x3e1860931de7717788240d820c35aada332336e987c1f0128be9162fadd87c0c4229d33b4cfb7ae2b)) (ho (vc 0x17cafe12412c7e333245cda84160d5bb7505cb7a9) (Ry 0x3e92c08ec88211a9800e9d41fdb89ddc862db61c07d13c11ffb03634de4a895040548ebb8b54f952b)))) (ho (vc 0x17fe8e123fdeb23d7771328041ca959beefcff1c5) (RGa 0x5ffa3844de2ce9050e834200f79a97708a14a1e643f1d408bcdbf31d8aa9f3fa1f4a22fdebb4b175897e0de11b936e238f29d899c3f98f77bba9ad3612))))))))))) (vo (ho (vo (ho (Rf 0x4ca5853377a368f080e964043509aff0d0100b038e3266baa9591670323a0667904c35664401c02d35553b23022fae817bc28c76067bb7e8801001e2db72cb7141fb483c0b5ecd902b40f22c011) (vo (Rf 0x5e56a91840d358b8027d3eae6d0988631fa012058a8ec48ffeb497888a52381a5058a83c4406003e9928863f58d16f82990acb5107e1c25a503503cd687883118d1e208f99dd7c7048f5b1a30ba) (Rqc 0xb206dfad21f4bbe400c2e83eb010a0d0fb200d09194f29889fdd53380c81434120f10c16eb174076db63e27f9dadd880cf1541580d604fc8f095))) (RLc 0xf0d38cfe832474ed803645aec63a9150dc20140b18b52bf663d4256003d889e822eb56f38721509f02a6d045abced70053c3ade02cde4941306d0dcbf41c7f738bbe8006dfe3b5717e30ba030770b8cefc9e1f88e393805a940bdc16e951f7402c09d737181354e21a20077590f5e12db112201910cf2ce4655834843c8051b94e3a18f993a8100f08fe7fbf3370c793e0070098c9a0ff996afc0250ac7faca6edd49594006290ab4e1592dade801606afab67b4e0dd63b80a9528c690d6222e6901b)) (vo (ho (Rjb 0xd5f67409041302cd80bc818971237df63f401307924c9f08f2db1250283570ca5150dfbb3c02a0745061e6c1b955ee08acef37360c9efb2f409a0a2fce2049a5a763100c17152871f160bad201708b23fba608a5dfef82f56ee6710f48873ce046051230de7bdfdda86829b287598118532ddc064068401b68b09a98e2088a2a07e70623b18b306c) (vo (Rf 0xb5f0deeddcd6d1358271db2f1519b8276df0190ab932462f9f81661090875b1ec0f8f8a33406909672f23c1e3b01a482795e634c176818e1f04b091691455ea5e547189271126880e19b4a33082) (ho (Rn 0xe4336dcb806c7af100b240b7322a2dc8c0a05d0b9d9cce9a896510c812e132ce120737b93a1700ef539ada047a712180baaf491425cb3b7ec0f8) (RWa 0xfded4517eef9639700b0d944f72c5e556c20b00ce2cb0e5d9e00d5f012bfe7b812217f877610f)))) (ho (ho (RG 0x1320dc7c5046c0646003242a93347a752bac01f10fbdc28c85edd8478033e0c48b41b22a7ff2aa0fa1c8a1225292feb8051170804338dae7e10360d68942a90a0688fa005318d1052fae8cc3e192) (vo (Rl 0x114baf0813906fd0e804bbd343e3e03960b002d0fc029608e2bd9f888067502e4432ce800940b4) (Rf 0x16b7192ba047c8b9c002f441bbc544a4f67e00e13dda72cf68535d03803acf98f248ebb8c1d0f91411b7e7c7fb45a72003055c8884ec397fb60cf116b8f924cbcfd82e803c00497b444ee6d901ad))) (vo (ho (vo (Rn 0x119c8f15a0573c4f9006297cc193b3801d630541124f8b37005b99cb80768c62b334ae1112114211b2280a94f5caf600066022d6c360f02a07141) (Rpc 0x1492034e0448c6fec804a20fe5543f1a8a6e1621374089101dc1ebf6004a9edb7241f88f3e40ec)) (RGc 0x131b2602d1ee9399d0075791339377a7218b15e)) (ho (ho (vo (Rh 0x1667625a9db31914c0039d360ff4d90bcd8c0831516c32d2dd6977bb003a4c25c34b4592292348) (RWa 0x17162aae3114e181c002e84284257ed4481012e15943fa4760257e748033b0eacc51fc64836238)) oo) oo))))) (ho (ho (vo (Rz 0x13127a509d5b45a7100287196754fa3b45750050db10651efa327146803812ac9b3adc09fc000710ecd4f50226c24dc002af053b7476255a630050b7f86a658741a9780039892f6734a757331007099a8529b5566ae17003bccfe3532f3932690070cfefde9b5e0243de0046fff3de1b71189fc039) (ho (Rdc 0x1cb9180cfc0e63c16801810e9f1757d572600001a994b89620413fd4001987c72770244bc8a0061be6c1156d2691ee200184f488773169130100019d21aafac9f02fe30019cb87e86dccc0abb0061988be959932dc37d001b6d943c693d1e77200316f8a40cb7456a8f9801f299f4e5cecd373a001) (vo (Rn 0x18757525d370487be801defff2e67d81e47100114be3969e1ae86b538022422cb15cd665a6a008185eb53d05c69cfc6001e7c9fee6134cf6e7001) (ho (Rcc 0x1c2ca40027af5fd4980190d456b74d0efaed0061b622ade3a9c2567f8019488020727b01db20061b0e39f197361ca69801ade1cbb6dc706770003) (Rmb 0x1c41847bffef64cba001a2606ab72db588940031b7c4e33a47a5369e001a5e75eb70976786a003))))) (vo (vo (Rn 0x144559ae908264ba50023f6233850951f3de01e1228cc14c1ffe5aaa0029b4e92247644bfa825310fc5f08dd3930b7b802b22dc20411c0e52c073) (ho (vb 0x15ff8ac16e9cf73b000238f9fb257a3d7498040) (Rn 0x19cf2240041e7d175801c33692e610104b7e00c16a1128585e51ca00801fa1a70659a129e4b21e181aa9d86926e9b05001ee8a8b95a873f812130))) (ho (vo (Rf 0x1b44654ee5db4cf1e001cfcc2b47067f41710011760951f54497a141002082517e65c0986a11e719dac30c356b74fc7001d6eca3c6c21205f100115fbb4c6c1253b3d28021aa0053614f9ba34008) (RUa 0x1af798c1f2bb1a0e6801b655b957323451fd0041d08086b98aea72d38019f0f5cf751eab19a003)) (vo (ho (RC 0x1d6a8a3422e7cb8f38019ec284873b0f00300611bed6370b9b92450d801bbfb8f472a2a152b2511a1b31f2cd816e308001c360f7367a9b38a1139) (RRc 0x1a86a8daabeb2fb35001ac0c52566550c7dd4161b55b5c467df908ed001aab6050692ab5d1c2ab)) oo)))) (ho (vo (ho (vo (Rsc 0x195e8cd03f83310f780206bae1a61282ac8402117eae161573bf066d802115af6d5dd6eb3782ac1712790823e942c140026077149571d33da00ca16df48e74c7b85b328021d5012c59d8f565c07c148114c0f13adb9a000277fe08c4fe8ab09c150) (ho (vo (Rh 0x19b6774ee76f9a736001d90fb2d62598d5d30bc1842317df3b290511801e65cd525e95ee37b318) (Rab 0x1abafbb0ce8291ab8801bbd00ed6774c930221d1b99963294434d857001b00bd726652480d41db)) (vo (RNc 0x1b38575311f562fc7801c738f23692ad89da1dd1a66db2fddef734a3001e19aaa8667b2e8c82ae1a976d65cc5715209801cc729306718b1b981af18e623ae0111368ba801ec0b0686302e95032ad) (Rba 0x1c5aa80318bdc125b001b0636766b3a46390250)))) (vo (vo (ho (Rl 0x1860e96dcbd004fa880248833185f6bcdc8509c17587821b5eca95ec0027ffbf1a595800f19161) (Rme 0x1969b00c7cdf394a9802409ab866333c8a8d19c172b8ecb60e30bba2002a95c4625b1b400ad1471850eb35bb299192280277e00795cf8dc786151)) (ho (Rac 0x19d232548009cb5e38021b07eb7648642a6d1d01a25f49a11caedc03801fb9e806659eddaec12f186c068d11c1fc2df80223bb3ac615bb06472af) oo)) oo)) oo) oo))) true (by decide+kernel)
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
private theorem gTv:gTt 200 1500 ⟨55,111,94,145⟩:=
 gTt.gkL gTm gTn
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTw:gTt 200 1500 ⟨14,111,94,145⟩:=
 gTt.gkL gTc gTv
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTx:gTt 200 1500 ⟨14,76,94,145⟩:=
 gTt.gkL gS1 gTw
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTy:gTt 200 1500 ⟨95,76,174,145⟩:=
 gTt.gkL gTo gTp
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTz:gTt 200 1500 ⟨14,76,174,145⟩:=
 gTt.gkL gTx gTy
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTA:gTt 200 1500 ⟨14,6,174,145⟩:=
 gTt.gkL gS0 gTz
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTB:gTt 200 1500 ⟨256,41,295,75⟩:=
 gTt.gkL gTs gS2
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTC:gTt 200 1500 ⟨296,50,315,58⟩:=
 gTt.gkL gS4 gS5
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTD:gTt 200 1500 ⟨296,41,315,58⟩:=
 gTt.gkL gS3 gTC
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTE:gTt 200 1500 ⟨296,41,335,58⟩:=
 gTt.gkL gTD gS6
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTF:gTt 200 1500 ⟨296,59,335,75⟩:=
 gTt.gkL gS7 gS8
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTG:gTt 200 1500 ⟨296,41,335,75⟩:=
 gTt.gkL gTE gTF
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTH:gTt 200 1500 ⟨256,41,335,75⟩:=
 gTt.gkL gTB gTG
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTI:gTt 200 1500 ⟨256,6,335,75⟩:=
 gTt.gkL gTr gTH
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTJ:gTt 200 1500 ⟨175,6,335,75⟩:=
 gTt.gkL gTq gTI
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTK:gTt 200 1500 ⟨216,76,255,110⟩:=
 gTt.gkL gTa gTb
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTL:gTt 200 1500 ⟨175,76,255,110⟩:=
 gTt.gkL gS9 gTK
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTM:gTt 200 1500 ⟨175,76,255,145⟩:=
 gTt.gkL gTL gTd
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTN:gTt 200 1500 ⟨256,76,295,110⟩:=
 gTt.gkL gTe gTf
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTO:gTt 200 1500 ⟨296,76,335,110⟩:=
 gTt.gkL gTg gTh
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTP:gTt 200 1500 ⟨256,76,335,110⟩:=
 gTt.gkL gTN gTO
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTQ:gTt 200 1500 ⟨256,111,295,145⟩:=
 gTt.gkL gTi gTj
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTR:gTt 200 1500 ⟨296,111,335,145⟩:=
 gTt.gkL gTk gTl
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTS:gTt 200 1500 ⟨256,111,335,145⟩:=
 gTt.gkL gTQ gTR
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTT:gTt 200 1500 ⟨256,76,335,145⟩:=
 gTt.gkL gTP gTS
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTU:gTt 200 1500 ⟨175,76,335,145⟩:=
 gTt.gkL gTM gTT
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTV:gTt 200 1500 ⟨175,6,335,145⟩:=
 gTt.gkL gTJ gTU
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
private theorem gTW:gTt 200 1500 ⟨14,6,335,145⟩:=
 gTt.gkL gTA gTV
  (by intro x y h;unfold giA.has at *;dsimp only at *;omega)
variable{S:Finset α}
theorem gSZ.gjz(h:gSZ 200 1500 j g t S b u m)(wide:Bool):
  gTu wide j g t S b u m:=gTW h h.extent wide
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
def nGk(_:bGa k f j)(wide:Bool)(D C:Finset (Poly E))(M:Poly E→ℚ):Prop:=
 ∃z r t,aB4 (∏H∈D,H) f.aaR j 144500 63000 r t z∧nKH wide (∏H∈D,H) C M z
namespace Branch
variable[CharP k primeK](p:Branch base I wide)
include p
theorem nKG(hg:nFx I)(hA:I₀⊆I)
  (h₁:I₀.Nonempty)(h₂:(I \ I₀).Nonempty)
  (h:∀M,Distributed f.aaR j I M→(∑H∈I₀,M H)=(region f.aaR j I₀).card →
   nGk base wide I₀ (I \ I₀) M):
  False:=by
 let A:=region f.aaR j I₀
 let S:=region f.aaR j I \ A
 have hu:A⊆f.aaR:=nFL
 have ht:S⊆f.aaR:=sdiff_subset.trans nFL
 have hL:=p.group hA h₁ (fun H hh=>p.agu hg H (hA hh))
 have hI:=p.group sdiff_subset h₂ (fun H hh=>p.agu hg H (mem_sdiff.mp hh).1)
 have hU (x) (hx:x∈A):eval (j x) (∏H∈I₀,H)=0:=(mem_filter.mp hx).2
 have hd (x) (hx:x∈S):eval (j x) (∏H∈I₀,H)≠0:=
  fun he=>(mem_sdiff.mp hx).2 (mem_filter.mpr ⟨ht hx,he⟩)
 have hS (x) (hx:x∈S):eval (j x) (∏H∈I \ I₀,H)=0:=by
  have h₃:eval (j x) (∏H∈I,H)=0:=(mem_filter.mp (mem_sdiff.mp hx).1).2
  rw[←prod_sdiff hA,map_mul] at h₃
  exact(mul_eq_zero.mp h₃).resolve_right (hd _ hx)
 apply base.abd.nKF (Subset.refl _) hu ht hL hI
  (fun H hh=>p.ahF (mem_sdiff.mp hh).1 (p.agu hg H (mem_sdiff.mp hh).1))
  hU hS hd
 intro w₁ w₂ hp hq
 obtain⟨z,r,t,hs,μ₂,hμ,h₁⟩:=h _ (ae1 hA hp hq) (nFI hp)
 refine⟨z,r,t,hs,μ₂,hμ,?_⟩
 exact fun H hh=>by simpa only[hLr,if_neg (mem_sdiff.mp hh).2] using h₁ H hh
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
variable{M:Poly E→ℚ}
def nF5(H:Poly E):=200*H.totalDegree+1500*idx H
def nF3(I:Finset (Poly E)):=I.filter (fun H=> ¬dLY H.totalDegree (idx H))
theorem nF6:H∈nF3 I↔H∈I∧ ¬dLY H.totalDegree (idx H):=
 mem_filter
theorem cf1:H∈I \ nF3 I↔H∈I∧dLY H.totalDegree (idx H):=by
 simp only[mem_sdiff,nF6]
 exact⟨fun ⟨a,b⟩=>⟨a,by_contra fun h=>b ⟨a,h⟩⟩,fun ⟨a,b⟩=>⟨a,fun h=>h.2 b⟩⟩
theorem nF4(hn:C₀={H})
  (h:gTu wide H.totalDegree (idx H) (M H) I₀ totalDegree idx M):
  gju wide C₀ I₀ totalDegree idx M:=by
 subst C₀
 obtain⟨μ,μ₁,hq,h₀,h₁⟩:=h
 simp only[gju,sum_singleton,mem_singleton,forall_eq]
 exact⟨fun _=>μ,μ₁,hq,h₀,h₁⟩
structure cfe(R S:Finset (Poly E)) (M:Poly E→ℚ):Prop where
 hB:nFu R+nFu S≤335
 hU:kYI R+kYI S≤145
 hD:ati R+ati S≤81
 front:∀H∈R,gi2 H.totalDegree (idx H) (M H)
 back:∀H∈S,Frugal19 H.totalDegree (idx H) (M H) ∧
  M H≤(gjc 200 1500 H.totalDegree (idx H):ℚ)
 mass:((giF*gjk (nFu R+nFu S) (kYI R+kYI S)
  (ati R+ati S):ℕ):ℚ)≤(∑H∈R,M H)+∑H∈S,M H
theorem cfe.one(d₀:cfe I₀ I₁ M)(hn:I₁.Nonempty)(h:I₀.card=1):
  gju wide I₀ I₁ totalDegree idx M:=by
 obtain⟨H,rfl⟩:=card_eq_one.mp h
 obtain⟨hb,hu,hd,hL,hS,hm⟩:=d₀
 simp only[nFu,kYI,ati,sum_singleton,mem_singleton,forall_eq] at hb hu hd hL hm
 apply nF4 (H:=H) rfl
 exact gSZ.gjz ⟨hn,hb,hu,hd,hL,hS,hm⟩ wide
theorem cfe.many(d₀:cfe I₀ I₁ M)(h:3≤I₀.card):
  gju wide I₀ I₁ totalDegree idx M:=by
 refine gSe.gjz ⟨h,d₀.hB,d₀.hU,d₀.hD,d₀.front,?_,d₀.mass⟩ wide
 intro H hh
 obtain⟨hf,hlo⟩:=d₀.back H hh
 refine⟨hf,hlo.trans (Nat.cast_le.mpr ?_)⟩
 unfold gjc
 exact Nat.mul_le_mul_left _ (by omega)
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
variable{M:Poly E→ℚ}
variable[CharP k primeK]
namespace Branch
variable(p:Branch base I wide)
include p
theorem mixed(hg:nFx I)(d₀:Distributed f.aaR j I M)
  (hlo:nF1 (nF3 I) ∅ nF5 M):cfe (I \ nF3 I) (nF3 I) M:=by
 obtain⟨hb,hu,hd⟩:=unpair (show nF3 I⊆I from filter_subset ..)
 refine⟨hb.ge.trans p.degree,hu.ge.trans p.order,hd.ge.trans p.defect,?_,?_,?_⟩
 · intro H hh
   obtain⟨hh,h₁⟩:=cf1.mp hh
   exact p.item d₀ hh ⟨p.agu hg H hh,h₁⟩
 · intro H hh
   obtain⟨hm,hn⟩:=nF6.mp hh
   exact⟨⟨(p.data hm (p.agu hg H hm)).low,aCn _,hn,(p.cheap d₀ hm).le⟩,
    hlo.low H (mem_sdiff.mpr ⟨hh,notMem_empty _⟩)⟩
 rw[←hb,←hu,←hd,sum_sdiff (show nF3 I⊆I from filter_subset ..),Nat.cast_mul]
 exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (nF8 I)) (Nat.cast_nonneg _)) (p.mass d₀)
theorem nF7(ha:C₀⊆I)
  (hh:gju wide (I \ C₀) C₀ totalDegree idx M):gj0 wide I M:=by
 obtain⟨μ,μ₁,hpay,hR,hS⟩:=hh
 let r:Poly E→ℚ:=fun H=>if H∈C₀ then μ₁ H else μ H
 have h₁ (H) (hh:H∈I \ C₀):r H=μ H:=if_neg (mem_sdiff.mp hh).2
 have h₂ (H) (hh:H∈C₀):r H=μ₁ H:=if_pos hh
 obtain⟨hb,hu,_⟩:=unpair ha
 obtain⟨hB,hU⟩:=p.equation (Subset.refl I)
 unfold gj0
 dsimp only
 rw[hB,hU,hb,hu]
 refine⟨r,?_,?_⟩
 · rw[←sum_sdiff ha,sum_congr rfl h₁,sum_congr rfl h₂,←add_assoc]
   exact hpay
 intro H hi
 by_cases hc:H∈C₀
 · rw[h₂ _ hc];exact hS H hc
 have ht:=mem_sdiff.mpr ⟨hi,hc⟩
 rw[h₁ _ ht];exact hR H ht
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
variable{M:Poly E→ℚ}
theorem nGl(hne:U≠V)(hn:C₀={U,V})
  (h:gjn wide U.totalDegree (idx U) V.totalDegree (idx V) (M U) (M V)
   I₀ totalDegree idx M):
  gju wide C₀ I₀ totalDegree idx M:=by
 subst C₀
 obtain⟨μ,μ',η,hq,hU,hV,h₀⟩:=h
 let cost:=fun C=>if C=U then μ else μ'
 have he:cost U=μ:=if_pos rfl
 have he':cost V=μ':=if_neg (Ne.symm hne)
 simp only[gju,sum_pair hne]
 refine⟨cost,η,?_,?_,h₀⟩
 · rwa[he,he',←add_assoc]
 intro H hh
 simp only[mem_insert,mem_singleton] at hh
 rcases hh with rfl|rfl
 · rwa[he]
 rwa[he']
theorem cfe.two(d₀:cfe I₀ I₁ M)(hn:I₁.Nonempty)(h:I₀.card=2):
  gju wide I₀ I₁ totalDegree idx M:=by
 obtain⟨U,V,hne,rfl⟩:=card_eq_two.mp h
 obtain⟨hb,hu,hd,hL,hS,hm⟩:=d₀
 simp only[nFu,kYI,ati,sum_pair hne] at hb hu hd hm
 apply nGl hne rfl
 refine hA9.gjz ⟨hn,hb,hu,hd,hL U (mem_insert_self ..),?_,hS,hm⟩ wide
 exact hL V (mem_insert_of_mem (mem_singleton_self V))
theorem cfe.gjz(d₀:cfe I₀ I₁ M)(h:I₀.Nonempty)(hn:I₁.Nonempty):
  gju wide I₀ I₁ totalDegree idx M:=by
 have hp:=card_pos.mpr h
 by_cases h₁:I₀.card=1
 · exact d₀.one hn h₁
 by_cases h₂:I₀.card=2
 · exact d₀.two hn h₂
 exact d₀.many (by omega)
namespace Branch
variable[CharP k primeK](p:Branch base I wide)
include p
theorem nGb(hg:nFx I):
  (I \ nF3 I).Nonempty∧(nF3 I).Nonempty∧nF3 I⊂I:=by
 obtain⟨H,hh,h₀⟩:=p.exception hg
 obtain⟨U,hu,_,h₁⟩:=hg
 exact⟨⟨U,cf1.mpr ⟨hu,h₁⟩⟩,⟨H,nF6.mpr ⟨hh,h₀⟩⟩,filter_subset ..,
  fun he=>(nF6.mp (he hu)).2 h₁⟩
theorem nGd(hg:nFx I)(d₀:Distributed f.aaR j I M)
  (h:nF1 (nF3 I) ∅ nF5 M):gj0 wide I M:=by
 obtain⟨hR,hS,hs⟩:=p.nGb hg
 exact p.nF7 hs.1 ((p.mixed hg d₀ h).gjz hR hS)
end Branch
end aaa.bo9
end
end
end
