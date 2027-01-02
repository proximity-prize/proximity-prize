import ProximityPrize.SubmissionLower.BoxAvailable19
import ProximityPrize.SubmissionLower.FixedPrefix19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace aaa.aeP
open Finset aaq
open scoped Classical
/-- An upper bound with fixed price t per unit of the singularity allowance.
Its bound on each order e is affine in the density d. -/
structure gjH(h k c z d:ℚ) (N m:ℕ) (κ σ t:ℚ):Prop where
 pos:0<h
 fee:0<d
 bound:∃a:ℚ,gjI.Bound h k c z d N m a (d*t)∧a+κ*t<σ
variable{N m:ℕ}{h k c z d p q κ σ t:ℚ}
 {h₁ k₁ c₁ z₁ d₁ κ₁ σ₁ h₂ k₂ c₂ z₂ d₂ κ₂ σ₂:ℚ}
theorem gjH.valid(h₀:gjH h k c z d N m κ σ t):gjI.Valid h k c z d N m 0 κ σ:=by
 obtain⟨a,hb,ha⟩:=h₀.bound
 intro J
 apply hb.valid h₀.fee
 rwa[zero_add,mul_left_comm κ d,mul_div_cancel_left₀ _ h₀.fee.ne']
theorem gjH.mix(h₀:gjH h₁ k₁ c₁ z₁ d₁ N m κ₁ σ₁ t)
  (h₃:gjH h₂ k₂ c₂ z₂ d₂ N m κ₂ σ₂ t)
  (hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (eh:h=p*h₁+q*h₂)(ek:k=p*k₁+q*k₂)(ec:c=p*c₁+q*c₂)
  (ez:z=p*z₁+q*z₂)(ed:d=p*d₁+q*d₂)
  (eκ:κ=p*κ₁+q*κ₂)(eσ:p*σ₁+q*σ₂≤σ):
  gjH h k c z d N m κ σ t:=by
 have pos (x y:ℚ) (hx:0<x) (hy:0<y):0<p*x+q*y:=by
  rcases hp.eq_or_lt with hp'|hp'
  · subst p
    rw[zero_add] at hs
    rw[hs,zero_mul,one_mul,zero_add]
    exact hy
  exact add_pos_of_pos_of_nonneg (mul_pos hp' hx) (mul_nonneg hq hy.le)
 have hh:=eh.symm ▸ pos _ _ h₀.pos h₃.pos
 have hd:=ed.symm ▸ pos _ _ h₀.fee h₃.fee
 obtain⟨a,ha,ha'⟩:=h₀.bound
 obtain⟨b,hb,hb'⟩:=h₃.bound
 refine⟨hh,hd,p*a+q*b,⟨?_,?_⟩,?_⟩
 · exact mul_nonneg hd.le (nonneg_of_mul_nonneg_right ha.1 h₀.fee)
 · intro e he hm
   have hc:gjI.gjJ h k c z d N e ≤
     p*gjI.gjJ h₁ k₁ c₁ z₁ d₁ N e+q*gjI.gjJ h₂ k₂ c₂ z₂ d₂ N e:=by
    unfold gjI.gjJ
    rw[←mul_div_assoc p,←mul_div_assoc q,←add_div]
    refine div_le_div_of_nonneg_right ?_ gjI.gjK.le
    unfold aav row cell
    rw[mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i _=> ?_
    rw[mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun j _=>aDV hp hq hh h₀.pos h₃.pos eh ?_
    rw[ez,ek,ec,ed]
    ring
   exact hc.trans ((add_le_add (mul_le_mul_of_nonneg_left (ha.2 e he hm) hp)
    (mul_le_mul_of_nonneg_left (hb.2 e he hm) hq)).trans_eq (by rw[ed];ring))
 · have h₁':=sub_pos.mpr ha'
   have h₂':=sub_pos.mpr hb'
   rw[eκ]
   linarith only[pos _ _ h₁' h₂',eσ]
theorem gjH.segment(h₀:gjH h k c z d₁ N m κ σ₁ t)
  (h₁:gjH h k c z d₂ N m κ σ₂ t)
  (hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (ed:d=p*d₁+q*d₂)(eσ:p*σ₁+q*σ₂≤σ):
  gjH h k c z d N m κ σ t:=by
 have aux (a:ℚ):a=p*a+q*a:=by rw[←add_mul,hs,one_mul]
 exact h₀.mix h₁ hp hq hs (aux _) (aux _) (aux _) (aux _) ed (aux _) eσ
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aaq
open aeP
variable{h k c z d f n N m μ t:ℕ}
def gjL(h k c z d f n:ℕ):=aRy h z (k+c) f (c*f+d) n
def gjM(h k c z d f n μ t:ℕ):Prop:=
 let b:=gjL h k c z d f n
 0<h∧0<k∧0<d∧0<f∧b+2+k*t≤μ ∧
  aR9 b (aR7 h z (k+c) n) (d*t/f) (c*f+d) d
instance:Decidable (gjM h k c z d f n μ t):=by
 unfold gjM;dsimp only;infer_instance
theorem gjM.sound(h₀:gjM h k c z d f n μ t)(m:ℕ):
  gjH h k c z ((d:ℚ)/f) n m k μ t:=by
 obtain⟨hh,hk,hd,hf,ha,hp⟩:=h₀
 have hb:=aRz hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have ht:=hp.sound hf (aR8 hh (show 0<k+c by omega) z n)
  (aDJ (by positivity) z h n) hb
 rw[aRu hf,Nat.cast_add] at ht hb
 have hr:0<(d:ℚ)/f:=by positivity
 have hq:=gjI.aCW (Nat.cast_nonneg c) hr (by positivity:0<(h:ℚ)) (by positivity)
  (Nat.cast_nonneg _) ht m
 have ht':(↑(d*t/f:ℕ):ℚ)≤((d:ℚ)/f)*t:=by
  rw[div_mul_eq_mul_div,le_div_iff₀ (by positivity:(0:ℚ)<f)]
  exact_mod_cast (Nat.div_mul_le_self (d*t) f)
 refine⟨Nat.cast_pos.mpr hh,hr,basic h z ((k:ℚ)+c) ((c:ℚ)+d/f) n,⟨hq.1.trans ht',?_⟩,?_⟩
 · intro e he hm
   have hp:(1:ℚ)≤e:=by exact_mod_cast he
   exact(hq.2 e he hm).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht'
    (mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg _))))
 · unfold gjL at ha
   have hq:(↑(aRy h z (k+c) f (c*f+d) n):ℚ)+2+k*t≤μ:=by exact_mod_cast ha
   linarith only[hq,hb.2]
/-- The same integer t for both endpoints makes all multiplicity penalties
affine in the effective number of labels. -/
structure giC where
 s:ℕ
 v:ℕ
 f:ℕ
 rate:ℕ
 eps:ℕ
 slope:ℕ
 left:ℕ
 right:ℕ
namespace giC
variable{p:giC}{b u β ι r w lo hi:ℕ}{wide:Bool}
def ok(p:giC)(wide:Bool)(b u β ι r w lo hi:ℕ):Prop:=
 let k:=gjO p.v b u p.s β ι
 let y:=gjO p.v b u p.s 144503 63003
 let h:=gjN p.v b u p.s
 let c:=gjO p.v b u p.s r w
 let j:=144500/(r+β)+1
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 dNg b u p.s p.v p.f p.rate wide ∧
 0<lo∧0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.eps ∧
  p.rate*y*a*min (6*(720*(hi+1))+3*k*p.f) (12*(720*(hi+1))+k*p.f)
   ≤ p.eps^2*p.f*(q*6*p.f) ∧
  gjM h k c (y+p.eps) (720*lo) p.f j p.left p.slope ∧
  gjM h k c (y+p.eps) (720*hi) p.f j p.right p.slope
instance:Decidable (p.ok wide b u β ι r w lo hi):=by
 unfold ok;dsimp only;infer_instance
theorem ticket(hp:p.ok wide b u β ι r w lo hi):
  dNg b u p.s p.v p.f p.rate wide:=hp.1
theorem linear(hp:p.ok wide b u β ι r w lo hi)
  {x y:ℚ}(hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (hn:(n:ℚ)=x*lo+y*hi):
  let k:=gjO p.v b u p.s β ι
  let z:=gjO p.v b u p.s 144503 63003+p.eps
  let h:=gjN p.v b u p.s
  let c:=gjO p.v b u p.s r w
  gjH h k c z (density p.f n) (144500/(r+β)+1) β k
   (x*p.left+y*p.right) p.slope:=by
 obtain⟨_,_,_,_,_,_,_,_,h₀,h₁⟩:=hp
 dsimp only
 refine(h₀.sound β).segment (h₁.sound β) hx hy hs ?_ le_rfl
 unfold density
 push_cast
 rw[hn]
 ring
end giC
end aaa.aaq
end
end
section
noncomputable section
namespace aaa.aaq.giC
open aeP
variable{b u β ι r w lo hi n l:ℕ}{p:giC}{wide:Bool}
theorem sound{B:Box (Fin 4)}(h:p.ok wide b u β ι r w lo hi)
  (hg:gjP p.v B b u l p.s)
  {x y:ℚ}(hx:0≤x)(hy:0≤y)(hs₀:x+y=1)
  (hl:lo≤n)(hu:n≤hi)(hn₀:(n:ℚ)=x*lo+y*hi):
  0<n∧0<(p.f:ℚ)∧0<(p.rate:ℚ)∧0<aD7 B l b u ∧
  gis B b u l 144500 63000 (n+1) p.f p.rate (charge B l b u β ι) p.eps ∧
  gjI.Valid (aD7 B l b u) (charge B l b u β ι)
   (charge B l b u r w) (charge B l b u (144500+3) (63000+3)+p.eps)
   (density p.f n) (144500/(r+β)+1) β 0 (charge B l b u β ι)
   (x*p.left+y*p.right):=by
 have h₀:=linear h hx hy hs₀ hn₀
 obtain⟨_,hn,hv,hs,hf,hr,he,hm,_,_⟩:=h
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ht:0≤(a:ℚ)/q:=by positivity
 refine⟨hn.trans_le hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq,←gjR hs]
   exact h₀.pos
 · refine⟨Nat.cast_pos.mpr he,(a:ℚ)/q,ht,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (aRS hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact aSs hq h₂
   rw[hg.aDD,hg.aDD,←gjS hs,←gjS hs]
   refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (gjQ hf hq hm)
   have ht:density p.f (n+1)≤density p.f (hi+1):=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.succ_le_succ hu)) (by positivity)
   exact min_le_min (add_le_add ht le_rfl)
    (add_le_add (mul_le_mul_of_nonneg_left ht (by norm_num)) le_rfl)
 rw[hg.volume_eq,hg.aDD,hg.aDD,hg.aDD,←gjR hs,←gjS hs,←gjS hs,
  ←gjS hs]
 dsimp only at h₀
 rw[Nat.cast_add] at h₀
 intro J
 exact h₀.valid
end aaa.aaq.giC
end
end
section
noncomputable section
namespace aaa.aeP
open MvPolynomial Finset Module abk.Geometry abk.agR aae aaq
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "Poly" => MvPolynomial Coord
variable{E J:Type} [Field E]{H F D:Poly E}
 {T T₀ S:Finset J}{y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}{b u β ι r w n lo hi:ℕ}
 {wide:Bool}{m μ:ℚ}{p:giC}
def dGQ(H:Poly E)(T:Finset J)(y:J→ Coord→E)(wide:Bool):Prop:=
 ∀s v f R:ℕ,dNg H.totalDegree (idx H) s v f R wide→ gWp H T y s v f R
/-- A numerical invoice for one of the projections. The graph ticket is
the only part that has to be realized on a particular field of jets. -/
def gj6(wide:Bool)(b u β ι r w:ℕ)(m μ:ℚ):Prop:=
 ∃(p:giC) (lo hi n:ℕ) (x z:ℚ),p.ok wide b u β ι r w lo hi ∧
  0≤x∧0≤z∧x+z=1∧lo≤n∧n≤hi∧(n:ℚ)=x*lo+z*hi ∧
  (n:ℚ)≤ m∧x*p.left+z*p.right≤μ
theorem gj6.project[Infinite E]
  (h:gj6 wide H.totalDegree (idx H) F.totalDegree (idx F)
   D.totalDegree (idx D) (giy S e k) μ)
  (hc:dGQ H T y wide)
  (hs:aCO T₀ y 144500 63000 144500 P adI.Entry.aES)
  (hT:T⊆T₀)(hS:S⊆T)(hF:F≠0)(hD:D≠0)(hp:Prime H)
  (hb:0<F.totalDegree)(hz:∀x∈S,eval (y x) D≠0)
  (hd:pderiv 3 F∉Ideal.span {H})(ha:Accessible (Ideal.span {H}))
  (hk:∀x∈S,Exact (y x) F (k x)∧0<k x∧k x≤F.totalDegree)
  (he:∀x∈S,Exact (y x) H (e x)∧0<e x∧e x≤k x):
  gjI.gj7 F H (fun j=>extract (D^(j+1)) (hs.aDZ j)) 144500 144500≤μ:=by
 obtain⟨p,lo,hi,n,x,z,ho,hx,hz',hadd,hl,hu,hn₀,hn,hμ⟩:=h
 obtain⟨ℓ,B,hg,hc'⟩:=hc _ _ _ _ (giC.ticket ho)
 obtain⟨hpos,hf,hr,hh,hm,hv⟩:=giC.sound ho hg hx hz' hadd hl hu hn₀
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
 have ht:gjI.git B H F H.totalDegree (idx H) ℓ U y e k p.f p.rate:=
  ⟨hcap.model hg.toRoom,ha,hd,hg.pos,hf,hr,hscene,
   fun x hx=>(hk x (hU hx)).1,fun x hx=>(hk x (hU hx)).2.1⟩
 exact(ht.gj5 hs le_rfl ((hU.trans hS).trans hT) hD
  (fun x hx=>hz x (hU hx)) hF hm hpos hlo hhi hb
  (fun x hx=>(hk x (hU hx)).2.2) hh hv).le.trans hμ
theorem gj6.plain[Infinite E]
  (h:gj6 wide H.totalDegree (idx H) F.totalDegree (idx F)
   0 0 (giy S e k) μ)
  (hc:dGQ H T y wide)
  (hs:aCO T₀ y 144500 63000 144500 P adI.Entry.aES)
  (hT:T⊆T₀)(hS:S⊆T)(hF:F≠0)(hp:Prime H)(hb:0<F.totalDegree)
  (hd:pderiv 3 F∉Ideal.span {H})(ha:Accessible (Ideal.span {H}))
  (hk:∀x∈S,Exact (y x) F (k x)∧0<k x∧k x≤F.totalDegree)
  (he:∀x∈S,Exact (y x) H (e x)∧0<e x∧e x≤k x):
  gjI.gj7 F H hs.aDZ 144500 144500≤μ:=by
 have h₁:idx (1:Poly E)=0:=
  Nat.eq_zero_of_le_zero (agS.mpr abo.one)
 have hx:gj6 wide H.totalDegree (idx H) F.totalDegree (idx F)
   (1:Poly E).totalDegree (idx (1:Poly E)) (giy S e k) μ:=by
  rwa[h₁,totalDegree_one]
 have hp':=hx.project hc hs hT hS hF one_ne_zero hp hb (fun _ _=>by simp) hd ha hk he
 simpa only[one_pow,aDk] using hp'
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
def gxi(wide:Bool)(I:Finset (Poly E))(m:Poly E→ℚ):Prop:=
 let F:= ∏H∈I,H
 ∃μ:Poly E→ℚ,
  (dLX 144500 63000 F.totalDegree (idx F) 0 0 0:ℚ) + ∑H∈I,μ H≤gjs ∧
  ∀H∈I,gj6 wide H.totalDegree (idx H) F.totalDegree (idx F) 0 0 (m H) (μ H)
theorem aCO.gxg[Infinite E]
  (hs:aCO T₀ y 144500 63000 144500 P adI.Entry.aES)
  (hT:T⊆T₀)(hu:U⊆T)(hI:gjW I)
  (ha:∀H∈I,dGQ H T y wide)
  (hv:∀x∈U,eval (y x) (∏H∈I,H)=0)
  (pay:∀m:Poly E→ℚ,gjX I U y m→ gxi wide I m):False:=by
 let F:= ∏H∈I,H
 have h₁:∀H∈I,H≠0:=fun H hH=>(hI.prime H hH).ne_zero
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 obtain⟨k,e,V,hm,hk,he⟩:=hI.orders hv
 obtain⟨μ,hpay,hμ⟩:=pay _ hm
 have dGy (H) (hH:H∈I):gjI.gj7 F H hs.aDZ 144500 144500≤μ H:=by
  obtain⟨hsub,hord⟩:=he H hH
  exact(hμ H hH).plain (ha H hH) hs hT (hsub.trans hu) hF (hI.prime H hH)
   hI.degree (gj1 hI.prime hI.pair hI.agt hH) (hI.aeX H hH)
   (fun x hx=>hk x (hsub hx)) hord
 have hr:=hs.gj2 h₁ hI.pair hI.degree
 rw[gj4 hI.degree hI.index] at hpay
 exact gjI.amB.not_ge (hr.trans ((add_le_add le_rfl (sum_le_sum dGy)).trans hpay))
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
def giE(wide:Bool)(b u β ι r w:ℕ)(m μ:ℚ):Prop:=
 ∃(n s v f R:ℕ) (ε:ℚ),
  (n:ℚ)≤ m∧dNg b u s v f R wide ∧
  ∀(B:Box Coord) (l:ℕ),gjP v B b u l s →
  0<n∧0<(f:ℚ)∧0<(R:ℚ)∧0<aD7 B l b u ∧
  gis B b u l 144500 63000 (n+1) f R (charge B l b u β ι) ε ∧
  gjI.Valid (aD7 B l b u) (charge B l b u β ι)
   (charge B l b u r w) (charge B l b u (144500+3) (63000+3)+ε)
   (density f n) (144500/(r+β)+1) β 0 (charge B l b u β ι) μ
theorem giE.project[Infinite E]
  (h:giE wide H.totalDegree (idx H) F.totalDegree (idx F)
   D.totalDegree (idx D) (giy S e k) μ)
  (hc:dGQ H T y wide)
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
theorem giE.plain[Infinite E]
  (h:giE wide H.totalDegree (idx H) F.totalDegree (idx F)
   0 0 (giy S e k) μ)
  (hc:dGQ H T y wide)
  (hs:aCO T₀ y 144500 63000 144500 P adI.Entry.aES)
  (hT:T⊆T₀)(hS:S⊆T)(hF:F≠0)(hp:Prime H)(hb:0<F.totalDegree)
  (hd:pderiv 3 F∉Ideal.span {H})(ha:Accessible (Ideal.span {H}))
  (hk:∀x∈S,Exact (y x) F (k x)∧0<k x∧k x≤F.totalDegree)
  (he:∀x∈S,Exact (y x) H (e x)∧0<e x∧e x≤k x):
  gjI.gj7 F H hs.aDZ 144500 144500≤μ:=by
 have h₁:idx (1:Poly E)=0:=
  Nat.eq_zero_of_le_zero (agS.mpr abo.one)
 have hx:giE wide H.totalDegree (idx H) F.totalDegree (idx F)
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
def gj0(wide:Bool)(I:Finset (Poly E))(m:Poly E→ℚ):Prop:=
 let F:= ∏H∈I,H
 ∃μ:Poly E→ℚ,
  (dLX 144500 63000 F.totalDegree (idx F) 0 0 0:ℚ) + ∑H∈I,μ H≤gjs ∧
  ∀H∈I,giE wide H.totalDegree (idx H) F.totalDegree (idx F) 0 0 (m H) (μ H)
theorem aCO.gjY[Infinite E]
  (hs:aCO T₀ y 144500 63000 144500 P adI.Entry.aES)
  (hT:T⊆T₀)(hu:U⊆T)(hI:gjW I)
  (ha:∀H∈I,dGQ H T y wide)
  (hv:∀x∈U,eval (y x) (∏H∈I,H)=0)
  (pay:∀m:Poly E→ℚ,gjX I U y m→ gj0 wide I m):False:=by
 let F:= ∏H∈I,H
 have h₁:∀H∈I,H≠0:=fun H hH=>(hI.prime H hH).ne_zero
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 obtain⟨k,e,V,hm,hk,he⟩:=hI.orders hv
 obtain⟨μ,hpay,hμ⟩:=pay _ hm
 have dGy (H) (hH:H∈I):gjI.gj7 F H hs.aDZ 144500 144500≤μ H:=by
  obtain⟨hsub,hord⟩:=he H hH
  exact(hμ H hH).plain (ha H hH) hs hT (hsub.trans hu) hF (hI.prime H hH)
   hI.degree (gj1 hI.prime hI.pair hI.agt hH) (hI.aeX H hH)
   (fun x hx=>hk x (hsub hx)) hord
 have hr:=hs.gj2 h₁ hI.pair hI.degree
 rw[gj4 hI.degree hI.index] at hpay
 exact gjI.amB.not_ge (hr.trans ((add_le_add le_rfl (sum_le_sum dGy)).trans hpay))
def gj9(wide:Bool)(L I:Finset (Poly E))
  (p m:Poly E→ℚ):Prop:=
 let D:= ∏H∈L,H
 let F:= ∏H∈I,H
 ∃μ ν:Poly E→ℚ,
  (dLX 144500 63000 F.totalDegree (idx F) D.totalDegree (idx D) 0:ℚ) +
    (∑H∈I,ν H) + ∑H∈L,μ H≤gjs ∧
  (∀H∈L,giE wide H.totalDegree (idx H) D.totalDegree (idx D) 0 0 (p H) (μ H)) ∧
  (∀H∈I,giE wide H.totalDegree (idx H) F.totalDegree (idx F) D.totalDegree (idx D) (m H) (ν H))
theorem aCO.gjZ[Infinite E]
  (hs:aCO T₀ y 144500 63000 144500 P adI.Entry.aES)
  (hT:T⊆T₀)(hu:U⊆T)(ht:S⊆T)
  (hL:gjW L)(hI:gjW I)
  (ha:∀H∈I,dGQ H T y wide)(hc:∀H∈L,dGQ H T y wide)
  (hU:∀x∈U,eval (y x) (∏H∈L,H)=0)
  (hS:∀x∈S,eval (y x) (∏H∈I,H)=0)
  (hd:∀x∈S,eval (y x) (∏H∈L,H)≠0)
  (pay:∀p m:Poly E→ℚ,gjX L U y p→ gjX I S y m →
   gj9 wide L I p m):False:=by
 let F:= ∏H∈I,H
 let D:= ∏H∈L,H
 have h₁:∀H∈I,H≠0:=fun H hH=>(hI.prime H hH).ne_zero
 have h₂:∀H∈L,H≠0:=fun H hH=>(hL.prime H hH).ne_zero
 have hF:F≠0:=prod_ne_zero_iff.mpr h₁
 have hD:D≠0:=prod_ne_zero_iff.mpr h₂
 obtain⟨kl,el,Sl,hl,hkl,hel⟩:=hL.orders hU
 obtain⟨ki,ei,Si,hi,hki,hei⟩:=hI.orders hS
 obtain⟨μ,ν,hpay,hμ,hν⟩:=pay _ _ hl hi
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
end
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
variable{E J:Type} [Field E]{H F D:Poly E}
 {T T₀ S:Finset J}{y:J→ Coord→E}{e k:J→ℕ}
 {P:ℕ→ Poly E→ Prop}{b u β ι r w n lo hi:ℕ}
 {wide:Bool}{m μ:ℚ}{p:giC}
def gWB(b u s v f R:ℕ)(wide see:Bool):Prop:=
 dNg b u s v f R wide∨(see=true∧gw0 b u s v f R)
instance (s v f R:ℕ) (see:Bool):Decidable (gWB b u s v f R wide see):=by
 unfold gWB;infer_instance
def gjr(wide see:Bool)(b u β ι r w:ℕ)(m μ:ℚ):Prop:=
 ∃(n s v f R:ℕ) (ε:ℚ),
  (n:ℚ)≤ m∧gWB b u s v f R wide see ∧
  ∀(B:Box Coord) (l:ℕ),gjP v B b u l s →
  0<n∧0<(f:ℚ)∧0<(R:ℚ)∧0<aD7 B l b u ∧
  gis B b u l 144500 63000 (n+1) f R (charge B l b u β ι) ε ∧
  gjI.Valid (aD7 B l b u) (charge B l b u β ι)
   (charge B l b u r w) (charge B l b u (144500+3) (63000+3)+ε)
   (density f n) (144500/(r+β)+1) β 0 (charge B l b u β ι) μ
theorem giE.witness(h:giE wide b u β ι r w m μ)(see:Bool):
  gjr wide see b u β ι r w m μ:=by
 obtain⟨n,s,v,f,R,ε,hn,ht,hp⟩:=h
 exact⟨n,s,v,f,R,ε,hn,.inl ht,hp⟩
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{h k k' c z d κ κ' σ t:ℚ}{N m N' m':ℕ}
theorem gjH.weaken(hc:gjH h k c z d N m κ σ t)(hk:k≤k')
  (ha:κ'≤κ)(hN:N'≤N)(hm:m'≤ m):
  gjH h k' c z d N' m' κ' σ t:=by
 obtain⟨a,hb,ha'⟩:=hc.bound
 refine⟨hc.pos,hc.fee,a,⟨hb.1,?_⟩,?_⟩
 · intro e he hm'
   refine le_trans ?_ (hb.2 e he (hm'.trans hm))
   unfold gjI.gjJ
   refine div_le_div_of_nonneg_right ?_ gjI.gjK.le
   unfold aav
   refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hN) ?_)
   · refine sum_le_sum fun i hi=> ?_
     unfold row
     refine sum_le_sum fun j hj=> ?_
     unfold cell aDU
     exact div_le_div_of_nonneg_right
      (aC9 (sub_le_sub (sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _))) le_rfl) le_rfl)) (by positivity)
   · intro i hi hni
     exact sum_nonneg fun j hj=>aCV _ _ _ _ _ _ _ _
 · exact lt_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ha (nonneg_of_mul_nonneg_right hb.1 hc.fee))) ha'
theorem giD{a n b:ℕ}(hl:a≤n)(hu:n≤b):
  ∃x y:ℚ,0≤x∧0≤y∧x+y=1∧(n:ℚ)=x*a+y*b:=by
 rcases (hl.trans hu).eq_or_lt with h|h
 · have:n=a:=by omega
   exact⟨1,0,by norm_num,by norm_num,by norm_num,by simp[this]⟩
 have hp:0<(b:ℚ)-a:=sub_pos.mpr (by exact_mod_cast h)
 refine⟨((b:ℚ)-n)/(b-a),((n:ℚ)-a)/(b-a),
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast hu)) hp.le,
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast hl)) hp.le,?_,?_⟩
 · rw[←add_div,show(b:ℚ)-n+(n-a)=b-a by ring,div_self hp.ne']
 · field_simp
  <;>ring
structure giA where
 b0:ℕ
 u0:ℕ
 b1:ℕ
 u1:ℕ
def giA.has(E:giA)(b u:ℕ):Prop:=
 E.b0≤b∧b≤E.b1∧E.u0≤u∧u≤E.u1
theorem gjT.asC{v b u s a w b' u' a' w':ℕ}(h:33*v≤ s)
  (hb:b≤b')(hu:u≤u')(ha:a≤a')(hw:w≤w'):
  gjT v b u s a w≤gjT v b' u' s a' w':=by
 have aux (B U A W:ℕ):gjT v B U s A W =
   v*(120*(v:ℚ)*(U*(A:ℚ)+W*(B:ℚ))+(12*s-220*(v:ℚ))*U*W):=by
  unfold gjT
  dsimp only
  ring
 have hh:(0:ℚ)≤12*s-220*(v:ℚ):=by
  have hl:(33:ℚ)*v≤ s:=by exact_mod_cast h
  linarith only[hl,Nat.cast_nonneg (α:=ℚ) v]
 rw[aux,aux]
 gcongr
theorem gjO.asC{v b u s a w b' u' a' w':ℕ}(h:33*v≤ s)
  (hb:b≤b')(hu:u≤u')(ha:a≤a')(hw:w≤w'):
  gjO v b u s a w≤gjO v b' u' s a' w':=by
 apply(Nat.cast_le (α:=ℚ)).mp
 rw[gjS h,gjS h]
 exact gjT.asC h hb hu ha hw
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aaq
open aeP
variable{h k κ z d f n μ t:ℕ}
def gUM(h k κ z d f n μ t:ℕ):Prop:=
 let a:=gjL h k 0 z d f n
 0<h∧0<k∧0<d∧0<f∧a+2+κ*t≤μ ∧
  aR9 a (aR7 h z k n) (d*t/f) d d
instance:Decidable (gUM h k κ z d f n μ t):=by
 unfold gUM;dsimp only;infer_instance
theorem gUM.sound(h₀:gUM h k κ z d f n μ t)(m:ℕ):
  gjH h k 0 z ((d:ℚ)/f) n m κ μ t:=by
 obtain⟨hh,hk,hd,hf,ha,hp⟩:=h₀
 let a:=gjL h k 0 z d f n
 have hc:gjM h k 0 z d f n (a+2+k*t) t:=
  ⟨hh,hk,hd,hf,le_rfl,by simpa using hp⟩
 have he:=hc.sound m
 rw[Nat.cast_zero,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he
 obtain⟨b,hb,hb'⟩:=he.bound
 have h:(a:ℚ)+2+κ*t≤μ:=by exact_mod_cast ha
 exact⟨he.pos,he.fee,b,hb,by linarith only[hb',h]⟩
namespace giC
variable{p:giC}{V E:giA}{b u b' u' b'' u'' lo hi:ℕ}
 {x y σ:ℚ}{wide:Bool}
def gSc(p:giC)(V:giA)(b u n:ℕ)(σ:ℚ):Prop:=
 gjH (gTX p.v b u p.s) (gjT p.v b u p.s V.b0 V.u0) 0
  (gjT p.v b u p.s 144503 63003+p.eps) (density p.f n)
  (144500/V.b0+1) V.b1 (gjT p.v b u p.s V.b1 V.u1) σ p.slope
theorem gSc.mix(h₁:p.gSc V b' u' n σ)(h₂:p.gSc V b'' u'' n σ)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (hb:(b:ℚ)=x*b'+y*b'')(hu:(u:ℚ)=x*u'+y*u''):p.gSc V b u n σ:=by
 have aux (a:ℚ):a=x*a+y*a:=by rw[←add_mul,hs,one_mul]
 have lin (a w:ℕ):gjT p.v b u p.s a w =
   x*gjT p.v b' u' p.s a w+y*gjT p.v b'' u'' p.s a w:=by
  unfold gjT
  dsimp only
  rw[hb,hu]
  ring
 unfold gSc at *
 refine h₁.mix h₂ hx hy hs ?_ (lin _ _) (aux _) ?_ (aux _) (lin _ _) (aux _).ge
 · unfold gTX
   dsimp only
   rw[hb,hu]
   ring
 · rw[lin]
   linarith only[aux (p.eps:ℚ)]
theorem gSc.convex(h:E.has b u)
  (h₁:p.gSc V E.b0 E.u0 n σ)(h₂:p.gSc V E.b0 E.u1 n σ)
  (h₃:p.gSc V E.b1 E.u0 n σ)(h₄:p.gSc V E.b1 E.u1 n σ):
  p.gSc V b u n σ:=by
 obtain⟨x,y,hx,hy,hs,hb⟩:=giD h.1 h.2.1
 obtain⟨z,w,hz,hw,ht,hu⟩:=giD h.2.2.1 h.2.2.2
 have aux (a:ℚ):a=z*a+w*a:=by rw[←add_mul,ht,one_mul]
 exact(h₁.mix h₂ hz hw ht (aux _) hu).mix
  (h₃.mix h₄ hz hw ht (aux _) hu) hx hy hs hb (by rw[←add_mul,hs,one_mul])
def gUI(p:giC)(V:giA)(b u lo hi:ℕ):Prop:=
 let h:=gjN p.v b u p.s
 let k:=gjO p.v b u p.s V.b0 V.u0
 let κ:=gjO p.v b u p.s V.b1 V.u1
 let z:=gjO p.v b u p.s 144503 63003+p.eps
 let j:=144500/V.b0+1
 gUM h k κ z (720*lo) p.f j p.left p.slope ∧
  gUM h k κ z (720*hi) p.f j p.right p.slope
instance:Decidable (p.gUI V b u lo hi):=by
 unfold gUI;dsimp only;infer_instance
theorem gUI.sound(h:p.gUI V b u lo hi)(hs:33*p.v≤p.s)
  (hx:0≤x)(hy:0≤y)(hs':x+y=1)
  (hn:(n:ℚ)=x*lo+y*hi):p.gSc V b u n (x*p.left+y*p.right):=by
 obtain⟨hl,hr⟩:=h
 have f:=hl.sound V.b1
 have g:=hr.sound V.b1
 rw[Nat.cast_add,gjR hs,gjS hs,gjS hs,gjS hs] at f g
 refine f.segment g hx hy hs' ?_ le_rfl
 unfold density
 push_cast
 rw[hn]
 ring
def f9I(p:giC)(wide:Bool)(E V:giA)(lo hi:ℕ):Prop:=
 let k:=gjO p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=gjO p.v E.b1 E.u1 p.s 144503 63003
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 (gw1 p.s p.v p.f p.rate wide∨gw0 E.b1 E.u1 p.s p.v p.f p.rate ∨
  (p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
   (p.f=118023^2∨E.b1≤251∧p.f=7766500000))) ∧
 0<lo∧0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.eps ∧
  p.rate*y*a*min (6*(720*(hi+1))+3*k*p.f) (12*(720*(hi+1))+k*p.f)
   ≤ p.eps^2*p.f*(q*6*p.f) ∧
  p.gUI V E.b0 E.u0 lo hi∧p.gUI V E.b0 E.u1 lo hi ∧
  p.gUI V E.b1 E.u0 lo hi∧p.gUI V E.b1 E.u1 lo hi
instance:Decidable (p.f9I wide E V lo hi):=by
 unfold f9I;dsimp only;infer_instance
theorem f9I.ticket(h:p.f9I wide E V lo hi)(he:E.has b u)
  (hp:dLX 540 235 b u 0 0 0≤187475410):
  dNg b u p.s p.v p.f p.rate wide:=by
 obtain⟨_,hb,_,hu⟩:=he
 rcases h.1 with hw|hc|⟨hr,hb',hu',hf⟩
 · exact .inr ⟨hp,.inl hw⟩
 · obtain⟨hr,hg,he,hb',hu',hB⟩:=hc
   exact .inr ⟨hp,.inr ⟨hr,hb.trans hg,he,by omega,by omega,hB⟩⟩
 · refine .inl ⟨hr,by omega,h.2.2.2.1,by omega,?_⟩
   exact hf.imp_right fun g=>⟨hb.trans g.1,g.2,.inr hp⟩
end giC
end aaa.aaq
end
end
section
noncomputable section
namespace aaa.aaq.giC
open aeP
variable{b u β ι lo hi n l:ℕ}{p:giC}{wide:Bool}{E V:giA}
theorem f9I.sound(h:p.f9I wide E V lo hi)(he:E.has b u)(hv':V.has β ι)
  (hmin:0<V.b0)(hp:dLX 540 235 b u 0 0 0≤187475410)
  {x y m:ℚ}(hx:0≤x)(hy:0≤y)(hs₀:x+y=1)
  (hl:lo≤n)(hu:n≤hi)(hn₀:(n:ℚ)=x*lo+y*hi)
  (hnm:(n:ℚ)≤ m):
  giE wide b u β ι 0 0 m (x*p.left+y*p.right):=by
 refine⟨n,p.s,p.v,p.f,p.rate,p.eps,hnm,h.ticket he hp,?_⟩
 intro B l hg
 obtain⟨_,hn,hv,hs,hf,hr,her,hm,h₁,h₂,h₃,h₄⟩:=h
 have h₀:=gSc.convex he (h₁.sound hs hx hy hs₀ hn₀) (h₂.sound hs hx hy hs₀ hn₀)
  (h₃.sound hs hx hy hs₀ hn₀) (h₄.sound hs hx hy hs₀ hn₀)
 unfold gSc at h₀
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/β≤144500/V.b0:=Nat.div_le_div_left hb hmin
 have hc:=h₀.weaken (gjT.asC hs le_rfl le_rfl hb hw)
  (gjT.asC hs le_rfl le_rfl hb' hw') (Nat.succ_le_succ hd) hb'
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ht:0≤(a:ℚ)/q:=by positivity
 refine⟨hn.trans_le hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq]
   exact h₀.pos
 · refine⟨Nat.cast_pos.mpr her,(a:ℚ)/q,ht,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (aRS hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact aSs hq h₂
   rw[hg.aDD,hg.aDD,←gjS hs,←gjS hs]
   apply gjQ hf hq
   have hg₁:=gjO.asC hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=gjO.asC hs he.2.1 he.2.2.2 hb' hw'
   refine le_trans ?_ hm
   change p.rate*gjO p.v b u p.s 144503 63003*a*_≤_
   gcongr
 have hzero:gjT p.v b u p.s 0 0=0:=by simp[gjT]
 rw[hg.volume_eq,hg.aDD,hg.aDD,hg.aDD,hzero,Nat.zero_add]
 intro J
 exact hc.valid
end aaa.aaq.giC
end
end
section
noncomputable section
namespace aaa.aeP
open aaq
variable{E G V:giA}{a b c u v r β ι n n' lo hi z:ℕ}{wide:Bool}{x y m m':ℚ}
def gw4(a:ℕ):giC:=
 ⟨a%32768,(a >>> 15)%512,(a >>> 24)%17179869184,
  if (a >>> 58)%2=0 then 118023 else 354069,
  (a >>> 59)%70368744177664,(a >>> 105)%1125899906842624,
  (a >>> 155)%1180591620717411303424,(a >>> 225)%1180591620717411303424⟩
def giK(a:ℕ)(E V:giA)(lo hi:ℕ):Prop:=
 (gw4 a).f9I false E V lo hi ∧
  (if a >>> 295=0 then (gw4 a).rate=118023
   else (gw4 (a >>> 295)).f9I true E V lo hi)
instance:Decidable (giK a E V lo hi):=by
 unfold giK;infer_instance
def giL(a:ℕ):=max (gw4 a).left (gw4 (a >>> 295)).left
def giM(a:ℕ):=max (gw4 a).right (gw4 (a >>> 295)).right
theorem giK.select(h:giK a E V lo hi)(wide:Bool):
  ∃p:giC,p.f9I wide E V lo hi∧p.left≤giL a ∧
   p.right≤giM a:=by
 obtain⟨h,g⟩:=h
 cases wide
 · exact⟨_,h,le_max_left _ _,le_max_left _ _⟩
 split at g
 · refine⟨gw4 a,?_,le_max_left _ _,le_max_left _ _⟩
   refine⟨?_,h.2⟩
   rcases h.1 with hf|hn
   · have:=hf.1
     omega
   exact .inr hn
 exact⟨_,g,le_max_right _ _,le_max_right _ _⟩
def giV(wide:Bool)(b u c v:ℕ)(m m':ℚ):Prop:=
 ∃μ μ':ℚ,(dLX 144500 63000 (b+c) (u+v) 0 0 0:ℚ)+μ+μ'≤gjs ∧
  giE wide b u (b+c) (u+v) 0 0 m μ ∧
  giE wide c v (b+c) (u+v) 0 0 m' μ'
theorem giV.swap(h:giV wide b u c v m m'):
  giV wide c v b u m' m:=by
 unfold giV at *
 rw[Nat.add_comm c b,Nat.add_comm v u]
 obtain⟨μ,μ',h,f,g⟩:=h
 exact⟨μ',μ,by rwa[add_right_comm],g,f⟩
def giU(a r:ℕ)(E G V:giA)(lo hi z:ℕ):Prop:=
 let o:=dLX 144500 63000 V.b0 V.u0 0 0 0
 giK a E V lo hi∧giK r G V (z-hi) (z-lo) ∧
  o+giL a+giM r≤gjs ∧
  o+giM a+giL r≤gjs
instance:Decidable (giU a r E G V lo hi z):=by
 unfold giU;dsimp only;infer_instance
theorem giU.sound(h:giU a r E G V lo hi z)
  (hE:E.has b u)(hG:G.has c v)(hV:V.has (b+c) (u+v))
  (hb₀:0<V.b0)(hu₀:0<V.u0)
  (hp:dLX 540 235 b u 0 0 0≤187475410)
  (hp':dLX 540 235 c v 0 0 0≤187475410)
  (hl:lo≤n)(hh:n≤hi)(hz:hi≤z)
  (hn:(n:ℚ)≤ m)(hn':(↑(z-n):ℚ)≤ m')(wide:Bool):
  giV wide b u c v m m':=by
 obtain⟨h₀,h₁,h₂,h₃⟩:=h
 obtain⟨p,hp₀,hp₁,hp₂⟩:=h₀.select wide
 obtain⟨q,hq₀,hq₁,hq₂⟩:=h₁.select wide
 obtain⟨x,y,hx,hy,hxy,he⟩:=giD hl hh
 have he':(↑(z-n):ℚ)=y*↑(z-hi)+x*↑(z-lo):=by
  rw[Nat.cast_sub (hh.trans hz),Nat.cast_sub hz,Nat.cast_sub (hl.trans (hh.trans hz))]
  linarith only[he,congrArg (fun a=>a*(z:ℚ)) hxy]
 refine⟨_,_,?_,hp₀.sound hE hV hb₀ hp hx hy hxy hl hh he hn,
  hq₀.sound hG hV hb₀ hp' hy hx (by rwa[add_comm]) (by omega) (by omega) he' hn'⟩
 have ho:dLX 144500 63000 (b+c) (u+v) 0 0 0 ≤
   dLX 144500 63000 V.b0 V.u0 0 0 0:=by
  rw[gj4 (hb₀.trans_le hV.1) (hu₀.trans_le hV.2.2.1),gj4 hb₀ hu₀]
  exact gw3 _ _ _ _ _ _ hV.1 hV.2.2.1
 let o:=dLX 144500 63000 (b+c) (u+v) 0 0 0
 have h₄:(o:ℚ)+p.left+q.right≤gjs:=by
  exact_mod_cast (Nat.add_le_add (Nat.add_le_add ho hp₁) hq₂).trans h₂
 have h₅:(o:ℚ)+p.right+q.left≤gjs:=by
  exact_mod_cast (Nat.add_le_add (Nat.add_le_add ho hp₂) hq₁).trans h₃
 change (o:ℚ)+_+_≤_
 linarith only[mul_le_mul_of_nonneg_left h₄ hx,mul_le_mul_of_nonneg_left h₅ hy,
  congrArg (fun a:ℚ=>a*o) hxy,congrArg (fun a:ℚ=>a*gjs) hxy]
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open aaq
def giF:=1000000000000
def gjk(x y d:ℕ):ℕ:=
 let c:=335-x
 let t:=min (145-y) (min (3*c) (c+81-d))
 264939-min (114*c+979*t+(if 300≤c then 630 else 0)) (20*c+1400*t)
theorem gjk.mono{b u d b' u' d':ℕ}(hb:b≤b')(hu:u≤u')(hd:d≤d'):
  gjk b u d≤gjk b' u' d':=by
 unfold gjk
 dsimp only
 apply Nat.sub_le_sub_left
 have h₁:(if 300≤335-b' then 630 else 0)≤(if 300≤335-b then 630 else 0):=by
  split_ifs<;>omega
 apply min_le_min
 · apply Nat.add_le_add _ h₁
   gcongr<;>omega
 gcongr<;>omega
theorem gjk.min(b u d:ℕ):2≤gjk b u d:=by
 unfold gjk
 dsimp only
 omega
structure giP(b u c v:ℕ) (m m':ℚ):Prop where
 us:3≤u
 vs:3≤v
 ux:u≤3*b
 vx:v≤3*c
 sorted:u≤v
 hB:b+c≤335
 hU:u+v≤145
 hD:u-b+(v-c)≤81
 left:dLY b u
 right:dLY c v
 mass:((giF*gjk (b+c) (u+v) (u-b+(v-c)):ℕ):ℚ)≤ m+m'
 low:(giF:ℚ)≤ m
 low':(giF:ℚ)≤ m'
 cap:m≤((giF*giI b u:ℕ):ℚ)
 cap':m'≤((giF*giI c v:ℕ):ℚ)
structure giQ where
 e:giA
 g:giA
def giQ.has(h:giQ)(b u c v:ℕ):Prop:=h.e.has b u∧h.g.has c v
def giQ.total(h:giQ):giA:=
 ⟨h.e.b0+h.g.b0,h.e.u0+h.g.u0,min 335 (h.e.b1+h.g.b1),min 145 (h.e.u1+h.g.u1)⟩
def giQ.agd(h:giQ):=h.e.u0-h.e.b1+(h.g.u0-h.g.b1)
def giQ.count(h:giQ):=gjk h.total.b0 h.total.u0 h.agd
def giA.trim(e:giA):giA:=
 ⟨max (max e.b0 ((e.u0+2)/3)) (max (e.u0-81) ((4939-118*e.u1+34)/35)),
  max e.u0 ((4939-35*e.b1+117)/118),e.b1,
  min e.u1 (min (3*e.b1) (e.b1+81))⟩
def giQ.gw8(h:giQ):giQ:=
 let e:=h.e
 let g:=h.g
 ⟨giA.trim ⟨e.b0,e.u0,min e.b1 (335-g.b0),min e.u1 (min g.u1 (145-g.u0))⟩,
  giA.trim ⟨g.b0,max g.u0 e.u0,min g.b1 (335-e.b0),min g.u1 (145-e.u0)⟩⟩
def giQ.anE(h:giQ):=h.gw8.gw8
variable{b u c v:ℕ}{m m':ℚ}{I:giQ}{E:giA}
theorem giA.has.trim(he:E.has b u)(hu:3≤u)(hw:u≤3*b)
  (hd:u-b≤81)(hp:dLY b u):E.trim.has b u:=by
 have ht:=hp.line hu hw
 unfold giA.has at he ⊢;unfold giA.trim
 dsimp only
 refine⟨?_,he.2.1,?_,?_⟩<;>omega
theorem giQ.has.gw8(he:I.has b u c v)(hd:giP b u c v m m'):
  I.gw8.has b u c v:=by
 have h₁:=hd.hB
 have h₂:=hd.hU
 have h₃:=hd.hD
 have h₄:=hd.sorted
 unfold giQ.has giA.has at he
 refine⟨giA.has.trim ?_ hd.us hd.ux (by omega) hd.left,
     giA.has.trim ?_ hd.vs hd.vx (by omega) hd.right⟩ <;>
  unfold giA.has<;>dsimp only<;>omega
theorem giQ.has.anE(he:I.has b u c v)(hd:giP b u c v m m'):
  I.anE.has b u c v:=(he.gw8 hd).gw8 hd
theorem giQ.has.total(he:I.has b u c v)(hd:giP b u c v m m'):
  I.total.has (b+c) (u+v):=by
 have h₁:=hd.hB
 have h₂:=hd.hU
 unfold giQ.has giA.has at he
 unfold giA.has giQ.total
 dsimp only
 omega
theorem dLY.upper(hp:dLY b u)(hu:3≤u)(hw:u≤3*b):
  dLX 540 235 b u 0 0 0≤187475410:=by
 by_contra! h
 exact hp.failed (by omega) (by omega) h
theorem giP.root(hd:giP b u c v m m'):
  giQ.has ⟨⟨1,3,335,72⟩,⟨1,3,335,142⟩⟩ b u c v:=by
 rcases hd with ⟨a,h,w,g,j,k,l,_⟩
 unfold giQ.has giA.has
 dsimp only
 omega
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open aaq
variable{b u c v n p q:ℕ}{m m':ℚ}{I:giQ}
theorem hC7(hN:3≤n)(hl:(giF:ℚ)≤ m)
  (hr:(giF:ℚ)≤ m')
  (hm:((giF*n:ℕ):ℚ)≤ m+m')
  (hp:m≤((giF*p:ℕ):ℚ))(hq:m'≤((giF*q:ℕ):ℚ)):
  ∃r:ℕ,giF*max 1 (n-max 2 q)≤r ∧
   r≤giF*min (n-2) p∧(r:ℚ)≤ m ∧
   (↑(giF*(n-1)-r):ℚ)≤ m':=by
 have hl':0≤ m:=(Nat.cast_nonneg giF).trans hl
 have hv:=Nat.floor_le hl'
 have hw:=Nat.lt_floor_add_one m
 have ht:giF≤ ⌊m⌋₊ := (Nat.le_floor hl)
 have hs:giF*n≤ ⌊m⌋₊+giF*q:=by
  by_contra! h
  have h₁:((⌊m⌋₊:ℕ):ℚ)+1+((giF*q:ℕ):ℚ)≤((giF*n:ℕ):ℚ):=by
   exact_mod_cast (show ⌊m⌋₊+1+giF*q≤giF*n by omega)
  linarith only[h₁,hw,hm,hq]
 have ht': ⌊m⌋₊ ≤ giF*p:=Nat.cast_le (α:=ℚ) |>.mp (hv.trans hp)
 have hq':1≤q:=by
  have:=Nat.cast_le (α:=ℚ) |>.mp (hr.trans hq)
  unfold giF at this
  omega
 have hp':1≤p:=by
  unfold giF at ht ht'
  omega
 refine⟨min ⌊m⌋₊ (giF*(n-2)),?_,?_,?_,?_⟩
 · unfold giF at ht ht' hs ⊢
   omega
 · unfold giF at ht' ⊢
   omega
 · exact le_trans (Nat.cast_le.mpr (min_le_left _ _)) hv
 · rw[Nat.cast_sub (by unfold giF;omega)]
   rcases le_total ⌊m⌋₊ (giF*(n-2)) with hl₁|hl₂
   · rw[min_eq_left hl₁]
     have he:((giF*(n-1):ℕ):ℚ)+giF=((giF*n:ℕ):ℚ):=by
      exact_mod_cast (show giF*(n-1)+giF=giF*n by
       unfold giF;omega)
     have hs₀:(1:ℚ)≤giF:=by norm_num[giF]
     linarith only[he,hs₀,hw,hm]
   rw[min_eq_right hl₂]
   have he:((giF*(n-2):ℕ):ℚ)+giF=((giF*(n-1):ℕ):ℚ):=by
    exact_mod_cast (show giF*(n-2)+giF=giF*(n-1) by
     unfold giF;omega)
   linarith only[he,hr]
def giQ.lid(h:giQ):=giI h.e.b1 h.e.u1
def giQ.cap(h:giQ):=giI h.g.b1 h.g.u1
def giQ.lo(h:giQ):=giF*max 1 (h.count-max 2 h.cap)
def giQ.hi(h:giQ):=giF*min (h.count-2) h.lid
def giQ.aaR(h:giQ):=giF*(h.count-1)
def giQ.akE(h:giQ):Prop:=
 h.e.b0≤h.e.b1∧h.e.u0≤h.e.u1 ∧
 h.g.b0≤h.g.b1∧h.g.u0≤h.g.u1 ∧
 h.total.b0≤335∧h.total.u0≤145∧h.agd≤81 ∧
 0<h.lid∧0<h.cap∧h.count≤h.lid+h.cap
instance:Decidable I.akE:=by unfold giQ.akE;infer_instance
theorem giQ.budget(h:I.has b u c v)(hd:giP b u c v m m'):
  ((giF*I.count:ℕ):ℚ)≤ m+m'∧m≤((giF*I.lid:ℕ):ℚ) ∧
   m'≤((giF*I.cap:ℕ):ℚ):=by
 obtain⟨⟨h₁,h₂,h₃,h₄⟩,⟨h₅,h₆,h₇,h₈⟩⟩:=h
 refine⟨le_trans ?_ hd.mass,
  hd.cap.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (giI.mono h₂ h₄))),
  hd.cap'.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (giI.mono h₆ h₈)))⟩
 apply Nat.cast_le.mpr
 apply Nat.mul_le_mul_left
 exact gjk.mono (Nat.add_le_add h₁ h₅) (Nat.add_le_add h₃ h₇)
  (Nat.add_le_add (tsub_le_tsub h₃ h₂) (tsub_le_tsub h₇ h₆))
theorem giQ.present(h:I.has b u c v)(hd:giP b u c v m m'):I.akE:=by
 obtain⟨hs,hp,hq⟩:=budget h hd
 have h₁:=Nat.cast_le (α:=ℚ) |>.mp (hd.low.trans hp)
 have h₂:=Nat.cast_le (α:=ℚ) |>.mp (hd.low'.trans hq)
 have h₃:giF*I.count≤giF*I.lid+giF*I.cap:=by
  exact_mod_cast (hs.trans (add_le_add hp hq))
 have ht:=h.total hd
 have h₄:=ht.1.trans hd.hB
 have h₅:=ht.2.2.1.trans hd.hU
 unfold giQ.has giA.has at h
 have h₆:=hd.hD
 unfold giF at h₁ h₂ h₃
 refine⟨by omega,by omega,by omega,by omega,h₄,h₅,?_,by omega,by omega,by omega⟩
 unfold agd
 omega
theorem giQ.range(h:I.has b u c v)(hd:giP b u c v m m'):
  ∃r:ℕ,I.lo≤r∧r≤I.hi∧(r:ℚ)≤ m∧(↑(I.aaR-r):ℚ)≤ m':=by
 obtain⟨hs,hp,hq⟩:=budget h hd
 exact hC7 (by unfold count gjk;dsimp only;omega) hd.low hd.low' hs hp hq
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open aaq
variable{b u c v n lo hi z:ℕ}{m m':ℚ}{I:giQ}
def giA.giS(e:giA)(i:Bool)(d:Bool):giA:=
 if i then
  let t:=(e.u0+e.u1)/2
  if d then {e with u0:=t+1} else {e with u1:=t}
 else
  let t:=(e.b0+e.b1)/2
  if d then {e with b0:=t+1} else {e with b1:=t}
theorem giA.has.giS{e:giA}(h:e.has b u)(i:Bool):
  (e.giS i false).has b u∨(e.giS i true).has b u:=by
 cases i<;>simp[giA.has,giA.giS] at h ⊢<;>omega
def giQ.giS(h:giQ)(k:ℕ)(d:Bool):giQ:=
 if k<2 then {h with e:=h.e.giS (decide (k%2=1)) d}
 else {h with g:=h.g.giS (decide (k%2=1)) d}
theorem giQ.has.giS(h:I.has b u c v)(k:ℕ):
  (I.giS k false).has b u c v∨(I.giS k true).has b u c v:=by
 unfold giQ.giS
 by_cases hk:k<2
 · rw[if_pos hk,if_pos hk]
   exact(h.1.giS _).imp (fun a=>⟨a,h.2⟩) (fun a=>⟨a,h.2⟩)
 rw[if_neg hk,if_neg hk]
 exact(h.2.giS _).imp (fun a=>⟨h.1,a⟩) (fun a=>⟨h.1,a⟩)
inductive giR
| one (a r:ℕ)
| more (a r cut:ℕ) (next:giR)
def giR.dLS(h:giQ)(lo hi:ℕ):giR→Bool
 | .one a r=>decide (giU a r h.e h.g h.total lo hi h.aaR)
 | .more a r cut t=>decide (lo≤cut∧cut≤hi) &&
   decide (giU a r h.e h.g h.total lo cut h.aaR) &&
   t.dLS h cut hi
theorem giR.dLS.find{p:giR}(hp:p.dLS I lo hi=true)
  (hl:lo≤n)(hh:n≤hi)(hz:hi≤I.aaR):
  ∃a r l t,giU a r I.e I.g I.total l t I.aaR∧l≤n∧n≤t∧t≤I.aaR:=by
 induction p generalizing lo with
 | one a r=>exact⟨a,r,lo,hi,of_decide_eq_true hp,hl,hh,hz⟩
 | more a r cut t ih=>
  simp only[giR.dLS,Bool.and_eq_true,decide_eq_true_eq] at hp
  rcases le_total n cut with hx|hx
  · exact⟨a,r,lo,cut,hp.1.2,hl,hx,hp.1.1.2.trans hz⟩
  exact ih hp.2 hx
def giT(h:giQ):Prop:=
 ∀{b u c v:ℕ} {m m':ℚ},h.has b u c v→ giP b u c v m m' →
  ∀wide:Bool,giV wide b u c v m m'
theorem giT.giW{p:giR}(hg:0<I.total.b0∧0<I.total.u0)
  (hp:p.dLS I I.lo I.hi=true):giT I:=by
 intro b u c v m m' h hd wide
 obtain⟨n,hl,hh,hn,hn'⟩:=I.range h hd
 have hz:I.hi≤I.aaR:=
  Nat.mul_le_mul_left _ ((min_le_left _ _).trans (by omega))
 obtain⟨a,r,l,t,h₀,hl',hh',hz'⟩:=giR.dLS.find hp hl hh hz
 exact h₀.sound h.1 h.2 (h.total hd) hg.1 hg.2 (hd.left.upper hd.us hd.ux)
  (hd.right.upper hd.vs hd.vx) hl' hh' hz' hn hn' wide
theorem giT.anE(h:giT I.anE):giT I:=
 fun he hd=>h (he.anE hd) hd
theorem giT.cut(k:ℕ)
  (hl:giT (I.anE.giS k false))(hr:giT (I.anE.giS k true)):
  giT I:=by
 intro b u c v m m' h hd
 rcases (h.anE hd).giS k with he|he
 · exact hl he hd
 exact hr he hd
inductive giO
| skip
| fork (k:ℕ) (p q:giO)
| pay (p:giR)
def giO.dLS(h:giQ):giO→Bool
 | .skip=> !decide h.anE.akE
 | .fork k p q=>p.dLS (h.anE.giS k false) && q.dLS (h.anE.giS k true)
 | .pay p=>decide (0<h.anE.total.b0∧0<h.anE.total.u0) &&
   p.dLS h.anE h.anE.lo h.anE.hi
theorem giO.dLS.sound{s:giO}(hs:s.dLS I=true):giT I:=by
 induction s generalizing I with
 | skip=>
  intro b u c v m m' h hd
  have g:=I.anE.present (h.anE hd) hd
  simp[giO.dLS,g] at hs
 | fork k p q ih jh=>
  simp only[giO.dLS,Bool.and_eq_true] at hs
  obtain⟨hl,hr⟩:=hs
  exact giT.cut k (ih hl) (jh hr)
 | pay p=>
  simp only[giO.dLS,Bool.and_eq_true] at hs
  obtain⟨hg,hp⟩:=hs
  exact giT.anE (giT.giW (p:=p) (of_decide_eq_true hg) hp)
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
def gw5(b u:ℕ):=min (114*b+979*u) (20*b+1400*u)
structure gi2(b u:ℕ) (m:ℚ):Prop where
 us:3≤u
 ux:u≤3*b
 bho:dLY b u
 low:((giF*gw5 b u:ℕ):ℚ)≤ m
 cap:m≤((giF*giI b u:ℕ):ℚ)
structure gkD(I:Finset α) (b u:α→ℕ) (m:α→ℚ):Prop where
 card:3≤I.card
 hB: ∑i∈I,b i≤335
 hU: ∑i∈I,u i≤145
 hD: ∑i∈I,(u i-b i)≤81
 items:∀i∈I,gi2 (b i) (u i) (m i)
 mass:((giF*gjk (∑i∈I,b i) (∑i∈I,u i) (∑i∈I,(u i-b i)):ℕ):ℚ)
  ≤ ∑i∈I,m i
theorem gi2.aaS(h:gi2 j g t):13≤j:=h.bho.aaS h.ux
theorem gi2.line(h:gi2 j g t):4939≤35*j+118*g:=h.bho.line h.us h.ux
structure gkE where
 width:ℕ
 bx:ℕ
 uy:ℕ
 sub:ℕ
def gkE.outer:gkE:=⟨335,335,985,27500⟩
def gkE.middle:gkE:=⟨304,199,1020,27000⟩
def gkE.inner:gkE:=⟨264,154,1034,27000⟩
def gkE.hold(Q:gkE)(j g:ℕ):Prop:=
 j≤Q.width→ giI j g+Q.sub≤(114+Q.bx)*j+(979+Q.uy)*g
instance (Q:gkE):Decidable (Q.hold j g):=by unfold gkE.hold;infer_instance
def gWx(j g:ℕ):Prop:=
 13≤j→3≤g→ g≤3*j→ g≤j+81→4939≤35*j+118*g →
 gkE.outer.hold j g∧gkE.middle.hold j g∧gkE.inner.hold j g
instance:Decidable (gWx j g):=by unfold gWx;infer_instance
def gWw(g w:ℕ):Bool:=
 (List.range w).all fun z=>(List.range 336).all fun j=>decide (gWx j (g+z))
theorem gWw.take{w z:ℕ}(h:gWw g w=true)(hj:j≤335)
  (hl:g≤z)(hr:z<g+w):gWx j z:=by
 have hp:=List.all_eq_true.mp h (z-g) (List.mem_range.mpr (by omega))
 have hq:=of_decide_eq_true (List.all_eq_true.mp hp j (List.mem_range.mpr (by omega)))
 rwa[Nat.add_sub_of_le hl] at hq
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
private theorem hfN:gWw 0 10=true :=Kq
private theorem hfO:gWw 10 10=true :=Kq
private theorem hfY:gWw 20 10=true :=Kq
private theorem hf4:gWw 30 10=true :=Kq
private theorem hf5:gWw 40 10=true :=Kq
private theorem hf6:gWw 50 10=true :=Kq
private theorem hf7:gWw 60 10=true :=Kq
private theorem hf8:gWw 70 10=true :=Kq
private theorem hf9:gWw 80 10=true :=Kq
private theorem hgh:gWw 90 10=true :=Kq
private theorem hfS:gWw 100 10=true :=Kq
private theorem hfU:gWw 110 10=true :=Kq
private theorem hfV:gWw 120 10=true :=Kq
private theorem hfW:gWw 130 10=true :=Kq
private theorem hfX:gWw 140 10=true :=Kq
theorem gkG(hj:j≤335)(hg:g≤145):gWx j g:=by
 by_cases e0:g<10
 · exact gWw.take hfN hj (by omega) (by omega)
 by_cases e10:g<20
 · exact gWw.take hfO hj (by omega) (by omega)
 by_cases e20:g<30
 · exact gWw.take hfY hj (by omega) (by omega)
 by_cases e30:g<40
 · exact gWw.take hf4 hj (by omega) (by omega)
 by_cases e40:g<50
 · exact gWw.take hf5 hj (by omega) (by omega)
 by_cases e50:g<60
 · exact gWw.take hf6 hj (by omega) (by omega)
 by_cases e60:g<70
 · exact gWw.take hf7 hj (by omega) (by omega)
 by_cases e70:g<80
 · exact gWw.take hf8 hj (by omega) (by omega)
 by_cases e80:g<90
 · exact gWw.take hf9 hj (by omega) (by omega)
 by_cases e90:g<100
 · exact gWw.take hgh hj (by omega) (by omega)
 by_cases e100:g<110
 · exact gWw.take hfS hj (by omega) (by omega)
 by_cases e110:g<120
 · exact gWw.take hfU hj (by omega) (by omega)
 by_cases e120:g<130
 · exact gWw.take hfV hj (by omega) (by omega)
 by_cases e130:g<140
 · exact gWw.take hfW hj (by omega) (by omega)
 exact gWw.take hfX hj (by omega) (by omega)
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
open scoped Classical
variable{Q:gkE}{J:Finset α}{i:α}
def gkE.used(Q:gkE):=Q=gkE.outer∨Q=gkE.middle∨Q=gkE.inner
theorem gkD.dGy(h:gkD I b u m)(hi:i∈I)
  (hq:Q.used):Q.hold (b i) (u i):=by
 have hb:=(single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) hi).trans h.hB
 have hu:=(single_le_sum (f:=u) (fun _ _=>Nat.zero_le _) hi).trans h.hU
 have hd:=(single_le_sum (f:=fun j=>u j-b j) (fun _ _=>Nat.zero_le _) hi).trans h.hD
 have f:=h.items i hi
 have g:=gkG hb hu f.aaS f.us f.ux (by omega) f.line
 rcases hq with rfl|rfl|rfl
 · exact g.1
 · exact g.2.1
 exact g.2.2
structure gkF(n B U D:ℕ):Prop where
 gkI:13*n≤B
 gkJ:3*n≤U
 line:4939*n≤35*B+118*U
 width:U≤3*B
 weight:U≤B+D
theorem gkD.shape(h:gkD I b u m)(hJ:J⊆I):
  gkF J.card (∑j∈J,b j) (∑j∈J,u j) (∑j∈J,(u j-b j)):=by
 have p:∀j∈J,gi2 (b j) (u j) (m j):=fun j hj=>h.items j (hJ hj)
 constructor
 · simpa[Nat.mul_comm] using (sum_le_sum (s:=J) fun j hj=>(p j hj).aaS)
 · simpa[Nat.mul_comm] using (sum_le_sum (s:=J) fun j hj=>(p j hj).us)
 · have hh:=sum_le_sum (s:=J) fun j hj=>(p j hj).line
   rw[sum_const,sum_add_distrib,←mul_sum,←mul_sum,smul_eq_mul,Nat.mul_comm] at hh
   exact hh
 · rw[mul_sum]
   exact sum_le_sum fun j hj=>(p j hj).ux
 rw[←sum_add_distrib]
 exact sum_le_sum fun j hj=>by omega
theorem gkD.gkH(h:gkD I b u m)(hJ:J⊆I)(hi:i∈J):
  b i+13*(J.card-1)≤ ∑j∈J,b j:=by
 have hh:=(h.shape ((erase_subset i J).trans hJ)).gkI
 rw[card_erase_of_mem hi] at hh
 rw[←sum_erase_add _ _ hi,add_comm]
 omega
theorem gkD.gkK(h:gkD I b u m)(hJ:J⊆I)(hq:Q.used)
  (hx:13*(J.card-1)+Q.width≥ ∑j∈J,b j):
  (∑j∈J,m j)+((giF*(J.card*Q.sub):ℕ):ℚ) ≤
   ((giF*((114+Q.bx)*(∑j∈J,b j)+(979+Q.uy)*(∑j∈J,u j)):ℕ):ℚ):=by
 have indiv (j) (hj:j∈J):
   m j+((giF*Q.sub:ℕ):ℚ) ≤
    ((giF*((114+Q.bx)*b j+(979+Q.uy)*u j):ℕ):ℚ):=by
  have hj':=hJ hj
  have hb:=h.gkH hJ hj
  have hg:=h.dGy hj' hq (by omega)
  refine le_trans (add_le_add (h.items j hj').cap le_rfl) ?_
  rw[←Nat.cast_add,←Nat.mul_add]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ hg)
 have hh:=sum_le_sum indiv
 rw[sum_add_distrib,sum_const,nsmul_eq_mul,←Nat.cast_sum,←mul_sum,
  sum_add_distrib,←mul_sum,←mul_sum] at hh
 rw[←Nat.cast_mul,show J.card*(giF*Q.sub)=giF*(J.card*Q.sub) by ring] at hh
 exact hh
theorem gjk.base(hB:B≤335)(hU:U≤145)(D:ℕ):
  84164+114*B+979*U≤gjk B U D:=by
 unfold gjk
 dsimp only
 split_ifs<;>omega
theorem gkD.aDc(h:gkD I b u m):
  ((giF*(84164+114*(∑i∈I,b i)+979*(∑i∈I,u i)):ℕ):ℚ)≤ ∑i∈I,m i:=
 le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (gjk.base h.hB h.hU _))) h.mass
theorem gkD.clamp(h:gkD I b u m)(hq:Q.used)
  (hx:(∑j∈I,b j)≤26+Q.width):
  84164+3*Q.sub≤Q.bx*(∑j∈I,b j)+Q.uy*(∑j∈I,u j):=by
 have hn:=h.card
 have hh:=h.gkK (Subset.refl I) hq (by omega)
 have hq':=(add_le_add h.aDc le_rfl).trans hh
 rw[←Nat.cast_add,Nat.cast_le,←Nat.mul_add] at hq'
 have h₃:=Nat.le_of_mul_le_mul_left hq' (show 0<giF by decide)
 have h₄:=Nat.mul_le_mul_right Q.sub hn
 rw[Nat.add_mul,Nat.add_mul] at h₃
 omega
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
open scoped Classical
variable{Q:gkE}{i:α}
def gkE.gxl(Q:gkE)(j g:ℕ)(V:giA):=
 if V.b1≤j+13+Q.width then
  84164+(114+Q.bx)*j+(979+Q.uy)*g+2*Q.sub-(Q.bx*V.b1+Q.uy*V.u1)
 else 0
def giH(j g:ℕ)(V:giA):=
 max (max (gw5 j g) (gkE.outer.gxl j g V))
   (max (gkE.middle.gxl j g V) (gkE.inner.gxl j g V))
theorem giH.mono{k h:ℕ}(hj:j≤k)(hg:g≤h)(V:giA):
  giH j g V≤giH k h V:=by
 have aux (Q:gkE):Q.gxl j g V≤Q.gxl k h V:=by
  unfold gkE.gxl
  split_ifs<;>first | omega | gcongr
 exact max_le_max (max_le_max (by unfold gw5;omega) (aux _)) (max_le_max (aux _) (aux _))
theorem gkD.gxl(h:gkD I b u m)(hi:i∈I)(hQ:Q.used)
  (hv:V.has (∑j∈I,b j) (∑j∈I,u j)):
  ((giF*Q.gxl (b i) (u i) V:ℕ):ℚ)≤ m i:=by
 have hn:=h.card
 obtain⟨_,hx,_,hy⟩:=hv
 have hm:0≤ m i:=(Nat.cast_nonneg _).trans (h.items i hi).low
 unfold gkE.gxl
 split
 case isFalse=>simpa using hm
 rename_i hq
 have he:=card_erase_of_mem hi
 have hb:=sum_erase_add I b hi
 have hu:=sum_erase_add I u hi
 have hs:=h.gkK (erase_subset i I) hQ (by omega)
 have h₁:Q.bx*((∑j∈I.erase i,b j)+b i)≤Q.bx*V.b1:=
  Nat.mul_le_mul_left _ (hb.trans_le hx)
 have h₂:Q.uy*((∑j∈I.erase i,u j)+u i)≤Q.uy*V.u1:=
  Nat.mul_le_mul_left _ (hu.trans_le hy)
 have h₃:2*Q.sub≤(I.erase i).card*Q.sub:=Nat.mul_le_mul_right _ (by omega)
 have hd:=h.aDc
 rw[←hb,←hu,←sum_erase_add I m hi] at hd
 by_cases hc:Q.bx*V.b1+Q.uy*V.u1 ≤
   84164+(114+Q.bx)*b i+(979+Q.uy)*u i+2*Q.sub
 · rw[Nat.mul_sub,Nat.cast_sub (Nat.mul_le_mul_left giF hc)]
   have hx₁:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left giF h₁)
   have hy₁:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left giF h₂)
   have ht:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left giF h₃)
   push_cast at hx₁ hy₁ ht hs hd ⊢
   linarith only[hx₁,hy₁,ht,hs,hd]
 rw[Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero,Nat.cast_zero]
 exact hm
structure giB(V:giA) (j g:ℕ) (t:ℚ):Prop where
 item:gi2 j g t
 gxk:g-j+(V.u0-g-(V.b1-j))≤81
 gxn:j+26≤V.b1
 weights:g+6≤V.u1
 line:9878≤35*(V.b1-j)+118*(V.u1-g)
 law:V.u0≤3*(V.b1-j)+g
 mass:((giF*giH j g V:ℕ):ℚ)≤t
theorem gkD.gxm(h:gkD I b u m)(hi:i∈I)
  (hv:V.has (∑j∈I,b j) (∑j∈I,u j)):giB V (b i) (u i) (m i):=by
 have he:=card_erase_of_mem hi
 have hb:=sum_erase_add I b hi
 have hu:=sum_erase_add I u hi
 have hd:=sum_erase_add I (fun j=>u j-b j) hi
 have hn:=h.card
 have hD:=h.hD
 obtain⟨x,y,z,w,d⟩:=h.shape (erase_subset i I)
 have hp:=h.items i hi
 have h₁:=h.gxl hi (Q:=gkE.outer) (.inl rfl) hv
 have h₂:=h.gxl hi (Q:=gkE.middle) (.inr (.inl rfl)) hv
 have h₃:=h.gxl hi (Q:=gkE.inner) (.inr (.inr rfl)) hv
 refine⟨hp,by unfold giA.has at hv;omega,by unfold giA.has at hv;omega,
  by unfold giA.has at hv;omega,by unfold giA.has at hv;omega,
  by unfold giA.has at hv;omega,?_⟩
 unfold giH
 simp only[mul_max_of_nonneg _ _ (Nat.zero_le giF),Nat.cast_max]
 exact max_le (max_le hp.low h₁) (max_le h₂ h₃)
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
def giA.giN(E V:giA):Prop:=
 E.b0≤E.b1∧E.u0≤E.u1∧13≤E.b1∧3≤E.u1 ∧
 E.u0≤3*E.b1∧E.u0≤E.b1+81∧4939≤35*E.b1+118*E.u1 ∧
 E.b0+26≤V.b1∧E.u0+6≤V.u1∧9878≤35*(V.b1-E.b0)+118*(V.u1-E.u0) ∧
 V.u0≤3*(V.b1-E.b0)+E.u1∧E.u0-E.b1+(V.u0-E.u1-(V.b1-E.b0))≤81 ∧
 giH E.b0 E.u0 V≤giI E.b1 E.u1
instance:Decidable (E.giN V):=by unfold giA.giN;infer_instance
def giA.giG(E V:giA):=giF*giH E.b0 E.u0 V
def giA.giJ(E:giA):=giF*giI E.b1 E.u1
theorem giB.bound(h:giB V j g t)(he:E.has j g):
  ((E.giG V):ℚ)≤t∧t≤(E.giJ:ℚ):=
 ⟨le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (giH.mono he.1 he.2.2.1 _))) h.mass,
  h.item.cap.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (giI.mono he.2.1 he.2.2.2)))⟩
theorem giB.giN(h:giB V j g t)(he:E.has j g):E.giN V:=by
 obtain⟨hl,hu⟩:=h.bound he
 have hx:giH E.b0 E.u0 V≤giI E.b1 E.u1:=
  Nat.le_of_mul_le_mul_left (Nat.cast_le.mp (hl.trans hu)) (show 0<giF by decide)
 obtain⟨h₀,h₁,h₂,h₃⟩:=he
 have hj:=h.item.aaS
 have hw:=h.item.line
 have hg:=h.item.us
 have hp:=h.item.ux
 obtain⟨_,hd,hb,hu,hk,h₄,_⟩:=h
 exact⟨by omega,by omega,hj.trans h₁,hg.trans h₃,by omega,by omega,by omega,
  by omega,by omega,by omega,by omega,by omega,hx⟩
structure giz where
 s:ℕ
 t:ℕ
 fee:ℕ
 d:ℕ
def giz.rank(P:giz)(b u:ℕ):=giF*(P.s*b+P.t*u)
def giz.pay(P:giz)(b u:ℕ)(m μ:ℚ):Prop:=
 μ+P.d*m+((giF*P.fee:ℕ):ℚ)≤(P.rank b u:ℚ)
def giz.dLS(P:giz)(V E:giA)(a:ℕ):Prop:=
 let l:=E.giG V
 let h:=E.giJ
 let cap:=P.rank E.b0 E.u0
 giK a E V l h ∧
  giL a+P.d*(l+1)+giF*P.fee≤cap ∧
  giM a+P.d*(h+1)+giF*P.fee≤cap
variable{P:giz}{a:ℕ}{wide:Bool}
instance:Decidable (P.dLS V E a):=by unfold giz.dLS;dsimp only;infer_instance
theorem giz.pay.mix{p:giC}{x y:ℚ}{lo hi:ℕ}
  (hl:p.left+P.d*(lo+1)+giF*P.fee≤P.rank j g)
  (hh:p.right+P.d*(hi+1)+giF*P.fee≤P.rank j g)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (hn:t≤x*lo+y*hi+1):P.pay j g t (x*p.left+y*p.right):=by
 have h₁:=Nat.cast_le (α:=ℚ) |>.mpr hl
 have h₂:=Nat.cast_le (α:=ℚ) |>.mpr hh
 push_cast only[Nat.cast_add,Nat.cast_mul,Nat.cast_one] at h₁ h₂
 unfold giz.pay
 rw[Nat.cast_mul]
 linarith only[mul_le_mul_of_nonneg_left h₁ hx,mul_le_mul_of_nonneg_left h₂ hy,
  mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg P.d),
  congrArg (fun z:ℚ=>z*(P.d+giF*(P.fee:ℚ)-P.rank j g)) hs]
def giz.covers(P:giz)(V E:giA):Prop:=
 ∀{j g:ℕ} {t:ℚ},giB V j g t→E.has j g →
  ∀{B U:ℕ},V.has B U→0<V.b0→ ∀wide:Bool, ∃μ,
   P.pay j g t μ∧giE wide j g B U 0 0 t μ
theorem giz.dLS.sound(ha:P.dLS V E a):P.covers V E:=by
 intro j g t h he B U hv hb wide
 obtain⟨h₀,h₁,h₂⟩:=ha
 obtain⟨p,hp,hp₁,hp₂⟩:=h₀.select wide
 obtain⟨hl,hu⟩:=h.bound he
 have hn:=Nat.floor_le ((Nat.cast_nonneg _).trans hl)
 have hw:=Nat.le_floor hl
 have hx:=Nat.cast_le (α:=ℚ) |>.mp (hn.trans hu)
 obtain⟨x,y,hh,hy,hs,hz⟩:=giD hw hx
 have hupp:=h.item.bho.upper h.item.us h.item.ux
 have hg:P.rank E.b0 E.u0≤P.rank j g:=
  Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ he.1) (Nat.mul_le_mul_left _ he.2.2.1))
 refine⟨_,?_,hp.sound he hv hb hupp hh hy hs hw hx hz hn⟩
 have h₃:=(Nat.add_le_add_right (Nat.add_le_add_right hp₁ _) _).trans (h₁.trans hg)
 have h₄:=(Nat.add_le_add_right (Nat.add_le_add_right hp₂ _) _).trans (h₂.trans hg)
 exact giz.pay.mix (p:=p) h₃ h₄ hh hy hs (by rw[←hz];exact(Nat.lt_floor_add_one _).le)
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
inductive gwS
| skip
| fork (top:Bool) (l r:gwS)
| pay (a:ℕ)
variable{P:giz}{s:gwS}
def gwS.dLS(P:giz)(V E:giA):gwS→Bool
 | .skip=> !decide (E.giN V)
 | .pay a=>decide (P.dLS V E a)
 | .fork top l r=>l.dLS P V (E.giS top false) && r.dLS P V (E.giS top true)
theorem gwS.dLS.sound(h:gwS.dLS P V E s=true):P.covers V E:=by
 induction s generalizing E with
 | skip=>
  intro j g t h₁ h₂
  simp[gwS.dLS,h₁.giN h₂] at h
 | pay a=>exact giz.dLS.sound (a:=a) (of_decide_eq_true h)
 | fork r a b ha hb=>
  intro j g t h₁ h₂
  simp only[gwS.dLS,Bool.and_eq_true] at h
  rcases h₂.giS r with hl|hr
  · exact ha h.1 h₁ hl
  exact hb h.2 h₁ hr
def giA.gSW(V:giA):giA:=
 ⟨13,3,V.b1-26,V.u1-6⟩
def giz.adG(P:giz)(V:giA):Prop:=
 0<V.b0∧0<V.u0∧114*P.d≤P.s∧979*P.d≤P.t ∧
  dLX 144500 63000 V.b0 V.u0 0 0 0+P.rank V.b1 V.u1 ≤
   gjs+3*(giF*P.fee)+P.d*(giF*(84164+114*V.b1+979*V.u1))
instance:Decidable (P.adG V):=by unfold giz.adG;infer_instance
theorem giz.adG.transfer(hp:P.adG V)(hv:V.has B U):
  dLX 144500 63000 B U 0 0 0+P.rank B U ≤
   gjs+3*(giF*P.fee)+P.d*(giF*(84164+114*B+979*U)):=by
 obtain⟨hb,hu,h₁,h₂,hl⟩:=hp
 obtain⟨hb₀,hb₁,hu₀,hu₁⟩:=hv
 have ho:dLX 144500 63000 B U 0 0 0 ≤
   dLX 144500 63000 V.b0 V.u0 0 0 0:=by
  rw[gj4 (hb.trans_le hb₀) (hu.trans_le hu₀),gj4 hb hu]
  exact gw3 _ _ _ _ _ _ hb₀ hu₀
 have h₃:=Nat.mul_le_mul_right (V.b1-B) h₁
 have h₄:=Nat.mul_le_mul_right (V.u1-U) h₂
 have ht:=Nat.mul_le_mul_left giF (Nat.add_le_add h₃ h₄)
 have he:B+(V.b1-B)=V.b1:=by omega
 have hf:U+(V.u1-U)=V.u1:=by omega
 unfold rank at hl ⊢
 have hf₁:=congrArg (fun x:ℕ=>giF*P.s*x) he
 have hf₂:=congrArg (fun x:ℕ=>giF*P.t*x) hf
 have hf₃:=congrArg (fun x:ℕ=>giF*P.d*114*x) he
 have hf₄:=congrArg (fun x:ℕ=>giF*P.d*979*x) hf
 linarith only[ho,hl,ht,hf₁,hf₂,hf₃,hf₄]
def gWj(wide:Bool)(I:Finset α)(b u:α→ℕ)(m:α→ℚ):Prop:=
 let B:= ∑i∈I,b i
 let U:= ∑i∈I,u i
 ∃μ:α→ℚ,(dLX 144500 63000 B U 0 0 0:ℚ) + ∑i∈I,μ i≤gjs ∧
  ∀i∈I,giE wide (b i) (u i) B U 0 0 (m i) (μ i)
theorem gkD.close(h:gkD I b u m)(wide:Bool)
  (hv:V.has (∑i∈I,b i) (∑i∈I,u i))
  (hp:P.adG V)(hc:P.covers V V.gSW):gWj wide I b u m:=by
 classical
 have aux (i) (hi:i∈I):∃μ,P.pay (b i) (u i) (m i) μ ∧
   giE wide (b i) (u i) (∑i∈I,b i) (∑i∈I,u i) 0 0 (m i) μ:=by
  have hl:=h.gxm hi hv
  have he:V.gSW.has (b i) (u i):=by
   have hh:=hl.gxn
   have hf:=hl.weights
   exact⟨hl.item.aaS,by dsimp[giA.gSW];omega,hl.item.us,
    by dsimp[giA.gSW];omega⟩
  exact hc hl he hv hp.1 wide
 choose! μ g f using aux
 refine⟨μ,?_,f⟩
 have hg:=sum_le_sum g
 unfold giz.pay giz.rank at hg
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,
  ←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hg
 rw[←Nat.cast_mul] at hg
 have hr:=Nat.cast_le (α:=ℚ) |>.mpr (hp.transfer hv)
 rw[Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul P.d] at hr
 have ht:=Nat.cast_le (α:=ℚ) |>.mpr
  (Nat.mul_le_mul_right (giF*P.fee) h.card)
 have hm:=mul_le_mul_of_nonneg_left h.aDc (Nat.cast_nonneg (α:=ℚ) P.d)
 unfold giz.rank at hr
 linarith only[hr,hg,ht,hm]
def gWi(V:giA):Prop:=
 ∀{α:Type*} {I:Finset α} {b u:α→ℕ} {m:α→ℚ},gkD I b u m →
  V.has (∑i∈I,b i) (∑i∈I,u i)→ ∀wide,gWj wide I b u m
theorem gWi.gSp(P:giz)(h:P.adG V)(s:gwS)
  (hs:s.dLS P V V.gSW=true):gWi V:=
 fun hm hv wide=>hm.close wide hv h (gwS.dLS.sound hs)
end aaa.aeP
end
end
section
noncomputable section
namespace aaa.aeP.gsR
/-- The first 59 bits of the original strip store the chart. -/
private def gT6:ℕ→ℕ
 | 0=>0x1372936feb72f304108c57c898b36082118af9130f281042315f22623781e802133e545c803d004267ca8ad20e775b15007c7941ceeb62a008906839dd6c5402f0eb0393a5c6d0be8520418959acb0ced81ceeb62a0118ff01c9d2e3685f5e102e8f333e53a514082118af91312fc1042315f22628a0208462be44c2a3039190de00ca3ac082118af9130e381ceeb62a00d90681e802133e5453c04108c57c898aaa07274b8da17d75c0e4e971b42f9810208462be44c2d002d637048d4a555071ef7ea61ac7581042315f22624181c9d2e3685f4e204108c57c8987b2067c98faba048520e4e971b42fae40208462be44c5870304030681264bf07274b8da17d43c1042315f2262f0814a91fd74b12dc83d004267ca89100e775b1500ec3e81ceeb62a01c8a0067c846c620916d04108c57c898406082118af91311301042315f2261630162584a52ab2c384108c57c898640082118af91312e80e4e971b42faf3039dd6c540231bd0393a5c6d0bebf407a0084cf95143c08312b359639dd8208462be44c5a0073bad8a805232a082118af9130d200adcbfd424c96a8208462be44c389023a16cf596a7760e775b1500c46a40d018598b3890901072fdb1cc13bb0393a5c6d0bebe0082118af91315b81ceeb62a0228a8316d306b188b4c404108c57c898672082118af91316f81ceeb62a0188b68164dcc7d4a32c10cf908d8c40a1e00e775b1500fc4ec0e4e971b42fa9e0208462be44c35c073bad8a804655a082118af91310e01ceeb62a00b8f28160b2f632952d5020c4acd659a76c06424f83e2248de1ceeb62a00892e811f20507eb534804108c57c8989ba07274b8da17d2201042315f2262f301c9d2e3685f59604108c57c898a6e082118af91316e41042315f2262120208462be44c316073bad8a8046604082118af9130d981042315f2262b981e802133e545f004108c57c8986860484d4e53ab4d201ceeb62a0168de811f20507eb334802168efc6d7c776082118af91309c41ceeb62a0148de8208462be44c5cd073bad8a800a3ca07274b8da17d7481042315f2262648208462be44c46a04108c57c898b2c19f211b188443c01042315f2262d28143e74a8eb32e4073bad8a80464b00418959acb2ceec1ceeb62a0188ca8152ae6ede9b2d5034061662cf24240e775b1501145641042315f2262b201c9d2e3685f5aa0393a5c6d0bead2082118af9130cd01042315f226214812adf8374a5348020c4acd6586776082118af91313c40f401099f2a2c6039dd6c5401f20d073bad8a800a46a082118af91313100e4e971b42fadf0208462be44c53204108c57c8988200635d20efa2c8fc1ceeb62a0168b68208462be44c55f024abe15e14e690082118af91316a81042315f226255867c846c621714002c9b98fa926582082118af9130ed81042315f2262ee039dd6c5402d0f004108c57c898ba40e775b1500dc38b8e3defd4c338eb0208462be44c2ad04108c57c898bea0e775b15006c50033e423631028b681aa993f2a69212027276c1756c5e10e775b150014a140bc51b5ca4a93d81062566b2c53b604108c57c89878a0680c2cc59cc8481ceeb62a0048b68178a36b949327b04108c57c898bd60e775b1500f446033e423631028a00208462be44c4e204108c57c89865e0e775b1500448d408312b359669dd839dd6c54017285020c4acd65927760593731f526cb041042315f22629e0208462be44c258038f7bf530d23ac0e775b15008c8341ceeb62a00b91a8208462be44c51e0210f9c8d57e762049dcfcf0af4c300bc51b5ca4193d839dd6c5403516d0393a5c6d0c23ac0e775b1500d4794094c46e495d982439dd6c54009235073bad8a808a280082118af9131220091a51110559dd8208462be44c5d7073bad8a801232a0418959acb14eec1ceeb62a01191a8208462be44c30204108c57c898af00e775b1500a47941ceeb62a01a878012f1448deb92fd023e40a0fd6e6900e775b1500ec3cd9042315f2262a58208462be44c56904108c57c898b9019f211b188a42a48d018598b3d909039dd6c5401b235073bad8a803632a19f211b188243c008f90283f5c9a40208462be44c5fa04108c57c898b18082118af91317c0090156273579a40178a36b948b27b02a2e3db993a5aa0e775b15006c79433e4236310d87801062566b2c93b6073bad8a80123ca07a0084cf9507581ceeb62a011942867c846c622d0b9a73bad8a803650a19f211b1886c2801ceeb62a0168f2839dd6c5403d1400cf908d8c41232a0e775b1500b46541ceeb62a017860f39dd6c54023195073bad8a805a28019f211b1886c50033e42363104850067c846c621b06f673bad8a806a32a0e775b150024a141ceeb62a008942839dd6c540111950cf908d8c446120c7274b8da17c7581ceeb62a0118a0039dd6c540111e50cf908d8c41228019f211b1882414033e42363108828067c846c62230a0073bad8a80463ca19f211b188445001ceeb62a01a8a0067c846c62110a0020e5fb6398276c0e775b1500cc3499ceeb62a01c875939dd6c5402d0b9a73bad8a8086228ce775b1500d436a9ceeb62a01f881f39dd6c5404110c24108c57c8983ac0e775b1500f43ee9ceeb62a02288e5
 | 1=>0x39dd6c5402333403297b6530e6bae069593e481ad7200f401099f2a2fa81c9d2e3685f4ba0cf908d8c41205006aa64fca9a57e81ceeb62a00da6481e802133e5457d073bad8a803665e0684ec9df9b57e81042315f2261f901aec310cc675fa04108c57c8985d207274b8da17ccd01ceeb62a01499a039dd6c5400325d073bad8a800a41a0e775b15008d1a81ceeb62a00da080208462be44c3c0073bad8a80466cc0618ad5389ec9ec0c315aa713da5f839dd6c540390f00393a5c6d0bea6e07274b8da17d6801ceeb62a011a6201e802133e545d70393a5c6d0bea6407a0084cf9513741ceeb62a0168dc039dd6c5402920d073bad8a80523700e775b1500c462c33e42363102850039dd6c540351590cf908d8c40a0a019f211b188140a01ceeb62a0169568208462be44c37a073bad8a80426040e775b150044c080d54c9f9534ac381a564f9206b56904108c57c898aa0082118af913125c1ceeb62a0158de81a030b3166f212033a22abb8debe0069593e481ad7e81ceeb62a00da5d039dd6c5400d3fc04108c57c8988c007274b8da17d20c0f401099f2a2648208462be44c3f704108c57c8986360e775b15010c53c09015627357a17039dd6c5402d1fe02405589cd5e85207274b8da17d70c0e4e971b42fac8839dd6c5403b10904108c57c898834082118af9130dd40ad799bb1569658208462be44c4a104108c57c8986e0082118af9130f8c0c290703d4892c01862b54e27b54b04108c57c8986fe19f211b188447940b26e63ea5096081e802133e545aa04108c57c8984f60e775b1500549c40f401099f2a2f5839dd6c54031181073bad8a803680c0e775b15007c6f40e4e971b42f99781e802133e54587073bad8a800650a0701bb2959d47941ceeb62a01e894b39dd6c5403911d03d004267ca88520e775b15008d0400f401099f2a2df016d306b188b40103297b6530e6af007274b8da17c7e41042315f2262c101c9d2e3685f57802a79194555e5a507a0084cf9516801ceeb62a0148e881c9d2e3685f4dd073bad8a804691006bb0c4331e47d00e4e971b42fab981aa993f2a694c404108c57c8988e8071ef7ea61b475808397ed8e609ea0208462be44c3ed073bad8a80362da19f211b1885c3c0092af8578539dd81e802133e545e604108c57c8988ca0e775b1500c43289ceeb62a00292e839dd6c540330ff03d004267ca878a0e775b15008c80c0a8b8f6e65096a81e802133e545b402f146d72906a3c05b4c1ac622d1800c315aa713da8c81aa993f2a6957804108c57c898654082118af91308201042315f2261608194bdb2988722d83d004267ca8a960593731f5264b041042315f2261450208462be44c23503448b37ccfe41a06cbb389b9dc7b20e4e971b42faf58208462be44c2d504108c57c8984ec0e775b150054cbc33e4236310888c01c6b3862e731db0393a5c6d0beb0e082118af9130cf81ceeb62a00691a867c846c62350daa73bad8a804676c0491525a22a4d200f401099f2a2b201c9d2e3685f58202e4c962453e5230e775b15008cf140922a4b44549dd8208462be44c41f0393a5c6d0be848082118af9130e601ceeb62a006a0301c9d2e3685f4ab073bad8a80364420e775b15009c6f433e4236310db2781c9d2e3685f5cd073bad8a802a4ba082118af9130f501042315f2262468208462be44c4b00294370c313a85c05286e1862750a40e4e971b42f9298208462be44c5910393a5c6d0bea96082118af913099c1042315f2262198208462be44c42e04108c57c8987d00e775b15009c7441ceeb62a0148b6839dd6c540051950393a5c6d0be6cc0e775b15008cd700b71d6fc0519504126697f58bf31604108c57c89841a082118af91307a81042315f22625a839dd6c540251e50393a5c6d0beb18082118af91308841ceeb62a00da62039dd6c54035181073bad8a802a46a0e775b15005c8341042315f226269812135394ead3bb0294370c313a910041cbf6c73050a40f401099f2a27101862b54e27b4c40393a5c6d0beac80e775b1500e4460091a5111062997813d6fb4dab52eb832fba1fa50a44c082118af913102c0b827e429449608208462be44c2440335f8da190643d082118af91308ac1ceeb62a01a88c039dd6c5402d1a9073bad8a80463f2082118af9130a001ceeb62a00d9400124549688c332503d004267ca8b2c19f211b1888c5000e359c317378eb011f20507eb13bb04108c57c898a1e0e775b1500549600c315aa713da8f016d306b188b46504108c57c898a0a05de63dcb26ca000d7618866339090208462be44c2530393a5c6d0be96a082118af9130f780f401099f2a2ee039dd6c5403d131073bad8a804e3ca04ba1db3aa90eec0d54c9f953d8fdc208462be44c2e4073bad8a802e4ba07274b8da17cf141042315f2262a301704fc852a129904108c57c8986c20593731f529cb041ceeb62a0208a2839dd6c5400d25d03d004267ca8bf4082118af91307f80bc51b5ca4893d8208462be44c4ec04108c57c89892405ffb269c25499c1042315f226285017bc2c8ce972710316bf35d91a48d082118af91316bc0e4e971b42fafa81c9d2e3685f5dc04108c57c898afa0582cbd8ca5cb541042315f2262da0
 | 2=>0x39dd6c5400f271073bad8a80364560e775b1500847941ceeb62a00aa55839dd6c540152d002f785919d0258207274b8da17d1bc1042315f2261dd867c846c62236310342764efcdabea06aa64fca9a57981ceeb62a00e92c01aec310cc674ba033a22abb8debea07a0084cf9516bc1ceeb62a00c9900208462be44c3ac035d862198ceb1806bb0c43319d0e01ceeb62a01197201704fc8528943804108c57c89844c0684ec9df9b53240ce88aaee37aee01a13b277e6d5f003725739c0c6bf406aa64fca9a57700d54c9f9534abe867c846c621b63b03297b6530e6b1806cfdd5b59957d41042315f2261fe067c846c621b622073bad8a80364e206aa64fca9a57c01ceeb62a00d98b01aa993f2a6958c073bad8a80365c819f211b188558880f401099f2a25581e802133e5432f04108c57c89874e0e775b150064a001ceeb62a00a940039dd6c540111bd0cf908d8c42ac9e07274b8da1856301ceeb62a00a9a1839dd6c5403b127034cdedb10fa40b0e775b150074a140d7618866339a4039dd6c5401727603d004267ca86680e775b15000c8d41ceeb62a01f8b1339dd6c54045184273bad8a805a1fa46aa64fca9a539c0e4e971b430a7381aa993f2a694ec0393a5c6d0c29d807a0084cf9510900f401099f2a1b301aec310cc673c50355327e54d285206aa64fca9a4f141ceeb62a015a08039dd6c5402342902a55cddbd3685c05e28dae523c9ec0c6ba41df3bad50194bdb298735aa03297b6530e6afa07a0084cf9514dc1ceeb62a01698101aa993f2a695cd02da60d6311697e05b4c1ac622d2e80c315aa713da5d039dd6c5402b1a9073bad8a805e32a0e775b1500bc6041ceeb62a0168c0839dd6c5403912c073bad8a80462da082118af91311f81042315f2260fc839dd6c540251f9073bad8a80563ac0e775b1500951301ceeb62a012922039dd6c5402d203073bad8a80526720e775b1500948200e4e971b42fa5f81e802133e545e10310807b691e49c048d288882acd200d54c9f9534aeb839dd6c540252580331cf0874e2a96082118af9131400091a5111055a1c01c9d2e3685f4f10342764efcda42406252ac871e52200e4e971b42faaf81aec310cc67488073bad8a80528160e775b1500a4d841042315f22627b01e802133e543d90393a5c6d0be9240e775b15009cb180f401099f2a299039dd6c540234dd073bad8a80467120e775b1500a47801ceeb62a00d963039dd6c540112c6073bad8a805246a0e775b1500b46901ceeb62a00f92c067c846c62091e5073bad8a80524c40e775b15006cab41ceeb62a00f910839dd6c5401724404108c57c8983b60e775b15009c7081ceeb62a0188b901e802133e544b504108c57c898a8219f211b188446540e4e971b42f96801c9d2e3685f38e0331cf0874e2bea0e775b15006cc800e4e971b42f99c839dd6c54017339073bad8a80224e20e775b15006cd0c0ce88aaee37abe81c9d2e368615c80355327e54d2bea0e775b15006d2ac1ceeb62a0069f6839dd6c540194c9073bad8a803268619f211b1888d8881042315f226296839dd6c5400d20d073bad8a806a204c6cfdd5b59957e81ceeb62a00d9a4067c846c621b645073bad8a803667c0e775b15006ccd01ceeb62a0069a4039dd6c540192850393a5c6d0c2bf419f211b188b436d9ceeb62a016870867c846c62230aaa73bad8a80568d40e775b15006ced808397ed8e60a1701072fdb1cc13cf030c56a9c4f6af007274b8da17d3100dc95ce7031aeb839dd6c54029140073bad8a8082279ce775b1500f44101ceeb62a0198c0839dd6c5402d253073bad8a80464a60421f391aafceec0ce88aaee37aeb81202ac4e6af3bb04108c57c8989ce0e775b15008d3881ceeb62a01692c039dd6c5402d1ae073bad8a80463c019f211b1880c0a00b26e63ea4b960839dd6c5402d1900355327e54d2ae606639e10e9c52201042315f226183839dd6c540231ea030c56a9c4f6a5007a0084cf9517480e4e971b42fad7839dd6c5401b27b034ac9f240d6bea0e775b15006cce41ceeb62a0108fc839dd6c5401d20d0cf908d8c432c9e07274b8da1857c01ceeb62a00da1c039dd6c5401b23a04108c57c898564082118af91310181ceeb62a00c91081e802133e54343033a22abb8debf40e775b15006c9881ceeb62a01788431aa993f2a6954b0393a5c6d0c2a9606aa64fca9a52201ceeb62a015a62039dd6c5401b46a020c4acd65a276c07274b8da17cab40c315aa713dabe8163d2536c932d504108c57c898b86043875dddaf4eb00ca5ed94c39a8f01862b54e27b465073bad8a80622800e775b1500cc5b41ceeb62a0129518208462be44c2ee04108c57c89853c07274b8da17d6e40e4e971b42fa260208462be44c23a02cde36149525730e775b15008c3c00e4e971b42fa1c019d1155dc6f5aa02f35bbffd324f107a0084cf9512481ceeb62a01d87a81a030b3167d212073bad8a8052712082118af9130b7c1042315f2260f00208462be44c39d04108c57c8986ae082118af9130c301ceeb62a011963039dd6c540311a4073bad8a802e4b00e775b15005494c1ceeb62a00e904039dd6c5401b208073bad8a805a384058f494db24d2201042315f2261090
 | 3=>0x39dd6c54013258073bad8a80264600e775b150094f281ceeb62a00ea26039dd6c5400f44c073bad8a803a4880e775b15003c9101042315f2260f7839dd6c5401944c073bad8a80761fe0e775b1500649101042315f22618881c9d2e3685f5050393a5c6d0be7a80e775b150094ce41ceeb62a00e99c839dd6c5400f339073bad8a802e4a607274b8da17d48c33e4236310badc81255f0af0c131d873bad8a804a45606bb0c43319d1300f401099f2a226039dd6c54023339073bad8a802267206aa64fca9a56801ceeb62a011947839dd6c5401723f04108c57c89851e0e775b150094a3c1ceeb62a014938839dd6c54029221073bad8a804644219f211b1887c1ffb3e4236310b82f71894ab21c7954b073bad8a801a9ba0e775b15008d0e01ceeb62a008a1c01234a2220ab4920246944441567b2053969b45a710e00a72d368b4e1ec814e5a6d169c32003d004267ca89e207a0084cf9510e00e4e971b42f9ec81e802133e5437f0393a5c6d0be64007a0084cf950b180e4e971b42f933839dd6c5400f320073bad8a801e58c0e775b15005c99c0e4e971b42fa1981c9d2e3685f28a073bad8a80229ba0e775b1500b47800b698358c45a49016d306b188b438073bad8a80369240e775b15006cf640f401099f2a190039dd6c54023267073bad8a801a6400e775b15006c99c1ceeb62a01b8aa015625e642ae2d0073bad8a804e7b20e775b15009cc801ceeb62a01393381e802133e54433073bad8a80529100e775b1500a50cc1ceeb62a0149ef039dd6c540233de073bad8a80525be0e775b15008cb7c1ceeb62a014945039dd6c5402328a073bad8a8036514058f494db24cfa00b827e42944a5d01c9d2e3685f4740393a5c6d0be85c06dd4fa5099c7a80e4e971b42f8f5039dd6c5402942e073bad8a80526180e775b1500b4b181ceeb62a014963039dd6c540234ba073bad8a802e58c0e775b1500a49601ceeb62a01691a839dd6c5402d1ea073bad8a80523d40e775b1500e44d81ceeb62a00f91a8116e61562ba3bb029cb4da2d387760e775b1500a4c581ceeb62a01693d839dd6c5402927b073bad8a805a4880e775b15009c9101ceeb62a014915839dd6c5402d212073bad8a80524240e775b15009c8481ceeb62a0138f5039dd6c54023348073bad8a802e5c80e775b150044d201ceeb62a01193d839dd6c5401f27b073bad8a802e4f60e775b15005c9881ceeb62a00a931039dd6c54023244073bad8a80464240e775b15008c8201ceeb62a0108f5039dd6c5401f212073bad8a803e4100e775b15006c9101ceeb62a00d909039dd6c54019208030c56a9c4f6a280618ad5389ed2d40b698358c45a1201aa993f2a6942403725739c0c6ad20593731f52a4b040bf7113043fa55817ee226087f32f02da60d631167ee05d61039721537433e4236310aab4867c846c621356902f785919d02a140e775b150074cbc1ceeb62a008929839dd6c5401530202f785919d0295607274b8da17d07c33e42363110b1381c9d2e3685f271073bad8a80164e205ef0b233a04cbc1ceeb62a0109978198e7843a715d7032127c1f0eab4a06639e10e9c57e80d09d93bf36ac381e802133e54573073bad8a80368020e775b1500350040d2b27c9035a55867c846c621b609073bad8a80367bc06bb0c43319d5a40d761886633af801c9d2e3685f57d04108c57c8984c407274b8da17d5180e4e971b42fa4681a13b277e6d58c03297b6530e6b7c06252ac871e54b40b9b792c543a6481736f258a874060273d11c5542686069593e481ad7c00d2b27c9035ac601a564f9206b4c9034ac9f240d66860e775b15006cff00dc95ce7031afa81b3f756d6655f00cf908d8c432c760e775b150064ce41ceeb62a00f8fc839dd6c5400f25d04108c57c8985fa082118af9130f3c1ceeb62a0069e781c9d2e368614ab0cf908d8c432c440e775b150064cbc1ceeb62a00b98b0208462be44c3520cf908d8c426c440e775b15004ccbc0c100c1a03ea85039dd6c5401520d073bad8a801a3ca0674455771bd3241ceeb62a01e8ab939dd6c5400f348073bad8a80364ec0e775b15003cf501ceeb62a00e92981062566b2cf3bb035d862198ceb2c07a0084cf9515b80e4e971b42f9a401e802133e544830393a5c6d0be6c207274b8da17cf000e4e971b430a44067c846c621151e073bad8a805676c054ab9bb7a6cf500d761886633981039dd6c540212580342764efcdab9a06639e10e9c55e00ca5ed94c39aa581b92b9ce0635aa03725739c0c6b8607a0084cf95170c085a3bf1b5f1d601c9d2e3686157803380dc2e8f643806aa64fca9a548c0c315aa713da008194bdb29873519073bad8a807620806aa64fca9a54641ceeb62a0188ac81aa993f2a695a5073bad8a804a41a19f211b1885d6300d761886633a71067c846c621158c073bad8a80521524618ad5389ed3c41ceeb62a00da44039dd6c5402d20d029e42766d605af0e775b15009c8341ceeb62a00c90681062566b2d13bb073bad8a80369ba0e775b15009c7801ceeb62a00c915839dd6c540271b80355327e54d2b900e775b15008c9881ceeb62a00b947839dd6c5401f22b034061662cfe4240e775b15007c9c40cc73c21d38ab48
 | 4=>0x67c846c62195aa0cf908d8c432b3619f211b1886563033e4236310babc067c846c6217555073bad8a803a97e0e775b1500ac8ac1ceeb62a010901867c846c620f58c0cf908d8c422a0a19f211b1886556833e4236310caa30164dcc7d49d2c1073bad8a803a456082118af91313ec1ceeb62a00ea6e839dd6c540194dd073bad8a803297e06bb0c43319d4dc33e4236310a82b567c846c62110462331cf0874e2a3c06bb0c43319d75c0bde1646740a99019093e0f8755320331cf0874e2a6406bb0c43319d4c80d761886633a6e839dd6c540311ae02c7a4a6d92685c07274b8da17c9ec1ceeb62a0168e3839dd6c540271c7073bad8a806a50a043875dddaf4eec1ceeb62a013915839dd6c5402322b073bad8a8062320059ff0943a3d2201ceeb62a014a5a81e802133e5446f073bad8a802e6fe0e775b150044cd01ceeb62a011a378208462be44c2a803725739c0c6b900e775b1500452200d54c9f9534a5a8198e7843a7150a073bad8a803e4c40e775b15003ced81ceeb62a00f9bd039dd6c5400f2d0073bad8a805660405fb889821fd07c1ceeb62a0079c70198e7843a715c802cff84a1d1e92e05b4c1ac622d2ac1ceeb62a009a5581c9d2e3685f3f702f785919d029ba06252ac871e54281ceeb62a0089f6839dd6c5401132f073bad8a801e65e0e775b150044ed80f401099f2a138839dd6c5400d27103d004267ca860407274b8da1855a41ceeb62a014968039dd6c5400d2d0073bad8a802271c082118af91307941ceeb62a00894501c9d2e3685f3ed073bad8a802a83e19f211b1885589c1ceeb62a00a9c7039dd6c54021271073bad8a802e46019f211b1885d8c41ceeb62a00b96a81c9d2e3685f3980393a5c6d0be4ec05b4c1ac622ccd01ceeb62a00893b01a030b31675212073bad8a804642e06639e10e9c57c00c849f07c3aac38198e7843a715e6073bad8a80324b00e775b1500648980d09d93bf3699001a564f9206b32f032127c1f0eab1806bb0c43319d5f41ceeb62a00ca0301aec310cc675f503d004267ca8aa00e775b150034f780c4a5590e3ca5d0163d2536c9347402f785919d028e806639e10e9c52e81ceeb62a00d9c701aec310cc672e402eb081cb90a95606639e10e9c52ac1ceeb62a012997839dd6c5401327102e09f90a5128980618ad5389ed4280c4a5590e3ca1c01aec310cc674c90342764efcda68619f211b1888c2f08b2f39e1e4896081c9d2e368615dc073bad8a80367da0e775b150034d0c1ceeb62a00ca5d039dd6c54013249073bad8a802a4420e775b15005c6541ceeb62a008924839dd6c5400516d0cf908d8c40a2b20e775b15004450033e423631068a0067c846c620511804108c57c89876206aa64fca9a520c1ceeb62a00da41839dd6c540194ab0393a5c6d0be99219f211b1885d93c0e4e971b42f9a1839dd6c540173430393a5c6d0c29060e775b150064c580e4e971b42f98b039dd6c540192e403d004267ca862c0e775b150054c581ceeb62a00998b016d306b188b3ed0cf908d8c43ec440e775b15008cc580e043991d312f8019d1155dc6f58c073bad8a803a6900652f6ca61cd3101042315f22620081b3f756d6655cd0393a5c6d0c2bcc069593e481ad31033e4236310eb2c819093e0f8754d30393a5c6d0be9a60e775b1500749881ceeb62a00d9810152ae6ede9b348035d862198ce66819f211b188659641ceeb62a00c9a4067c846c621962c073bad8a80326680e775b15005ccd01ceeb62a00e974839dd6c5401d23f073bad8a803a7ee07a0084cf950d2008f90283f589a401aa993f2a695aa0355327e54d2a8c07274b8da1855180e4e971b42fa7381c9d2e3685f4ec03d004267ca89d807a0084cf950d840b698358c45a440178a36b948348802da60d6311685205e28dae520d0a40c4a5590e3ca1481862b54e27b48803297b6530e69100618ad5389ed0a40ca5ed94c39a1481aec310cc67429073bad8a804276c07274b8da17caa00e4e971b42f92701c9d2e3685f1f403595c4ff8d23f20484d4e53ab52200a50dc30c4e9ea01072fdb1cc142402a55cddbd366f406639e10e9c56940bc51b5ca41a738198e7843a714e7030c56a9c4f69ce0652f6ca61cd39c0bf7113043faa58178a36b94834ec0331cf0874e29d80618ad5389ed3b00ca5ed94c39a7601b92b9ce06359603d004267ca8b2207a0084cf9514280e4e971b42fa85011f20507ebb348035d862198cea7806e4ae73818d4f00d761886633a878178a36b94835190355327e54d2a3c07274b8da17d4780bc51b5ca41a6201862b54e27b46002ef31ee59165000618ad5389ed48c0d54c9f9534a9401c9d2e3685f5280355327e54d2ba40e775b15005c50033e4236310b88c01b92b9ce0635eb073bad8a806e28006aa64fca9a57840e4e971b42fad28208462be44c43d04108c57c8984ba19f211b1881d4501ceeb62a0129db039dd6c540452850cf908d8c422af019f211b1886555433e4236310fb0c012135394ead37003297b6530e66e007274b8da17cdc01ceeb62a0159b8039dd6c5401d370073bad8a801e6e00e775b150074a8c1042315f22611f839dd6c5402523f073bad8a802647e07274b8da17ca8c1ceeb62a00c9518
 | 5=>0x39dd6c5402d1db073bad8a80523b60e775b15009c76c1ceeb62a0148e1039dd6c540351720331cf0874e2ae606bb0c43319d74833e4236310bab981e802133e542a8035d862198ceae606424f83e1d54501ceeb62a009a4401aa993f2a6956902da60d6311696a05fb889821fd2201ceeb62a0079e7839dd6c5400f31602fdc44c10fe8ca0e775b15007ced80bf7113043f968017ee226087f38e02fdc44c10fe4e20e775b15007d2ac1ceeb62a007981067c846c62216220248a92d115265e19f211b1882d5a41ceeb62a015a5581c9d2e3685f4650cf908d8c42ab900e775b1500551941ceeb62a0099f681c6b3862e711d60355327e54d27ee0e775b150044c1c1042315f22610b839dd6c540114ab073bad8a80467da06639e10e9c519433e42363109ae4039dd6c54025465073bad8a80268ca0e775b15004cc080cc73c21d38a0f839dd6c5401341f073bad8a80265a00635d20ef9dd2ac1ceeb62a00ea55818d7483be7732f02f785919d028ca19f211b1888d89c0e4643780318eb01a564f9206b51902f785919d0283e05ef0b233a04b400f401099f2a20f839dd6c5401b41f03d004267ca84560e775b15006cb401ceeb62a0159c701c9d2e3685f212073bad8a804295605ef0b233a04fb41ceeb62a010915839dd6c5402b27102469444415665e0e775b15005cc1c0e4e971b42f96a839dd6c540174b5073bad8a802e7300488feb6e2e4cd01ceeb62a01196a839dd6c5402327602da60d6311658206424f83e1d56f80d09d93bf36af301a13b277e6d4c40342764efcda67c06639e10e9c57480d09d93bf36ae901a13b277e6d5730cf908d8c436c620684ec9df9b57200e4e971b430ad78194bdb298735dc073bad8a803692e06bb0c43319cd0c0e4e971b430afa839dd6c540193fc035d862198ce90606bb0c43319d6f833e42363111b1d867c846c621763b073bad8a802e9740e775b150064ec41ceeb62a00c97e839dd6c5401938e02bd3c1ac52e686059ff0943a3d1f80af4f06b14ba26015e9e0d62973ed0cf908d8c44ac44057a78358a5ccbc0d761886633a5581a13b277e6d569073bad8a803e65e0593731f5294b040956fc1ba529a181a564f9206b5dc034ac9f240d6afa069593e481ad2e80d2b27c903599c819d1155dc6f569033a22abb8de95606639e10e9c56f80bc51b5ca41a6481aa993f2a694c90355327e54d268606aa64fca9a52e80bf7113043fa6481b3f756d66558c0367eeadacca99206cfdd5b5994d0c0d9fbab6b32aee01b3f756d66557d0367eeadacca97406cfdd5b5994ce41ceeb62a00d8fc839dd6c540171bd0355327e54d29560e775b15006cf3c0ce88aaee37adf039dd6c5401b460073bad8a801a7620e775b15006cbf40e4e971b430a6481c9d2e368613430393a5c6d0c265e19f211b1888d93c33e4236310bb11039dd6c5402d4ab073bad8a802e65e0e775b15006520c0e4e971b43098b039dd6c5402d483073bad8a801a71c0e775b150034d481ceeb62a00d959039dd6c540194380393a5c6d0c25c807274b8da1854b40e4e971b430959039dd6c540192b202b72ff5093268605b4c1ac622ccbc0c100c1a03ea5581e802133e542e4073bad8a802a5c807a0084cf9514b41ceeb62a00a959039dd6c540193a70393a5c6d0c250007274b8da1850180ccf8fc523e91081e802133e5440603d004267ca84420674455771bcd0c0ce88aaee37a9681255f0af0a73430304030680fa6860608060d01f4a000f401099f2a140019093e0f875348073bad8a801e82006424f83e1d52c00e4e971b42fab7067c846c621d62c073bad8a801e7e40e775b150074cd01ceeb62a00799a039dd6c5401d2760cf908d8c436cb20e775b15006d34c0f401099f2a2e6867c846c621b62c073bad8a803696006424f83e1d52340c849f07c3a98d839dd6c5401d31b073bad8a801e6360674455771bd7201ceeb62a00da32867c846c622562c073bad8a80324ec06bb0c43319d7201ceeb62a00c98d839dd6c54019302032127c1f0eab2c0674455771bd6581042315f226221019093e0f87553704108c57c89856e19f211b1885d9640e4e971b42fa58067c846c622362c0cf908d8c42ec5804c90276528ccd00c849f07c3a9428208462be44c28502eb081cb92650a19f211b188b43c79ceeb62a01988f714a1b86189d31b02da60d6311678a05b4c1ac622cd980c4a5590e3c9e281862b54e27b3c5035d862198ce6cc06aa64fca9a4d9833e4236310ca85039dd6c5402b35c073bad8a80426b80e775b1500851a81ceeb62a010a08039dd6c5401b4e2073bad8a80229c40480ab139abcde8092af85785798d839dd6c54023424073bad8a80466c20484d4e53ab50b80843e72355fa17014a1b86189d4830331cf0874e2b9a06252ac871e55e00d09d93bf36abc01a13b277e6d5a5031ae9077ceeafa07274b8da17d6d00ca5ed94c39ae40194bdb2987357302da60d631167f806aa64fca9a48700e4e971b42f90e01aa993f2a6958203725739c0c6b7c05b4c1ac622d16c1ceeb62a0218a3511c00f344b73bb073bad8a805a1e3c652f6ca61cd2fc33e42363109a8a067c846c62451400cf908d8c42eadc19f211b1883d5b833e4236310cadc8
 | 6=>0x167fc250e8f4b5029cb4da2d388c0058f494db24d1800b3fe128747a30011d0b67acb543302168efc6d7c7bc0488feb6e2d4cd0091a5111055a19812e876ceaa44330246944441567bc053969b45a710cc0b1e929b649a198163d2536c9340b029cb4da2d387bc058f494db24cf78091a51110559c4814e5a6d169c38902c7a4a6d926712053969b45a70cd00a429a41c5596f814e5a6d169c2df0304030680faabe05d6103972154280c100c1a03ea9901894ab21c795870312956438f2abe06424f83e1d557c0cc73c21d38ac38198e7843a7155f0342764efcdaabe06252ac871e54c80d09d93bf36a9901704fc852894dd02e09f90a51296a05ef0b233a052d40b827e42944a4401704fc8528946002f785919d0291006252ac871e53740c4a5590e3ca5a8198e7843a714dd0331cf0874e296a06bb0c43319d61c0d761886633aaf81704fc8528943302f785919d0286605c13f214a24f780bde16467409ef01894ab21c794330331cf0874e286606252ac871e4f780cc73c21d389ef01704fc8528938902e09f90a51266806252ac871e4e240c4a5590e3c99a01aec310cc67433035d862198ce7bc07274b8da17cf780f401099f2a1ef01aec310cc673890393a5c6d0be71207a0084cf950e240b827e4294496f81894ab21c792df0312956438f25140646795581e48d40d76188663396f81c9d2e3685f2df03d004267ca85be06bb0c43319c8d40e4e971b42f91a81c9d2e3685f1e0073bad8a80528c00e775b1500a4ed81ceeb62a004a6e839dd6c54023433073bad8a80468160e775b15006d0cc1ceeb62a00d9c4839dd6c54011433073bad8a80227bc0e775b150044e241ceeb62a01696f839dd6c5402d2b7073bad8a805256e0e775b1500b4a281ceeb62a016931039dd6c5403d10e073bad8a806a3160e775b1500d458c1ceeb62a00d96f839dd6c5401b2b7073bad8a80225be0608060d01f53c40ab8c0c1a4d1ec81820183407d49203810e6474c4b540674455771bd52c0e043991d312a5819d1155dc6f49203810e6474c49240674455771bcf640e043991d311ec839dd6c54029492073bad8a80527b20e775b1500a4dfc1ceeb62a014990039dd6c54029267073bad8a802a4ce0652f6ca61cd3c40bf7113043fa490194bdb298734920367eeadaccaa9606cfdd5b59952481ceeb62a013a49039dd6c54019492073bad8a804241a0e775b15006499c0c100c1a03ea4401571818349a43302da60d631168660608060d01f50cc0d54c9f9534a9901c087323a62532033a22abb8de9ba0674455771bd2200e043991d3126e81c087323a62488033a22abb8de86607021cc8e9890cc1ceeb62a014a6e839dd6c5403f10e073bad8a80623700e775b150054a28093b9f9e15a98601234a2220ab42e0246944441567d0053969b45a711d00b3fe128747a3a014e5a6d169c42e029cb4da2d387d0048d288882ace74093b9f9e155986014e5a6d169c39d02c7a4a6d92673a05c13f214a2525c0b827e42944a3a017bc2c8ce814ba02e09f90a51285c05ef0b233a050b80b827e429449f4017bc2c8ce813e80312956438f28e806639e10e9c51d00c4a5590e3ca170198e7843a7142e02e09f90a51273a05c13f214a24d5c0b827e4294498601894ab21c7939d0331cf0874e273a06252ac871e4c300d761886633a3a01aec310cc6742e035d862198ce7d007a0084cf9512e80f401099f2a23a01c9d2e3685f3e803d004267ca885c07a0084cf950fa00d7618866339ce81aec310cc67357035d862198ce61807274b8da17ce740f401099f2a1ce81c9d2e3685f30c03d004267ca861805e28dae52249ec0c4a5590e3c93d81e802133e5427b03d004267ca83d40e775b1500a52e81ceeb62a014a3a039dd6c540293e8073bad8a805278a0e775b1500a4e741ceeb62a0149bd039dd6c5402d334073bad8a80526ae0e775b1500b4c301ceeb62a014974839dd6c540292a3073bad8a80468e80e775b15008d0b81ceeb62a0119f4039dd6c5401b42e073bad8a80367d00e775b15005cfa01ceeb62a008a17039dd6c5402339d073bad8a80466f40e775b15008cd5c1ceeb62a00f99a039dd6c5401b39d073bad8a802e73a0e775b15006cd5c1ceeb62a00b9ab839dd6c5402330c073bad8a80465d20e775b15008ca8c1ceeb62a00f951839dd6c5401b30c073bad8a802e6180e775b150044e741ceeb62a008986039dd6c54027258073bad8a804e46a0e775b1500a471c1ceeb62a01e8898167fc250e8f2c1035d862198ce6f407274b8da17cde80f401099f2a1bd01894ab21c792c103d004267ca83b60e775b1500b4de81ceeb62a0169a4039dd6c54029348073bad8a805a62c0e775b1500b4b901ceeb62a014972039dd6c540292ad073bad8a80525280e775b15009c9881ceeb62a018909039dd6c54029244073bad8a805a3f20e775b1500a47e41ceeb62a0138fc839dd6c54017348073bad8a803e62c0e775b15007cb901ceeb62a00f956839dd6c540172ad073bad8a802e5280e775b150054a501ceeb62a00a93d839dd6c5401f244073bad8a803a4240e775b1500549101ceeb62a00a91d039dd6c54019212073bad8a807224e0e775b1500c476c1ceeb62a01a8d48
 | 7=>0x18d7483be772e40393a5c6d0be5c807274b8da17c8e81ceeb62a012972039dd6c5402523a073bad8a803a5c80e775b150074a3c1ceeb62a007972039dd6c5400f28f073bad8a803a4740e775b15005c8e81ceeb62a00791d01234a2220ab3d402f785919d02a0a05c13f214a251bc0c4a5590e3ca8281894ab21c7946f02e09f90a5127a806bb0c43319d4140d761886633a3781e802133e54505035d862198ce7a805c13f214a24a780d76188663394f039dd6c54029424073bad8a80527a80e775b1500a4bb81ceeb62a008a37839dd6c540233d4073bad8a80367a80e775b15008cbb81ceeb62a0089ea039dd6c5402d29e073bad8a80524100e775b15008ca781ceeb62a00d94f039dd6c5401b253073bad8a802253c05cdbc962a1d1bc08f0aee0b599ea0160b2f632953d402dc75bf012a53c0635d20ef9dd4140d54c9f9534a82818d7483be7746f031ae9077cee7a80e775b1500951bc1ceeb62a012a12039dd6c5401d4ba0cf908d8c41ea0a0e775b1500751bc1ceeb62a0129ea039dd6c54025389073bad8a804a5dc0e775b150074f501ceeb62a0079c4839dd6c5401d2ee073bad8a802e5dc0e775b15003cbb80c6ba41df3b94f01c9d2e3685f29e0393a5c6d0be4100e775b150094a781ceeb62a012929839dd6c5402d208073bad8a803a53c0e775b15005ca781ceeb62a00794f039dd6c5400f253032127c1f0eaa4606424f83e1d53c40d2b27c9035ac101a564f9206b523034ac9f240d69e207274b8da1856080e043991d31291817ee226087f4bf032127c1f0ea97e069593e481ad2fc0e043991d3125f81c9d2e3685f4600cf908d8c44ac2619f211b1888590033e4236310ab200208462be44c55a0cf908d8c42ebc219f211b1882d7840911fd6dc6399b467c846c620b5b90cf908d8c42ead219f211b188458240e4e971b430ab9839dd6c5402d1ef073bad8a804a3de05e28dae520d2fc33e4236310ca9901234a2220ab44c02e09f90a51279406252ac871e51300b827e429449a401aec310cc673ca0393a5c6d0be7940631a83d5a249100d761886633922039dd6c5402944c073bad8a80468980e775b15006d1301ceeb62a0119e5039dd6c5401b3ca073bad8a80228980e775b150044f281ceeb62a0089220143e74a8eab2e40312956438f2ac806639e10e9c56300c4a5590e3ca9b81704fc852894e202e09f90a51291a06252ac871e53880b827e429449c701c9d2e3685f3e3035d862198ce71c0e775b15008cf8c1ceeb62a00d9f1839dd6c5402338e073bad8a80227c605c13f214a24b901ceeb62a01191d039dd6c540112e4073bad8a802251e0e775b1500448e80b4834cbb5395901234a2220ab39802e09f90a51273006bb0c43319ce601ceeb62a01697c039dd6c5402d2c1073bad8a805a51e0e775b15008ccbc1ceeb62a011960839dd6c5401b2c1073bad8a803651e0e775b15006c96008f0aee0b599cc018d7483be773980393a5c6d0be5820e775b150094b041ceeb62a016910839dd6c54025221073bad8a80424420e775b150074e601ceeb62a00e960839dd6c5401d221073bad8a804a3d406bb0c43319cb041ceeb62a01a8be039dd6c54023249073bad8a804e141d9f211b188340d69ceeb62a01c8aa010b477e36be43802168efc6d7c7b2058f494db24d2480b1e929b649a328163d2536c93438029cb4da2d386fe04957c2bc2acc800d09d93bf36aeb81894ab21c7957d0331cf0874e2b5406639e10e9c55f40bde1646740a8f017bc2c8ce814f10312956438f29e206639e10e9c53c40d761886633ad501aec310cc6754b035d862198ce9e205c13f214a252480bde1646740a49017bc2c8ce814380312956438f292406639e10e9c52480cc73c21d38a1c01704fc852893d902e09f90a5126fe06252ac871e4f640c4a5590e3c9bf81aec310cc67492035d862198ce7b206bb0c43319cdfc0e4e971b42f9bf839dd6c540174dd073bad8a80229880e775b15008d2481ceeb62a008a49039dd6c540233d9073bad8a80466fe0e775b15006cdfc1ceeb62a0089ec839dd6c5401137f02e09f90a51264006252ac871e4c800bff64d384493381894ab21c79267035d862198ce64007274b8da17cb180d76188663393381c9d2e3685f20d073bad8a805a5e60e775b1500b4a641ceeb62a016933839dd6c5402d23a073bad8a80466400e775b150044c801ceeb62a008933839dd6c5403d127073bad8a806a2a8040c1825eb24f640bc51b5ca41a788116e61562ba3d902da60d631167b204957c2bc2e4c800b698358c45990017fec9a708b2670342764efcdab5406cfdd5b59956a80d09d93bf36aa581a13b277e6d4f1030c56a9c4f69240618ad5389ed0e00d09d93bf36a4901a13b277e6d438030c56a9c4f67b20684ec9df9b4f641ceeb62a013a1c039dd6c5402737f073bad8a803e9240e775b15007d0e01ceeb62a007a49039dd6c5401f3d9073bad8a802e7b20e775b15007cdfc1ceeb62a0079ec839dd6c5400f37f030c56a9c4f664007a0084cf95099c0f401099f2a106839dd6c5401f320073bad8a802e6400e775b15007cb181ceeb62a00f933839dd6c5400f267073bad8a805e35c048d288882ad22009743b675522440
 | 8=>0x67c846c621b0912cf908d8c4220e159f211b188656941042315f22626c0165e73c3c9147e02cbce7879227ee05e28dae520d1f80b2f39e1e489b801830bf7aa9125d03297b6530e68fc06cfdd5b59951f80ca5ed94c399fb81c9d2e3685f47e03297b6530e64ba07274b8da17c9741ceeb62a015a3f039dd6c5402547e073bad8a804a87a0e775b150094fdc1ceeb62a015997839dd6c5402b2e9073bad8a803a8fc0e775b15003d1f81ceeb62a0079fb839dd6c5400f2e9073bad8a80564ba0e775b1500949741ceeb62a01590e039dd6c5402521c073bad8a80663200e775b1500749741ceeb62a00e90e0165e73c3c9141a02ac4bcc855a5a005979cf0f244b400b26e63ea4f9608194bdb2987356403297b6530e68340652f6ca61ccdd40e4e971b42fa0d01c9d2e3685f375073bad8a803a9b019f211b1885d45033e4236310ba76067c846c62134ec0cf908d8c41ea280e775b15003d2fc1ceeb62a00ea0d039dd6c5400f41a073bad8a803a6ea0e775b15003cdd40ca5ed94c39968039dd6c5401d2d0030c56a9c4f6abe0618ad5389ed2840c315aa713d9f401234a2220c332a024694444156654058f494db24cca80c315aa713d99501c9d2e3686155f0393a5c6d0c294207274b8da184fa033e4236310cb0c067c846c62195be0cf908d8c41ac3019f211b188356f833e42363109aaf867c846c62135000cf908d8c41aabe19f211b188354001042315f226223839dd6c540254a1073bad8a804a7d00e775b1500652841ceeb62a006a50839dd6c540193e8073bad8a801a7d007274b8da184ca81ceeb62a00c995039dd6c5400d32a073bad8a80324e205ac6e091a34fa00c4a5590e3ca5081b3f756d6654a10273d11c554265406252ac871e4ca80f401099f2a2af81e802133e544a10cf908d8c44ac3019f211b188558601ceeb62a0059f401e802133e5432a073bad8a802a6540e775b15002cca80ce88aaee37ab20163d2536c9341a030c56a9c4f6834058f494db24cb400c315aa713d96801c9d2e368614bf0393a5c6d0c283407274b8da184dd41ceeb62a00fa37867c846c620d514073bad8a801a97e0e775b1500950681ceeb62a0129ba839dd6c5401941a073bad8a801a8340e775b150064dd41ceeb62a0069ba81c9d2e368612d0073bad8a804a5a00e775b150064b400bc51b5ca41a6e812135394ead3b602e8f333e5225140652f6ca61cd3740ca5ed94c39a260194bdb298733b60393a5c6d0be76c0e775b15009525c1ceeb62a015a00839dd6c5400f4dd073bad8a80566400e775b150074ed81ceeb62a00e9900194bdb2987328a073bad8a80565140e775b1500ac9101ceeb62a0158fc839dd6c5401d28a073bad8a801e5140618ad5389ed3740c315aa713da260163d2536c933b6030c56a9c4f676c05d1e667ca4ca280e4e971b430a6e81c9d2e3686144c0393a5c6d0c276c0e775b1500953741ceeb62a012a00839dd6c5401f401073bad8a801a898082118af9130dac1ceeb62a0129b5839dd6c54025320073bad8a803276c0e775b150034ed80e4e971b430945039dd6c5402528a073bad8a80325140e775b15004c91033e4236310bad2867c846c62135a50cf908d8c422b4a19f211b1883d69433e42363105ac6067c846c620b56e0cf908d8c426adc19f211b1885566c33e4236310cabc067c846c62195690cf908d8c42eb3619f211b1884d66c0c100c1a03ea5081820183407d3e80393a5c6d0be94219f211b1889d86033e42363111b0c01820183407d32a0393a5c6d0be6540e775b15007cca81ceeb62a015986039dd6c5401d30c073bad8a801e6180e775b15005ca8c1ceeb62a007951839dd6c5403317202c7a4a6d9266e007274b8da184dc01ceeb62a01e884839dd6c54025370073bad8a804a6180e775b150064dc01ceeb62a00c986039dd6c5400d370073bad8a801a6180e775b1500648fc0ca5ed94c39951839dd6c5402b20802da60d6312654607274b8da184a8c1ceeb62a0188de839dd6c5402d1d102e6de4b150e8980582cbd8ca54d200c6ba41df3ba26018d7483be77348031ae9077cee48807274b8da17c9101ceeb62a0129a4039dd6c540252c6073bad8a803a8160e775b150074f281ceeb62a00e9c4839dd6c5400f3ca073bad8a803a58c0e775b15009480c33e42363108942839dd6c540291ef073bad8a80463de05ef0b233a051300f401099f2a1e5039dd6c5402744c073bad8a804e7940e775b150064f281ceeb62a0139a4039dd6c54027307073bad8a804258c0e775b15009ca141ceeb62a010942839dd6c54019307073bad8a803258c0e775b15004cb181ceeb62a009942839dd6c5401326703d004267ca84880e775b1500849101ceeb62a010913039dd6c5401d226073bad8a804e40605cdbc962a1d3880b0597b194aa1c0160b2f6329538e02c165ec652a5c80635d20ef9dd4dc0d54c9f9534a9b818d7483be774e20355327e54d29c40635d20ef9dd0e00c6ba41df3b9c7039dd6c5402548d073bad8a803a9c40e775b1500950e01ceeb62a0149dd839dd6c540253e3073bad8a805271c0e775b1500a4d981ceeb62a0129c7039dd6c54025366073bad8a803a8700e775b150074e381ceeb62a00b9c70
 | 9=>0x39dd6c540193cf035d862198ce62c06bb0c43319d1801ceeb62a00ca3001aec310cc672fd020e5fb639827f80484d4e53b04ce40e4e971b430abe81c9d2e368614ba0393a5c6d0c26720e775b1500649ec1ceeb62a00b9400113ec826abb3fc032127c1f0ea9740484d4e53aecce41ceeb62a016942819d1155dc6f47402426a729d666720484d4e53ab51a80909a9ca756a03012135394ead3430cf908d8c442c9e0e775b1500ad3240e4e971b430adf01c9d2e368614600393a5c6d0c25fa0684ec9df9b4b900d09d93bf36a96839dd6c5401b3f2073bad8a80326a419f211b1889593c1ceeb62a00993101704fc852894ab0312956438f295605c13f214a24fb40b827e42944997819093e0f87553c030c56a9c4f69560618ad5389ecfb40c315aa713d997839dd6c5401126203d004267ca85640e775b15008cac81ceeb62a00698b01a13b277e6d40602e09f90a51290606252ac871e53240b827e429449d3812adf8374a5406023e40a0fd6282007274b8da17d0400b1e929b649a08019d1155dc6f546032127c1f0ea9d806bb0c43319d5180c849f07c3a9ea01a13b277e6d4e20342764efcda74e0684ec9df9b4a001ceeb62a0208b6d12adf8374a53bb024abe15e14e97404957c2bc29cce40ce88aaee37a5d019d1155dc6f339024abe15e14e95604957c2bc29ccbc0ce88aaee37997818d7483be7758c031ae9077ceea5a05286e186274d0c0d54c9f953499c819093e0f8753020cf908d8c446cb206aa64fca9a4cbc0ce88aaee37a9e019d1155dc6f483033a22abb8de62c0674455771bcbf40d54c9f953498b010e1d7776bd438023801e6896e85c047003cd12dd07c08312b35961a0301862b54e27b4c9023a16cf596a87004742d9eb2d50180901562735a9a1839dd6c5402d4c9033a22abb8de5c806aa64fca9a50e00d54c9f9534972039dd6c540193f20cf908d8c426c9e055c6060d2691300adcbfd424c9f6815b97fa849932f0cf908d8c44ec4405b4c1ac622d1301ceeb62a01193881820183407d3ed0304030680fa65e0e775b15006ce9c0ce88aaee37a03039dd6c54015249024abe15e14e80c0674455771bd3880ce88aaee379d3819d1155dc6f280073bad8a8076297ce775b15007534c0b2f39e1e48a080194bdb2987359603297b6530e69a60652f6ca61ccd200d9fbab6b32af3067c846c621d645073bad8a801e8020652f6ca61cccf81ceeb62a00e99f039dd6c5400f33e073bad8a803a50006bb0c43319d7340ca5ed94c39a580194bdb29873334033a22abb8de9a60674455771bcd200ce88aaee37ac3819d1155dc6f4c4033a22abb8de67c0e775b150034cf809cf44715509a401a564f9206b4d3034ac9f240d669006424f83e1d51080c849f07c3a9d6019d1155dc6f4b0033a22abb8de6680e775b150034cd00d2b27c9035a58019093e0f875546032127c1f0eab900e775b1500751941ceeb62a00e981019d1155dc6f48d073bad8a803691a0e775b15006cc6c0d761886633a69839dd6c540194d302bd3c1ac52e69006cfdd5b59956580d9fbab6b32a6981b3f756d665348035d862198ce9600e775b1500cd2c008397ed8e60a0801894ab21c794d3023e40a0fd8269007274b8da1856580e4e971b430a6981c9d2e368613480393a5c6d0c26360e775b1500649881ceeb62a00c929839dd6c5401d442033a22abb8de8840e775b15006d1080ce88aaee37974839dd6c5401b2e9073bad8a803647e0e775b150074adc1ceeb62a00e90b81aec310cc672e9073bad8a80325d20e775b150064adc08f90283f589f90152ae6ede9b3f202447f5b716266804c90276528d144099204eca519f90167fc250e8f3f203d004267ca896019f211b188558b01ceeb62a00b98d8175840e5c8534802c7a4a6d92669005d610397214a140e4e971b42f942839dd6c54039140a2eb081cb90a5820e775b1500bc497099204eca519a401b92b9ce0635a00367eeadaccab4a06e4ae73818d6940f401099f2a2d281e802133e544e703d004267ca8a8c05e28dae520d0900c4a5590e3ca1201862b54e27b42402a55cddbd3663605b4c1ac622cd840d761886633a1201e802133e543c00355327e54d27800618ad5389ecd981ceeb62a010a5d039dd6c5402d35c0cf908d8c422a6e19f211b188454f00a50dc30c4e9bd039dd6c54023483073bad8a80467800e775b15006d0a40a50dc30c4e9e781aa993f2a6924e035d862198d23e806aa64fca9a494c0a957376f4da44039dd6c5402b2ad073bad8a804255a0e775b1500bc6a409015627357a12014a1b86189d42402da60d6311660406639e10e9c56800c849f07c3aabc0198e7843a715460312956438f29ce0618ad5389ed5180ca5ed94c39aa3016d306b188b4ec0312956438f29d806e4ae73818d64408312b359659db01b92b9ce0635cd03725739c0c6ba406e4ae73818d7700bc51b5ca41a3001aa993f2a694bf0355327e54d28ca06aa64fca9a50040e4e971b42fa00816d306b188b39d02da60d6311667c05b4c1ac622cb7c0dc95ce7031af3039dd6c5402f1c2073bad8a805e38e0e775b1500d453c1ceeb62a0198bb839dd6c54039115e73bad8a805a1b6ce775b1500146f40b698358c459ae0
 | 10=>0x39dd6c5400d276073bad8a803a60e05b4c1ac622cb541ceeb62a008a12039dd6c540112d5032127c1f0ea99c06424f83e1d50900c849f07c3a96a839dd6c5401d2d5073bad8a803a4600e775b15003c8c00c849f07c3a9ef039dd6c5401d3de032127c1f0ea5500e775b15003caa00bf7113043fa8501a564f9206b541024cd2feb15262c19f211b188557d433e4236310aaa0867c846c620b541073bad8a802a91005076bad5a7d1300a0ed75ab4f9f6818d7483be77569031ae9077ceea1405076bad5a7ccbc1ceeb62a013a55818d7483be774880283b5d6ad3e62c19f211b1884d7d409593f54454981067c846c62155190cf908d8c416a3205e28dae520d2ac0b0597b194a9f68160b2f6329532f0331cf0874e2a820582cbd8ca54c5833e42363109aa0839dd6c540133cf0cf908d8c422c440e775b15008cf3c1ceeb62a0089e7839dd6c540113160393a5c6d0be42e05b4c1ac622ce600d54c9f95349cc017ab854668b2760355327e54d24ec0e775b15008ce601ceeb62a0089cc0160b2f632953020248a92d115283e055897990aa4b401ceeb62a00aa620161bd6a9a952d00331cf0874e27b205b4c1ac6254a8c33e42363109a85039dd6c540133d9073bad8a80265460e775b15007cfb41ceeb62a0079f6839dd6c5401f488073bad8a803e79e05fb889821fcc580c849f07c3aa55867c846c621d622032127c1f0ea65e0e775b1500749c40c849f07c3aa44039dd6c5401d488032127c1f0ea62c0e775b150074c581ceeb62a00fa32817ee226087f302073bad8a803e4a605fb889821fd3101ceeb62a00fa0f839dd6c5400f37a0248a92d115271c0491525a22a4fb41ceeb62a00a9f6819d1155dc6f41f033a22abb8de71c0e775b15009ce381ceeb62a00f9c7039dd6c5400f2bc073bad8a802e4e20e775b15002cb400bf7113043f960839dd6c5402f1b3034ac9f240d6a8c05ef0b233a05234092af85785598d867c846c62155fa073bad8a805691a0e775b1500552340e4e971b42f98d839dd6c5401531b02564fd51156604059ff0943a3d2c00b58dc12346a5d01862b54e27b53c02cbce78792293805979cf0f24525c0b2f39e1e48a468160b2f6329547e02c165ec652a8e8057a78358a5d1940b1e929b649a3f0167fc250e8f4ab0cf908d8c426c4e06639e10e9c4cbc0d54c9f953490b839dd6c540233f7073bad8a804660e0e775b15002c9d80b58dc12346a55816b1b82468d47e02d637048d1a89805ac6e091a34fb433e42363108b13816b1b82468d32f02bd3c1ac52e60406639e10e9c4c080ab12f321559680161bd6a9a972d00304030680faa7806252ac871e54f033e42363112b13867c846c621d627031ae9077cee91a0635d20ef9dcc6c1ceeb62a010a32817bc2c8ce81302034ac9f240d6a14069593e481acfb40f401099f2a1f6867c846c621b627034ac9f240d64e2069593e481ac8481ceeb62a014997839dd6c5400d32f034ac9f240d68ca069593e481acc081ceeb62a006981039dd6c5402141f073bad8a80226f40e775b150044b400d2b27c9035a0f81a564f9206b2d003d004267ca85a0048d288882acfb41ceeb62a0159f6817bc2c8ce8138e0393a5c6d0c271c05ef0b233a049c40e4e971b43093881c9d2e368613ed0393a5c6d0c24240e775b150084fb41ceeb62a0158f2839dd6c540173f702da60d631168de04a1f9a0aae4c1c33e4236310bae9039dd6c5401746f073bad8a802e77607274b8da17cc1c1042315f226118039dd6c54023230073bad8a80525aa0e775b1500a49d8099204eca519dd8163d2536c9345102c7a4a6d9267e419f211b1884d8b00b1e929b64999a0175840e5c854b002eb081cb90a8a205d610397214fc80d9fbab6b32a58067c846c622162c02eb081cb90a6680e775b15005cba40956fc1ba52a64839dd6c5400d4c90255bf06e94a9880652f6ca61cd7340c315aa713da9681704fc852894c902e09f90a51280c04c90276528cd0c0c849f07c3aadc81704fc852894c402e09f90a51280204c90276528ccf80cc73c21d38aee012adf8374a54ba0342764efcdabb80684ec9df9b55f40d09d93bf36a5d01a13b277e6d3390331cf0874e2bd604ab7e0dd2952d40d09d93bf36af581c9d2e368615d20342764efcda96a0e775b15006d2d41ceeb62a00d9fb839dd6c5400d3f70342764efcda6680674455771bd7980d2b27c9035af301a564f9206b587034ac9f240d667c05d6103972153240a0ed75ab4f9a18198e7843a715b90355327e54d267c0684ec9df9b52ac0d09d93bf36997819093e0f875474035d862198ce50a06bb0c43319c9600d09d93bf36ad781a13b277e6d5500342764efcda92e069593e481ad6bc0d2b27c9035aa801a564f9206b497034ac9f240d664006424f83e1d54b40bde1646740a648152ae6ede9b343035d862198cebb806bb0c43319cce41ceeb62a00c9f681aec310cc6732f0367eeadaccab9006cfdd5b59955a40d9fbab6b32a5581b3f756d66532f0367eeadaccaaa006cfdd5b599525c33e4236310cb04839dd6c540194970367eeadacca6400684ec9df9b54f00d09d93bf36a4181a13b277e6d3160342764efcdab7c0e775b15006cec40d09d93bf3697e8
 | 11=>0x1b92b9ce0635af035d862198ceb2206bb0c43319d5900dc95ce7031ab201062566b2c73b603725739c0c6a6e06bb0c43319d4280c315aa713dab981c9d2e3686151e03d004267ca8af006e4ae73818d7840b698358c459d101aa993f2a69460030c56a9c4f65be06701b85d1cc8700c315aa713d94001aa993f2a6927b03297b6530e6b0e082118af9130be01ceeb62a0128e8839dd6c54027195073bad8a80463a219f211b1886c20eb3e4236310882db1255f0af0a74a602405589cd5e8b605979cf0f2452980a50dc30c4ea2d816d306b188b4a60355327e54d29e20480ab139abcf140d54c9f9534a5301aa993f2a6932a0cf908d8c446d0219f211b188858740ca5ed94c39a9b8194bdb2987350a0355327e54d2ac806aa64fca9a54280b698358c4597c01aec310cc675b9035d862198ceb4a06e4ae73818d6e433e42363111b0e867c846c62290c7e73bad8a802646a0e775b15003c9241ceeb62a00592e839dd6c5400d249073bad8a80164920e775b1500249c41ceeb62a003938839dd6c5400925d073bad8a800e4ba0e775b1500249241ceeb62a003924839dd6c54005271073bad8a800250a0e775b15000c9c41ceeb62a000938839dd6c5400125d073bad8a80064920e775b1500049241ceeb62a004906839dd6c54001235073bad8a80064420e775b15000c8341ceeb62a0068de839dd6c540031e5073bad8a800637a0e775b15000c65433e423631018ac867c846c620314002405589cd5e6b806aa64fca9a4d7033e42363108835239dd6c5403d147e73bad8a806a239ce775b1500b4421b3e4236311486e367c846c621b09eacf908d8c416af019f211b1884578433e4236310baaf81b92b9ce0635f00cf908d8c42ec300e775b1500dc5b41ceeb62a0158e3839dd6c5402f19f073bad8a805a33e07274b8da17d3600f401099f2a26c039dd6c540274d80cf908d8c42ea6419f211b1885d47833e4236310ba82867c846c62174f10cf908d8c426a640e775b15006536033e42363106a99012135394ec933e030c56a9c4f6ac807274b8da1855900e043991d312b2067c846c62115140cf908d8c4229d80e775b15004d36033e42363106ab20208462be44c3a2073bad8a803e8340e775b15007cf281042315f226192839dd6c540253250cf908d8c42eb5419f211b1883568033e42363106ab4867c846c620d5500cf908d8c40eb4a19f211b1885569433e4236310aac6067c846c621358c0cf908d8c42aafa19f211b1884d5f433e4236310aab7067c846c621555f0cf908d8c42eaa019f211b1885554033e42363108ab7067c846c62115500cf908d8c41eaa019f211b1882563033e42363104ab7067c846c620b5500cf908d8c412aa019f211b1883d6a833e42363105ad5067c846c621956e0cf908d8c432abe19f211b1886554033e4236310caa0867c846c620756e0cf908d8c422b7219f211b188555e033e4236310aaaa867c846c62135b90cf908d8c426af019f211b1884d55433e42363107adc867c846c62075b9073bad8a801e4b00657209c09f48ac0e4e971b430915839dd6c540271ef073bad8a80423c019f211b1883d4c833e42363112aff867c846c6223609032b904e050a4560684ec9df9b48ac0e4e971b42f915839dd6c5402b20d0393a5c6d0c2a6419f211b1886574833e4236310cac1067c846c62135d20cf908d8c426bc207a0084cf9516e40b26e63ea4a9608194bdb298735a003810e6474c4bae07021cc8e9896800ca5ed94c39ad781aa993f2a695af0cf908d8c422b5e19f211b1889590033e4236310eb20019d1155dc6f22b02f146d72906a5005fb889821fd4c80bc51b5ca41a7d81862b54e27b53203297b6530e6a6406e4ae73818d4c80dc95ce7031a5f81e802133e544bf073bad8a805297e082118af913146433e4236310ca8c867c846c62155320cf908d8c4329f619f211b188553ec1ceeb62a010a5f867c846c62115320cf908d8c412a640e775b1500452fc33e4236310fb04867c846c62156090cf908d8c42ab4019f211b1883582433e4236310b850067c846c62170780cf908d8c4320ce59f211b1884c139b3e4236310883c067c846c620d0500cf908d8c41e07bd9f211b1882c0b5b3e4236310283c067c846c62090252cf908d8c40e039d9f211b1880c14033e4236310280a567c846c62030140cf908d8c40202805d61039721539c0b0597b194aa378132409d94a345602cff84a1d1e94205d6103972152d40b3fe128747a2b0132409d94a33f7030c56a9c4f666819f211b1889581033e4236310fb18867c846c6215631073bad8a802a96a0e775b150054fdc1ceeb62a00a99a01862b54e27b46f0264813b294660e0e775b1500551bc0f401099f2a183839dd6c54015307073bad8a802e8480545c7b7328cb541ceeb62a00aa1201e802133e542d5073bad8a802a5aa05b097dac28caa00f401099f2a28a039dd6c540153de073bad8a802a55005e28dae520d2d40b698358c45a2b039dd6c540234b502da60d6311660e0674455771bd5cc0c849f07c3aa5a819093e0f8753f70cf908d8c44ac6219f211b188758c41ceeb62a00ea5a819093e0f875334032127c1f0ea4ec0e775b15003c9d80d54c9f953499a0
 | 12=>0xd9fbab6b32ad0016d306b188b48302f146d72906906059ff0943a4cadc0c4a5590e3ca418198e7843a71483030c56a9c4f69060652f6ca61cd20c0b698358c459e001255f0af0ad31b0312956438f27800484d4e53ab4de80c4a5590e3c9b081862b54e27b3c0030c56a9c4f66c206252ac871e4d980e4e971b42fa2b01255f0af0b731b035d862198ce78006bb0c43319cd840d54c9f95349b081c9d2e368614290cf908d8c432b2219f211b1886541433e42363107abc067c846c620f4f10cf908d8c422a1419f211b1885d70c33e42363108ae1867c846c62115730cf908d8c422ba40e775b1500451a81ceeb62a00d9ae067c846c62115dc0cf908d8c422bd60e775b1500b4d981ceeb62a00d9e2839dd6c5401b36602a55cddbd3679e058f494db24d0a40b698358c459540152ae6ede9b42902f146d7290655005b4c1ac622cab40909a9ca756a1481894ab21c792ad030c56a9c4f66040618ad5389ecaa00b1e929b649a41812135394ead4830312956438f249c062100f6d1ec9380ca5ed94c3992701894ab21c79253030c56a9c4f64a60421f391aafcf3c0843e72355fa1481aec310cc672ad020820fbc59279e06bb0c43319c9380d7618866338fc81aec310cc672530355327e54d255a06aa64fca9a4aa009015627357a44039dd6c5402b253073bad8a80563fc0e775b1500ac9601ceeb62a010929839dd6c540211fe073bad8a805e3480480ab139abcf3c092af857853a3f01202ac4e6af483020e5fb639827d006424f83e1d56800c4a5590e3cab981a13b277e6d5a0031ae9077ceeaf005fb889821fd5180bc51b5ca41a8a016d306b188b4e70312956438f2a8c06252ac871e54640cc73c21d38a8c81894ab21c7951e035d862198cebd606cfdd5b59957ac0d761886633ae18
 | _=>0
def aeX(x:ℕ):ℕ:=
 (gT6 ((x >>> 8)%16) >>> (59*(x%256)))%576460752303423488
def single(code e k l r:ℕ):ℕ:=
 code+(e <<< 59)+(k <<< 105)+(l <<< 155)+(r <<< 225)
def pair(e k f m l r s t:ℕ):ℕ:=
 single 327992378077781144 e k l r +
  (single 385890550491551040 f m s t <<< 295)
def da(x:ℕ):ℕ:=
 single (aeX x) ((x >>> 12)%1099511627776) ((x >>> 52)%68719476736)
  (((x >>> 88)%262144)*1000000000000) (x >>> 106)
def db(x:ℕ):ℕ:=
 single (aeX x) ((x >>> 12)%68719476736) ((x >>> 48)%549755813888)
  (x >>> 87) (x >>> 87)
def dc(x:ℕ):ℕ:=
 let a:=((x >>> 141)%524288)*1000000000000
 let b:=x >>> 160
 pair (x%2199023255552) ((x >>> 41)%536870912) ((x >>> 70)%1099511627776)
  ((x >>> 110)%2147483648) a b a b
def dd(x:ℕ):ℕ:=
 single (aeX x) ((x >>> 12)%1099511627776) ((x >>> 52)%549755813888)
  ((x >>> 91)%590295810358705651712) (x >>> 160)
def de(x:ℕ):ℕ:=
 pair (x%2199023255552) ((x >>> 41)%268435456) ((x >>> 69)%549755813888)
  ((x >>> 108)%536870912) ((x >>> 137)%590295810358705651712)
  ((x >>> 206)%590295810358705651712) ((x >>> 275)%590295810358705651712) (x >>> 344)
def tdd(p q:ℕ):giO:= .pay (.one (dd p) (dd q))
def tde(p q:ℕ):giO:= .pay (.one (dd p) (de q))
def ted(p q:ℕ):giO:= .pay (.one (de p) (dd q))
def tee(p q:ℕ):giO:= .pay (.one (de p) (de q))
def q0(l r:giO):giO:= .fork 0 l r
def q1(l r:giO):giO:= .fork 1 l r
def q2(l r:giO):giO:= .fork 2 l r
def q3(l r:giO):giO:= .fork 3 l r
def qo:giO:= .skip
end aaa.aeP.gsR
end
end
section
noncomputable section
namespace aaa.aeP.gsR
private def xd(w:ℕ):ℕ:=
 let l:=Nat.shiftLeft (Nat.mod (Nat.shiftRight w 91) 256) 62
 let r:=Nat.shiftLeft (Nat.shiftRight w 99) 62
 single (aeX w) ((w >>> 12)%1099511627776) ((w >>> 52)%549755813888) l r
private def xe(w:ℕ):ℕ:=
 let l:=Nat.shiftLeft (Nat.mod (Nat.shiftRight w 137) 256) 62
 let r:=Nat.shiftLeft (Nat.shiftRight w 145) 62
 pair (w%2199023255552) ((w >>> 41)%268435456) ((w >>> 69)%549755813888)
  ((w >>> 108)%536870912) l r l r
def xdd(u v:ℕ):giO:= .pay (.one (xd u) (xd v))
def xde(u v:ℕ):giO:= .pay (.one (xd u) (xe v))
def xed(u v:ℕ):giO:= .pay (.one (xe u) (xd v))
private def yd(w:ℕ):ℕ:=
 let l:=Nat.shiftLeft (Nat.mod (Nat.shiftRight w 91) 1048576) 50
 let r:=Nat.shiftLeft (Nat.shiftRight w 111) 50
 single (aeX w) ((w >>> 12)%1099511627776) ((w >>> 52)%549755813888) l r
private def ye(w:ℕ):ℕ:=
 let l:=Nat.shiftLeft (Nat.mod (Nat.shiftRight w 137) 1048576) 50
 let r:=Nat.shiftLeft (Nat.shiftRight w 157) 50
 pair (w%2199023255552) ((w >>> 41)%268435456) ((w >>> 69)%549755813888)
  ((w >>> 108)%536870912) l r l r
def ydd(u v:ℕ):giO:= .pay (.one (yd u) (yd v))
def yde(u v:ℕ):giO:= .pay (.one (yd u) (ye v))
def yed(u v:ℕ):giO:= .pay (.one (ye u) (yd v))
end aaa.aeP.gsR
end
end
section
noncomputable section
namespace aaa.aeP.gsR
def vo(l r:gwS):gwS:= .fork true l r
def ho(l r:gwS):gwS:= .fork false l r
def oo:gwS:= .skip
def va(x:ℕ):gwS:= .pay (da x)
def vb(x:ℕ):gwS:= .pay (db x)
def vc(x:ℕ):gwS:= .pay (dc x)
def vd(x:ℕ):gwS:= .pay (dd x)
def ve(x:ℕ):gwS:= .pay (de x)
end aaa.aeP.gsR
end
end
end
section
noncomputable section
namespace aaa.aeP.gsP
open gsR
def Pa(x:ℕ):=va (x%0x2000000000000000000000000000)
def Pb(x:ℕ):=vb (x%0x1000000000000000000000000000000000000000)
def Pc(x:ℕ):=vc (x%0x80000000000000000000000000000000000000000)
def Pd(x:ℕ):=vd (x%0x2000000000000000000000000000000000000000000000000000000000)
def Pe(x:ℕ):=ve (x%0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
def Ra(x:ℕ):=vo (Pa x) (Pa (x >>> 109))
def Rc:=vo oo oo
def Rd(x:ℕ):=ho (Pa x) (Pa (x >>> 109))
def Re(x:ℕ):=vo (Pd x) (Pd (x >>> 229))
def Rg(x:ℕ):=ho (Pd x) (Pd (x >>> 229))
def Rh(x:ℕ):=ho (Pb x) (Pb (x >>> 156))
def Rl(x:ℕ):=vo (Pb x) (Pb (x >>> 156))
def Rr:=ho oo oo
def Ru(x:ℕ):=ho (Pa x) (Pc (x >>> 109))
def Rv(x:ℕ):=ho (Pa x) oo
def Rw(x:ℕ):=vo (Pa x) (Pc (x >>> 109))
def Ry(x:ℕ):=ho (Pc x) (Pc (x >>> 163))
def RB(x:ℕ):=ho oo (Pa x)
def RM(x:ℕ):=vo (Pc x) (Pc (x >>> 163))
def RN(x:ℕ):=ho oo (Pb x)
def RQ(x:ℕ):=vo oo (Pa x)
def RR(x:ℕ):=vo (Pd x) oo
def RW(x:ℕ):=vo (Pe x) (Pe (x >>> 413))
def RY(x:ℕ):=vo oo (Pd x)
def RZ(x:ℕ):=vo (Pd x) (Pe (x >>> 229))
def Raa(x:ℕ):=ho (Pc x) oo
def Rka(x:ℕ):=ho (Pd x) oo
def Rya(x:ℕ):=ho (Pd x) (Pe (x >>> 229))
def RBa(x:ℕ):=vo (Pb x) oo
def RHa(x:ℕ):=ho (Pe x) (Pe (x >>> 413))
def RNa(x:ℕ):=ho oo (Pd x)
def Rwb(x:ℕ):=vo (Pe x) oo
def RGb(x:ℕ):=vo (Pa x) oo
def RIb(x:ℕ):=ho oo (Pe x)
def RVb(x:ℕ):=ho oo (Pc x)
def RAc(x:ℕ):=ho (Pb x) oo
def RCc(x:ℕ):=vo oo (Pc x)
def RZc(x:ℕ):=ho (Pe x) oo
def Rb(x:ℕ):=ho (Ra x) (Pa (x >>> 218))
def Rf(x:ℕ):=ho (Rl x) (Rl (x >>> 312))
def Ri(x:ℕ):=ho (Ra x) (Ra (x >>> 218))
def Rj(x:ℕ):=ho (Re x) (Re (x >>> 458))
def Rm:=ho oo Rc
def Rn(x:ℕ):=ho (Pb x) (Rl (x >>> 156))
def Ro(x:ℕ):=vo (Rd x) (Pa (x >>> 218))
def Rp:=ho Rc oo
def Rs:=ho Rc Rc
def Rt(x:ℕ):=vo (Rg x) (Pd (x >>> 458))
def RA(x:ℕ):=ho (Re x) (Pd (x >>> 458))
def RC(x:ℕ):=vo (Pb x) (Rh (x >>> 156))
def RE(x:ℕ):=vo (Pa x) (Rd (x >>> 109))
def RF(x:ℕ):=ho (Pa x) (Ra (x >>> 109))
def RG(x:ℕ):=vo (Rh x) (Rh (x >>> 312))
def RJ(x:ℕ):=vo (Rg x) (Rg (x >>> 458))
def RK(x:ℕ):=vo (Rh x) (Pb (x >>> 312))
def RO:=vo Rr oo
def RP(x:ℕ):=vo (Pc x) (Ry (x >>> 163))
def RS(x:ℕ):=vo (Rd x) (Rd (x >>> 218))
def RU(x:ℕ):=ho oo (RQ x)
def RV:=vo oo Rr
def RX(x:ℕ):=ho (Rv x) oo
def Rba(x:ℕ):=ho (RBa x) oo
def Rca(x:ℕ):=ho (RQ x) (Pa (x >>> 109))
def Ria(x:ℕ):=vo (Ra x) (Pa (x >>> 218))
def Rna(x:ℕ):=ho (Rl x) (Pb (x >>> 312))
def Rpa(x:ℕ):=ho (RM x) (Pc (x >>> 326))
def Rqa(x:ℕ):=ho oo (RY x)
def Rwa(x:ℕ):=ho (Pc x) (RM (x >>> 163))
def RCa(x:ℕ):=vo (Pd x) (Rg (x >>> 229))
def REa(x:ℕ):=ho (RQ x) (Ra (x >>> 109))
def RFa(x:ℕ):=vo oo (RB x)
def RGa(x:ℕ):=vo (Ry x) (Pc (x >>> 326))
def RJa(x:ℕ):=ho (RY x) (RY (x >>> 229))
def RKa(x:ℕ):=vo (Pb x) (RAc (x >>> 156))
def ROa(x:ℕ):=ho oo (Ra x)
def RPa(x:ℕ):=ho (Pa x) (Rw (x >>> 109))
def RWa(x:ℕ):=ho (Rl x) oo
def Rab(x:ℕ):=ho (Pb x) (RBa (x >>> 156))
def Rbb(x:ℕ):=ho (RY x) (Pd (x >>> 229))
def Rfb(x:ℕ):=vo (Rd x) (Pc (x >>> 218))
def Rmb(x:ℕ):=vo (Rh x) oo
def Rqb(x:ℕ):=ho (Pa x) (RM (x >>> 109))
def Rrb(x:ℕ):=ho (Pd x) (Re (x >>> 229))
def RBb(x:ℕ):=ho (RB x) (Pa (x >>> 109))
def RJb(x:ℕ):=ho oo (Re x)
def RLb(x:ℕ):=ho (Ru x) (Pc (x >>> 272))
def RMb(x:ℕ):=ho (RM x) (RM (x >>> 326))
def RNb(x:ℕ):=vo (RB x) (Pa (x >>> 109))
def RUb(x:ℕ):=vo (Ru x) (Pc (x >>> 272))
def RWb(x:ℕ):=ho (Pa x) (Ru (x >>> 109))
def RYb(x:ℕ):=ho (Rw x) (Pc (x >>> 272))
def RZb(x:ℕ):=ho (Rw x) (Rw (x >>> 272))
def Rac(x:ℕ):=ho (Rl x) (RBa (x >>> 312))
def Rfc(x:ℕ):=vo (RHa x) (Pe (x >>> 826))
def Rnc(x:ℕ):=vo (Rl x) (Pb (x >>> 312))
def Rpc(x:ℕ):=ho (Pb x) (RAc (x >>> 156))
def Rqc(x:ℕ):=ho (Pb x) (Rh (x >>> 156))
def Rrc(x:ℕ):=ho (RQ x) (RQ (x >>> 109))
def Ruc:=vo Rr Rr
def Rxc(x:ℕ):=vo (Rka x) oo
def RBc(x:ℕ):=ho (RW x) (RW (x >>> 826))
def RDc(x:ℕ):=vo oo (RNa x)
def REc(x:ℕ):=vo (RNa x) (Pd (x >>> 229))
def RJc(x:ℕ):=ho (Pa x) (Rd (x >>> 109))
def RKc(x:ℕ):=ho (Rd x) (Pa (x >>> 218))
def RPc(x:ℕ):=vo (Rv x) (Pc (x >>> 109))
def RQc(x:ℕ):=vo (Rh x) (RAc (x >>> 312))
def RSc(x:ℕ):=vo (Ry x) (Ry (x >>> 326))
def Rad:=ho Rr oo
def Rcd(x:ℕ):=ho Rc (Re x)
def Rdd(x:ℕ):=ho (RW x) (Pe (x >>> 826))
def Rmd(x:ℕ):=vo (RNa x) (RNa (x >>> 229))
def Rqd(x:ℕ):=vo (Rl x) (Rh (x >>> 312))
def Rrd(x:ℕ):=ho (Pc x) (Rw (x >>> 163))
def Rtd(x:ℕ):=ho (Rh x) (Pb (x >>> 312))
def Rxd(x:ℕ):=ho (RCc x) (Pa (x >>> 163))
def RId(x:ℕ):=ho (RAc x) oo
def RLd(x:ℕ):=vo (Ru x) (Ru (x >>> 272))
def ROd(x:ℕ):=ho oo (Rl x)
def RSd(x:ℕ):=vo (Rl x) oo
def RTd(x:ℕ):=ho (Rh x) (Rl (x >>> 312))
def RXd(x:ℕ):=vo (Pa x) (RB (x >>> 109))
def RZd(x:ℕ):=vo (Rka x) (Rka (x >>> 229))
def Rhe(x:ℕ):=vo (Pb x) (RN (x >>> 156))
def Rle(x:ℕ):=ho (RBa x) (RBa (x >>> 156))
def Rre(x:ℕ):=vo (RAc x) oo
def Rse(x:ℕ):=vo (Raa x) (Pc (x >>> 163))
def Rxe(x:ℕ):=vo (Rv x) (Rv (x >>> 109))
def RBe(x:ℕ):=vo (Pa x) (Rv (x >>> 109))
def Rx(x:ℕ):=ho (Pa x) (Rxe (x >>> 109))
def RD(x:ℕ):=vo (Rb x) (Pa (x >>> 327))
def RH(x:ℕ):=vo (Ri x) (Pa (x >>> 436))
def RL(x:ℕ):=ho (RK x) (Rl (x >>> 468))
def RT(x:ℕ):=ho (Rmb x) oo
def Rga:=vo Rp oo
def Rha(x:ℕ):=vo (Rf x) (Pb (x >>> 624))
def Rja(x:ℕ):=vo (RA x) (Rg (x >>> 687))
def Rsa:=vo oo Rs
def Rta(x:ℕ):=vo (Rb x) (Rd (x >>> 327))
def Rua(x:ℕ):=vo (RA x) (Pd (x >>> 687))
def Rxa(x:ℕ):=vo (REa x) (Rd (x >>> 327))
def Rza(x:ℕ):=ho (Rt x) (Re (x >>> 687))
def RDa(x:ℕ):=vo (Rj x) (Rj (x >>> 916))
def RIa(x:ℕ):=ho (Rb x) (Pa (x >>> 327))
def RLa(x:ℕ):=vo (Rna x) (Rf (x >>> 468))
def RMa(x:ℕ):=vo (Rj x) (Rg (x >>> 916))
def RQa(x:ℕ):=ho (Rf x) (RK (x >>> 624))
def RRa(x:ℕ):=ho (Ro x) (Pa (x >>> 327))
def RTa(x:ℕ):=ho (Rf x) (Rl (x >>> 624))
def RVa(x:ℕ):=vo (Pa x) (Ri (x >>> 109))
def RXa(x:ℕ):=ho (Rxe x) oo
def Reb(x:ℕ):=vo (ROa x) (Rd (x >>> 218))
def Rgb(x:ℕ):=vo (Rb x) (Rb (x >>> 327))
def Rpb(x:ℕ):=ho oo (RFa x)
def Rsb(x:ℕ):=ho (RQ x) (Ro (x >>> 109))
def Rvb:=vo oo Rp
def Rxb(x:ℕ):=vo (RPa x) (Pc (x >>> 381))
def Rzb(x:ℕ):=vo (Rca x) (Pa (x >>> 218))
def RAb(x:ℕ):=vo (REa x) (Pa (x >>> 327))
def RFb:=vo oo Rm
def RHb(x:ℕ):=vo (Rl x) (Rac (x >>> 312))
def RKb(x:ℕ):=ho (Pa x) (RUb (x >>> 109))
def ROb(x:ℕ):=ho (Pa x) (RLd (x >>> 109))
def RPb(x:ℕ):=ho (Rna x) (Rl (x >>> 468))
def RSb(x:ℕ):=vo oo (RU x)
def RXb(x:ℕ):=ho (Ri x) (Ri (x >>> 436))
def Rcc(x:ℕ):=vo (Pb x) (Rle (x >>> 156))
def Rec(x:ℕ):=vo (ROa x) (Pa (x >>> 218))
def Rhc:=vo Rs oo
def Ric(x:ℕ):=vo (Ri x) (Rd (x >>> 436))
def Rjc(x:ℕ):=vo (Ri x) (Ri (x >>> 436))
def Roc(x:ℕ):=ho (Pa x) (RE (x >>> 109))
def Rsc(x:ℕ):=ho (Rl x) (RC (x >>> 312))
def Rtc(x:ℕ):=ho (RC x) (RBa (x >>> 468))
def Rvc(x:ℕ):=vo (Rn x) (Pb (x >>> 468))
def Rwc(x:ℕ):=vo (Rn x) (Rh (x >>> 468))
def Rzc(x:ℕ):=vo (Rna x) (Rna (x >>> 468))
def RFc(x:ℕ):=vo (Rb x) (RB (x >>> 327))
def RGc(x:ℕ):=vo (Rba x) oo
def RHc(x:ℕ):=vo (Rj x) (Pd (x >>> 916))
def RNc(x:ℕ):=ho (Rl x) (RKa (x >>> 312))
def RRc(x:ℕ):=vo (Rab x) oo
def RTc(x:ℕ):=vo (Rwa x) (Pc (x >>> 489))
def RVc(x:ℕ):=vo (Rna x) (Rh (x >>> 468))
def RXc(x:ℕ):=ho (Pa x) (RBe (x >>> 109))
def RYc(x:ℕ):=ho (Pd x) (RZd (x >>> 229))
def Red(x:ℕ):=ho (RNb x) (Pa (x >>> 218))
def Rfd(x:ℕ):=ho (RLd x) (Pc (x >>> 544))
def Rsd(x:ℕ):=ho (Pc x) (Rse (x >>> 163))
def Rud(x:ℕ):=ho (Rca x) (Pa (x >>> 218))
def RDd(x:ℕ):=vo (Rl x) (Rn (x >>> 312))
def REd(x:ℕ):=ho (Rhe x) (Rl (x >>> 312))
def RGd(x:ℕ):=vo (RF x) (Pa (x >>> 327))
def RJd(x:ℕ):=ho (Rhe x) (RC (x >>> 312))
def RKd(x:ℕ):=vo (Pb x) (Rac (x >>> 156))
def RNd(x:ℕ):=vo (Rac x) oo
def RPd(x:ℕ):=ho (Rna x) (Pb (x >>> 468))
def RQd(x:ℕ):=vo (Pa x) (Rb (x >>> 109))
def RUd(x:ℕ):=ho (Rn x) (Rl (x >>> 468))
def RVd(x:ℕ):=ho (RWa x) oo
def RYd(x:ℕ):=vo (Pb x) (ROd (x >>> 156))
def Rae(x:ℕ):=vo (Pb x) (Rba (x >>> 156))
def Rce(x:ℕ):=vo (Rna x) (Pb (x >>> 468))
def Rfe(x:ℕ):=ho (RK x) (Pb (x >>> 468))
def Rie(x:ℕ):=vo (Pb x) (Rna (x >>> 156))
def Rke(x:ℕ):=vo (Rf x) (Rh (x >>> 624))
def Rme(x:ℕ):=vo (Rab x) (RAc (x >>> 312))
def Rne(x:ℕ):=vo (RBb x) (RB (x >>> 218))
def Rpe(x:ℕ):=ho (RKa x) (RBa (x >>> 312))
def Rte(x:ℕ):=ho (RBb x) (Pa (x >>> 218))
def Rue(x:ℕ):=ho (RXd x) (Pa (x >>> 218))
def Rve(x:ℕ):=ho (Rl x) (Rre (x >>> 312))
def Rwe(x:ℕ):=vo (RN x) (ROd (x >>> 156))
def RCe(x:ℕ):=vo (Pa x) (RBb (x >>> 109))
def RGe(x:ℕ):=ho (Rn x) (RKa (x >>> 468))
def RHe(x:ℕ):=ho (Rf x) (RQc (x >>> 624))
def RIe(x:ℕ):=ho (Rl x) (RSd (x >>> 312))
def RKe(x:ℕ):=ho (RC x) (RSd (x >>> 468))
def RRe(x:ℕ):=vo (Pb x) (Rf (x >>> 156))
def RTe(x:ℕ):=vo (Rb x) (RBb (x >>> 327))
def RVe(x:ℕ):=vo (Rac x) (RId (x >>> 468))
def Rk(x:ℕ):=ho (RD x) (Pa (x >>> 436))
def Rq(x:ℕ):=ho (RNd x) oo
def Rz(x:ℕ):=ho (Rce x) (Rl (x >>> 624))
def RI(x:ℕ):=ho (Rf x) (Rvc (x >>> 624))
def Rda(x:ℕ):=ho (RD x) (Ra (x >>> 436))
def Rla(x:ℕ):=ho (RQd x) (Pa (x >>> 436))
def Rma(x:ℕ):=vo (RTa x) (RTd (x >>> 936))
def Roa(x:ℕ):=vo (Rl x) (Rpe (x >>> 312))
def RSa(x:ℕ):=ho (RH x) (RH (x >>> 545))
def RUa(x:ℕ):=ho (RRc x) oo
def Rcb(x:ℕ):=ho (RH x) (Ra (x >>> 545))
def Rhb(x:ℕ):=ho (Rf x) (RVe (x >>> 624))
def Rjb(x:ℕ):=ho (Rce x) (Rnc (x >>> 624))
def Rnb(x:ℕ):=vo (RTa x) (RQa (x >>> 936))
def Rob(x:ℕ):=vo (Rsb x) (Rd (x >>> 436))
def Rtb(x:ℕ):=ho (RQ x) (RGd (x >>> 109))
def Ryb(x:ℕ):=vo (RQa x) (RQa (x >>> 1092))
def RDb(x:ℕ):=ho (RLa x) (RHb (x >>> 1092))
def RQb(x:ℕ):=ho (Rae x) (Rmb (x >>> 312))
def RTb(x:ℕ):=vo (Pa x) (Rx (x >>> 109))
def Rgc(x:ℕ):=vo (RPb x) (RPb (x >>> 780))
def Ryc(x:ℕ):=vo (RPb x) (Rn (x >>> 780))
def RLc(x:ℕ):=ho (Rf x) (Rke (x >>> 624))
def RUc(x:ℕ):=vo (RPb x) (RTd (x >>> 780))
def Rjd(x:ℕ):=ho (Rce x) (Pb (x >>> 624))
def Rkd(x:ℕ):=ho (RVc x) (Rl (x >>> 780))
def Rld(x:ℕ):=ho (Rua x) (Re (x >>> 916))
def Rnd(x:ℕ):=vo (RPd x) (Rh (x >>> 624))
def Rod(x:ℕ):=vo (RTa x) (RTa (x >>> 936))
def Rpd(x:ℕ):=vo (Rve x) (RVd (x >>> 468))
def Rvd(x:ℕ):=ho (Rue x) (Pa (x >>> 327))
def Ryd(x:ℕ):=ho (RQd x) (Ra (x >>> 436))
def RFd(x:ℕ):=ho (Rae x) (RBa (x >>> 312))
def RHd(x:ℕ):=vo (RTa x) (RPb (x >>> 936))
def RMd(x:ℕ):=vo (Rue x) (RB (x >>> 327))
def RRd(x:ℕ):=vo (Rfe x) (RJd (x >>> 624))
def RWd(x:ℕ):=ho (Rf x) (Rme (x >>> 624))
def Rbe(x:ℕ):=vo (RTa x) (RUd (x >>> 936))
def Rde(x:ℕ):=vo (Rfe x) (REd (x >>> 624))
def Rge(x:ℕ):=ho (RTe x) (Pa (x >>> 545))
def Rje(x:ℕ):=vo (RTa x) (RHe (x >>> 936))
def Rze(x:ℕ):=ho (RCe x) (Pa (x >>> 327))
def RAe(x:ℕ):=ho (RYd x) (Rie (x >>> 468))
def RFe(x:ℕ):=ho oo (RRe x)
def RJe(x:ℕ):=ho (RYd x) (RKd (x >>> 468))
def RLe(x:ℕ):=ho (Rwe x) (RKd (x >>> 468))
def RMe(x:ℕ):=ho (Rne x) (Ra (x >>> 327))
def RQe(x:ℕ):=vo (Pa x) (Rue (x >>> 109))
def RSe(x:ℕ):=vo (RTa x) (RGe (x >>> 936))
def RUe(x:ℕ):=vo (Rb x) (Rte (x >>> 327))
def RWe(x:ℕ):=vo (RIe x) oo
def RXe(x:ℕ):=vo (RKe x) oo
def Rea(x:ℕ):=ho (RD x) (RTb (x >>> 436))
def Rfa(x:ℕ):=ho (RDb x) (Rq (x >>> 1872))
def Rra(x:ℕ):=ho (Rnb x) (Rbe (x >>> 2028))
def Rva(x:ℕ):=vo (Rz x) (RJe (x >>> 936))
def RAa(x:ℕ):=ho (Rnb x) (RUc (x >>> 2028))
def RYa(x:ℕ):=vo (Rk x) (Rb (x >>> 545))
def RZa(x:ℕ):=vo (RC x) (RFd (x >>> 468))
def Rdb(x:ℕ):=ho (RXe x) oo
def Rib(x:ℕ):=ho (RHd x) (RUc (x >>> 1716))
def Rkb(x:ℕ):=ho (RWe x) oo
def RCb(x:ℕ):=ho (Rnb x) (RSe (x >>> 2028))
def REb(x:ℕ):=ho (RLa x) (Roa (x >>> 1092))
def RRb(x:ℕ):=ho (Ryb x) (Rje (x >>> 2184))
def Rdc(x:ℕ):=vo (RN x) (RFe (x >>> 156))
def Rmc(x:ℕ):=vo (Rk x) (Pa (x >>> 545))
def RIc(x:ℕ):=vo (Rda x) (Pa (x >>> 654))
def RWc(x:ℕ):=vo (Rk x) (Rge (x >>> 545))
def Rgd(x:ℕ):=ho (Rgc x) (Ryc (x >>> 1560))
def Rhd(x:ℕ):=ho (Rod x) (RUc (x >>> 1872))
def Rid(x:ℕ):=ho (RMd x) (Pa (x >>> 436))
def Rzd(x:ℕ):=ho (RQe x) (Pa (x >>> 436))
def RBd(x:ℕ):=vo (RTa x) (RWd (x >>> 936))
def RCd(x:ℕ):=vo (Rz x) (RLe (x >>> 936))
def Ree(x:ℕ):=ho (RMe x) (Pa (x >>> 545))
def Roe(x:ℕ):=vo (Rze x) (RBb (x >>> 436))
def Rqe(x:ℕ):=ho (Rde x) (RHb (x >>> 1248))
def REe(x:ℕ):=vo (Rz x) (RAe (x >>> 936))
def RNe(x:ℕ):=ho (RUe x) (Pa (x >>> 654))
def ROe(x:ℕ):=ho (RRd x) (RHb (x >>> 1404))
def Rlb(x:ℕ):=ho (RYa x) (Pa (x >>> 872))
def Rub(x:ℕ):=ho (Rmc x) (Pa (x >>> 654))
def RMc(x:ℕ):=ho (Rqe x) (Rq (x >>> 2028))
def Rbd(x:ℕ):=ho (ROe x) (Rq (x >>> 2184))
def RAd(x:ℕ):=ho (Roe x) (Pa (x >>> 654))
def Rye(x:ℕ):=vo (RNe x) (Ree (x >>> 763))
def RDe(x:ℕ):=vo (Rk x) (Ree (x >>> 545))
def RPe(x:ℕ):=ho (REe x) (Roa (x >>> 2028))
def Rbc(x:ℕ):=ho (Rye x) (Pa (x >>> 1417))
def Rkc(x:ℕ):=vo (Rhd x) (RMc (x >>> 3276))
def Rlc(x:ℕ):=vo (Rhd x) (Rbd (x >>> 3276))
def ROc(x:ℕ):=ho (RDe x) (Pa (x >>> 1199))
def Rwd(x:ℕ):=ho (RPe x) (Rq (x >>> 2808))
end aaa.aeP.gsP
end
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq.giC
open aeP
variable{b u β ι lo hi n l:ℕ}{p:giC}{wide:Bool}{E V:giA}
def gSd(p:giC)(E V:giA)(lo hi:ℕ):Prop:=
 p.f9I false E V lo hi∧p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
  (p.f=118023^2∨(E.b1≤251∧p.f=7766500000∧0<E.b0∧0<E.u0 ∧
   gwZ E.b0 E.u0=true))
instance:Decidable (p.gSd E V lo hi):=by unfold gSd;infer_instance
theorem gSd.ticket(hm:p.gSd E V lo hi)(he:E.has b u)(wide:Bool):
  dNg b u p.s p.v p.f p.rate wide:=by
 obtain⟨h,hR,hS,hV,hF⟩:=hm
 obtain⟨hb,hb₁,hu,hu₁⟩:=he
 refine .inl ⟨hR,by omega,h.2.2.2.1,by omega,?_⟩
 rcases hF with hf|⟨h₁,h₂,h₃,h₄,h₅⟩
 · exact .inl hf
 refine .inr ⟨hb₁.trans h₁,h₂,.inl ?_⟩
 unfold gwZ at *
 rw[decide_eq_true_eq,gj4 (h₃.trans_le hb) (h₄.trans_le hu)]
 rw[decide_eq_true_eq,gj4 h₃ h₄] at h₅
 exact(gw3 _ _ _ _ _ _ hb hu).trans h₅
theorem gSd.sound(h:p.gSd E V lo hi)(he:E.has b u)(hv':V.has β ι)
  (hmin:0<V.b0)(wide:Bool)
  {x y m:ℚ}(hx:0≤x)(hy:0≤y)(hs₀:x+y=1)
  (hl:lo≤n)(hu:n≤hi)(hn₀:(n:ℚ)=x*lo+y*hi)
  (hnm:(n:ℚ)≤ m):
  giE wide b u β ι 0 0 m (x*p.left+y*p.right):=by
 refine⟨n,p.s,p.v,p.f,p.rate,p.eps,hnm,h.ticket he wide,?_⟩
 intro B l hg
 obtain⟨_,hn,hv,hs,hf,hr,her,hm,h₁,h₂,h₃,h₄⟩:=h.1
 have h₀:=gSc.convex he (h₁.sound hs hx hy hs₀ hn₀) (h₂.sound hs hx hy hs₀ hn₀)
  (h₃.sound hs hx hy hs₀ hn₀) (h₄.sound hs hx hy hs₀ hn₀)
 unfold gSc at h₀
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/β≤144500/V.b0:=Nat.div_le_div_left hb hmin
 have hc:=h₀.weaken (gjT.asC hs le_rfl le_rfl hb hw)
  (gjT.asC hs le_rfl le_rfl hb' hw') (Nat.succ_le_succ hd) hb'
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ht:0≤(a:ℚ)/q:=by positivity
 refine⟨hn.trans_le hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq]
   exact h₀.pos
 · refine⟨Nat.cast_pos.mpr her,(a:ℚ)/q,ht,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (aRS hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact aSs hq h₂
   rw[hg.aDD,hg.aDD,←gjS hs,←gjS hs]
   apply gjQ hf hq
   have hg₁:=gjO.asC hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=gjO.asC hs he.2.1 he.2.2.2 hb' hw'
   refine le_trans ?_ hm
   change p.rate*gjO p.v b u p.s 144503 63003*a*_≤_
   gcongr
 have hzero:gjT p.v b u p.s 0 0=0:=by simp[gjT]
 rw[hg.volume_eq,hg.aDD,hg.aDD,hg.aDD,hzero,Nat.zero_add]
 intro J
 exact hc.valid
end aaa.aaq.giC
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{I:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
structure Frugal19(j g:ℕ) (t:ℚ):Prop where
 us:3≤g
 ux:g≤3*j
 small:¬ dLY j g
 low:((giF*gw5 j g:ℕ):ℚ)≤t
def gjc(A B j g:ℕ):=giF*(A*j+B*g)
def gTZ(E:giA):=giF*gw5 E.b0 E.u0
def giA.gT1(E:giA):Prop:=
 0<E.b0∧0<E.u0 ∧
  (3*E.b1<E.u0∨dLX 540 235 E.b0 E.u0 0 0 0≤187475410)
instance:Decidable E.gT1:=by unfold giA.gT1;infer_instance
theorem Frugal19.gT0(h:Frugal19 j g t)(he:E.has j g):¬ E.gT1:=by
 rintro ⟨hb,hu,h₁|h₂⟩
 · unfold giA.has at he
   have:=h.ux
   omega
 exact h.small ((dLY.checked hb hu h₂).mono he.1 he.2.2.1)
variable{P:giz}{a A:ℕ}
def giz.gSY(P:giz):giz:={P with fee:=0}
def giz.tiny(P:giz)(V E:giA)(A B a:ℕ):Prop:=
 let l:=gTZ E
 let h:=gjc A B E.b1 E.u1
 let p:=gw4 a
 p.gSd E V l h∧p.left+P.d*(l+1)≤P.rank E.b0 E.u0 ∧
  p.right+P.d*(h+1)≤P.rank E.b0 E.u0
instance:Decidable (P.tiny V E A B a):=by unfold giz.tiny;dsimp only;infer_instance
def giz.gSV(P:giz)(V E:giA)(A B:ℕ):Prop:=
 ∀{j g:ℕ} {t:ℚ},Frugal19 j g t→E.has j g→t≤(gjc A B j g:ℚ) →
  ∀{xx yy:ℕ},V.has xx yy→0<V.b0→ ∀wide:Bool, ∃μ,
   P.gSY.pay j g t μ∧giE wide j g xx yy 0 0 t μ
theorem giz.tiny.sound(ha:P.tiny V E A B a):P.gSV V E A B:=by
 intro j g t h he hhi xx yy hv hb wide
 obtain⟨h₀,h₁,h₂⟩:=ha
 have hl:(gTZ E:ℚ)≤t:=by
  apply le_trans _ h.low
  have hx:=he.1
  have hy:=he.2.2.1
  exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (by unfold gw5;omega))
 have hu:t≤(gjc A B E.b1 E.u1:ℚ):=
  hhi.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.add_le_add
   (Nat.mul_le_mul_left _ he.2.1) (Nat.mul_le_mul_left _ he.2.2.2))))
 have hn:=Nat.floor_le ((Nat.cast_nonneg _).trans hl)
 have hw:=Nat.le_floor hl
 have hx:=Nat.cast_le (α:=ℚ) |>.mp (hn.trans hu)
 obtain⟨x,y,hh,hy,hs,hz⟩:=giD hw hx
 have hg:P.rank E.b0 E.u0≤P.rank j g:=
  Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ he.1) (Nat.mul_le_mul_left _ he.2.2.1))
 refine⟨_,?_,h₀.sound he hv hb wide hh hy hs hw hx hz hn⟩
 have h₃:=h₁.trans hg
 have h₄:=h₂.trans hg
 refine giz.pay.mix (lo:=gTZ E) (hi:=gjc A B E.b1 E.u1)
  (p:=gw4 a) ?_ ?_ hh hy hs (by rw[←hz];exact(Nat.lt_floor_add_one _).le)
 · simpa[gSY,rank] using h₃
 simpa[gSY,rank] using h₄
def gwS.gSX(P:giz)(V E:giA)(A B:ℕ):gwS→Bool
 | .skip=>decide E.gT1
 | .pay a=>decide (P.tiny V E A B a)
 | .fork top l r=>l.gSX P V (E.giS top false) A B && r.gSX P V (E.giS top true) A B
theorem gwS.gSX.sound{s:gwS}(h:gwS.gSX P V E A B s=true):
  P.gSV V E A B:=by
 induction s generalizing E with
 | skip=>
  intro j g t h₁ h₂
  exact(h₁.gT0 h₂ (of_decide_eq_true h)).elim
 | pay a=>exact giz.tiny.sound (a:=a) (of_decide_eq_true h)
 | fork r a b ha hb=>
  intro j g t h₁ h₂
  simp only[gwS.gSX,Bool.and_eq_true] at h
  rcases h₂.giS r with hl|hr
  · exact ha h.1 h₁ hl
  exact hb h.2 h₁ hr
def gwW:giA:=⟨1,3,130,37⟩
theorem Frugal19.extent(h:Frugal19 j g t):gwW.has j g:=by
 have hh:=dLY.small h.small h.us h.ux
 have hh':=h.ux
 have hh'':=h.us
 unfold gwW giA.has
 dsimp
 omega
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{I S:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
open scoped Classical
variable{Q:gkE}{i:α}{J:Finset α}
structure gSe(I S:Finset α) (b u:α→ℕ) (m:α→ℚ):Prop where
 card:3≤I.card
 hB:((∑i∈I,b i)+(∑i∈S,b i))≤335
 hU:((∑i∈I,u i)+(∑i∈S,u i))≤145
 hD:((∑i∈I,(u i-b i))+(∑i∈S,(u i-b i)))≤81
 items:∀i∈I,gi2 (b i) (u i) (m i)
 extra:∀i∈S,Frugal19 (b i) (u i) (m i)∧m i≤(gjc 268 1860 (b i) (u i):ℚ)
 mass:((giF*gjk (((∑i∈I,b i)+(∑i∈S,b i))) (((∑i∈I,u i)+(∑i∈S,u i))) (((∑i∈I,(u i-b i))+(∑i∈S,(u i-b i)))):ℕ):ℚ)
  ≤ ((∑i∈I,m i)+(∑i∈S,m i))
theorem gSe.dGy(h:gSe I S b u m)(hi:i∈I)
  (hq:Q.used):Q.hold (b i) (u i):=by
 have hb:=(single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) hi).trans ((Nat.le_add_right _ _).trans h.hB)
 have hu:=(single_le_sum (f:=u) (fun _ _=>Nat.zero_le _) hi).trans ((Nat.le_add_right _ _).trans h.hU)
 have hd:=(single_le_sum (f:=fun j=>u j-b j) (fun _ _=>Nat.zero_le _) hi).trans ((Nat.le_add_right _ _).trans h.hD)
 have f:=h.items i hi
 have g:=gkG hb hu f.aaS f.us f.ux (by omega) f.line
 rcases hq with rfl|rfl|rfl
 · exact g.1
 · exact g.2.1
 exact g.2.2
theorem gSe.shape(h:gSe I S b u m)(hJ:J⊆I):
  gkF J.card (∑j∈J,b j) (∑j∈J,u j) (∑j∈J,(u j-b j)):=by
 have p:∀j∈J,gi2 (b j) (u j) (m j):=fun j hj=>h.items j (hJ hj)
 constructor
 · simpa[Nat.mul_comm] using (sum_le_sum (s:=J) fun j hj=>(p j hj).aaS)
 · simpa[Nat.mul_comm] using (sum_le_sum (s:=J) fun j hj=>(p j hj).us)
 · have hh:=sum_le_sum (s:=J) fun j hj=>(p j hj).line
   rw[sum_const,sum_add_distrib,←mul_sum,←mul_sum,smul_eq_mul,Nat.mul_comm] at hh
   exact hh
 · rw[mul_sum]
   exact sum_le_sum fun j hj=>(p j hj).ux
 rw[←sum_add_distrib]
 exact sum_le_sum fun j hj=>by omega
theorem gSe.gkH(h:gSe I S b u m)(hJ:J⊆I)(hi:i∈J):
  b i+13*(J.card-1)≤ ∑j∈J,b j:=by
 have hh:=(h.shape ((erase_subset i J).trans hJ)).gkI
 rw[card_erase_of_mem hi] at hh
 rw[←sum_erase_add _ _ hi,add_comm]
 omega
theorem gSe.gSS(h:gSe I S b u m)(hJ:J⊆I)(hq:Q.used)
  (hx:∀i∈J,b i≤Q.width):
  (∑j∈J,m j)+((giF*(J.card*Q.sub):ℕ):ℚ) ≤
   ((giF*((114+Q.bx)*(∑j∈J,b j)+(979+Q.uy)*(∑j∈J,u j)):ℕ):ℚ):=by
 have indiv (j) (hj:j∈J):
   m j+((giF*Q.sub:ℕ):ℚ) ≤
    ((giF*((114+Q.bx)*b j+(979+Q.uy)*u j):ℕ):ℚ):=by
  have hj':=hJ hj
  have hb:=h.gkH hJ hj
  have hg:=h.dGy hj' hq (hx j hj)
  refine le_trans (add_le_add (h.items j hj').cap le_rfl) ?_
  rw[←Nat.cast_add,←Nat.mul_add]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ hg)
 have hh:=sum_le_sum indiv
 rw[sum_add_distrib,sum_const,nsmul_eq_mul,←Nat.cast_sum,←mul_sum,
  sum_add_distrib,←mul_sum,←mul_sum] at hh
 rw[←Nat.cast_mul,show J.card*(giF*Q.sub)=giF*(J.card*Q.sub) by ring] at hh
 exact hh
theorem gSe.gST(h:gSe I S b u m)(hq:Q.used):
  (∑j∈S,m j) ≤
   ((giF*((114+Q.bx)*(∑j∈S,b j)+(979+Q.uy)*(∑j∈S,u j)):ℕ):ℚ):=by
 have indiv (j) (hj:j∈S):m j ≤
   ((giF*((114+Q.bx)*b j+(979+Q.uy)*u j):ℕ):ℚ):=by
  refine(h.extra j hj).2.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ ?_))
  rcases hq with rfl|rfl|rfl<;>dsimp[gkE.outer,gkE.middle,gkE.inner]<;>omega
 have hh:=sum_le_sum indiv
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hh
 exact hh
theorem gSe.gSU(h:gSe I S b u m)(hJ:J⊆I)(hq:Q.used)
  (hx:∀i∈J,b i≤Q.width):
  ((∑j∈J,m j)+(∑j∈S,m j))+((giF*(J.card*Q.sub):ℕ):ℚ) ≤
   ((giF*((114+Q.bx)*((∑j∈J,b j)+(∑j∈S,b j))+
    (979+Q.uy)*((∑j∈J,u j)+(∑j∈S,u j))):ℕ):ℚ):=by
 have hh:=add_le_add (h.gSS hJ hq hx) (h.gST hq)
 rw[add_right_comm,←Nat.cast_add] at hh
 exact hh.trans_eq (by congr 1;ring)
theorem gSe.gkK(h:gSe I S b u m)(hJ:J⊆I)(hq:Q.used)
  (hx:13*(J.card-1)+Q.width≥ ∑j∈J,b j):
  ((∑j∈J,m j)+(∑j∈S,m j))+((giF*(J.card*Q.sub):ℕ):ℚ) ≤
   ((giF*((114+Q.bx)*((∑j∈J,b j)+(∑j∈S,b j))+
    (979+Q.uy)*((∑j∈J,u j)+(∑j∈S,u j))):ℕ):ℚ):=by
 apply h.gSU hJ hq
 intro j hj
 have:=h.gkH hJ hj
 omega
theorem gSe.aDc(h:gSe I S b u m):
  ((giF*(84164+114*(((∑i∈I,b i)+(∑i∈S,b i)))+979*(((∑i∈I,u i)+(∑i∈S,u i)))):ℕ):ℚ)≤((∑i∈I,m i)+(∑i∈S,m i)):=
 le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (gjk.base h.hB h.hU _))) h.mass
theorem gSe.clamp(h:gSe I S b u m)(hq:Q.used)
  (hx:(((∑j∈I,b j)+(∑j∈S,b j)))≤26+Q.width):
  84164+3*Q.sub≤Q.bx*(((∑j∈I,b j)+(∑j∈S,b j)))+Q.uy*(((∑j∈I,u j)+(∑j∈S,u j))):=by
 have hn:=h.card
 have hh:=h.gkK (Subset.refl I) hq (by omega)
 have hq':=(add_le_add h.aDc le_rfl).trans hh
 rw[←Nat.cast_add,Nat.cast_le,←Nat.mul_add] at hq'
 have h₃:=Nat.le_of_mul_le_mul_left hq' (show 0<giF by decide)
 have h₄:=Nat.mul_le_mul_right Q.sub hn
 rw[Nat.add_mul,Nat.add_mul] at h₃
 omega
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{I S:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
open scoped Classical
variable{Q:gkE}{i:α}
theorem gSe.gxl(h:gSe I S b u m)(hi:i∈I)(hQ:Q.used)
  (hv:V.has (((∑j∈I,b j)+(∑j∈S,b j))) (((∑j∈I,u j)+(∑j∈S,u j)))):
  ((giF*Q.gxl (b i) (u i) V:ℕ):ℚ)≤ m i:=by
 have hn:=h.card
 obtain⟨_,hx,_,hy⟩:=hv
 have hm:0≤ m i:=(Nat.cast_nonneg _).trans (h.items i hi).low
 unfold gkE.gxl
 split
 case isFalse=>simpa using hm
 rename_i hq
 have he:=card_erase_of_mem hi
 have hb:((∑j∈I.erase i,b j)+(∑j∈S,b j))+b i=((∑j∈I,b j)+(∑j∈S,b j)):=by
  rw[add_right_comm,sum_erase_add I b hi]
 have hu:((∑j∈I.erase i,u j)+(∑j∈S,u j))+u i=((∑j∈I,u j)+(∑j∈S,u j)):=by
  rw[add_right_comm,sum_erase_add I u hi]
 have ht₀:((∑j∈I.erase i,m j)+(∑j∈S,m j))+m i=((∑j∈I,m j)+(∑j∈S,m j)):=by
  rw[add_right_comm,sum_erase_add I m hi]
 have hs:=h.gkK (erase_subset i I) hQ (by omega)
 have h₁:Q.bx*(((∑j∈I.erase i,b j)+(∑j∈S,b j))+b i)≤Q.bx*V.b1:=
  Nat.mul_le_mul_left _ (hb.trans_le hx)
 have h₂:Q.uy*(((∑j∈I.erase i,u j)+(∑j∈S,u j))+u i)≤Q.uy*V.u1:=
  Nat.mul_le_mul_left _ (hu.trans_le hy)
 have h₃:2*Q.sub≤(I.erase i).card*Q.sub:=Nat.mul_le_mul_right _ (by omega)
 have hd:=h.aDc
 rw[←hb,←hu,←ht₀] at hd
 by_cases hc:Q.bx*V.b1+Q.uy*V.u1 ≤
   84164+(114+Q.bx)*b i+(979+Q.uy)*u i+2*Q.sub
 · rw[Nat.mul_sub,Nat.cast_sub (Nat.mul_le_mul_left giF hc)]
   have hx₁:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left giF h₁)
   have hy₁:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left giF h₂)
   have ht:=Nat.cast_le (α:=ℚ) |>.mpr (Nat.mul_le_mul_left giF h₃)
   push_cast at hx₁ hy₁ ht hs hd ⊢
   linarith only[hx₁,hy₁,ht,hs,hd]
 rw[Nat.sub_eq_zero_of_le (by omega),Nat.mul_zero,Nat.cast_zero]
 exact hm
theorem gSe.gxm(h:gSe I S b u m)(hi:i∈I)
  (hv:V.has (((∑j∈I,b j)+(∑j∈S,b j))) (((∑j∈I,u j)+(∑j∈S,u j)))):giB V (b i) (u i) (m i):=by
 have he:=card_erase_of_mem hi
 have hb:=sum_erase_add I b hi
 have hu:=sum_erase_add I u hi
 have hd:=sum_erase_add I (fun j=>u j-b j) hi
 have hn:=h.card
 have hD:=h.hD
 have hs: ∑j∈S,u j≤3*(∑j∈S,b j):=by
  rw[mul_sum]
  exact sum_le_sum fun j hj=>(h.extra j hj).1.ux
 have hs': ∑j∈S,u j≤(∑j∈S,b j)+(∑j∈S,(u j-b j)):=by
  rw[←sum_add_distrib]
  exact sum_le_sum fun j hj=>by omega
 obtain⟨x,y,z,w,d⟩:=h.shape (erase_subset i I)
 have hp:=h.items i hi
 have h₁:=h.gxl hi (Q:=gkE.outer) (.inl rfl) hv
 have h₂:=h.gxl hi (Q:=gkE.middle) (.inr (.inl rfl)) hv
 have h₃:=h.gxl hi (Q:=gkE.inner) (.inr (.inr rfl)) hv
 refine⟨hp,by unfold giA.has at hv;omega,by unfold giA.has at hv;omega,
  by unfold giA.has at hv;omega,by unfold giA.has at hv;omega,
  by unfold giA.has at hv;omega,?_⟩
 unfold giH
 simp only[mul_max_of_nonneg _ _ (Nat.zero_le giF),Nat.cast_max]
 exact max_le (max_le hp.low h₁) (max_le h₂ h₃)
theorem gSe.gSf(h:gSe I S b u m):75≤((∑i∈I,u i)+(∑i∈S,u i)):=by
 by_contra! hh
 let V:giA:=⟨0,0,335,74⟩
 have hv:V.has (((∑i∈I,b i)+(∑i∈S,b i))) (((∑i∈I,u i)+(∑i∈S,u i))):=⟨Nat.zero_le _,h.hB,Nat.zero_le _,by dsimp[V];omega⟩
 have hq (i) (hi:i∈I):b i≤gkE.middle.width:=by
  have hl:=(h.gxm hi hv).line
  have hu:=(h.items i hi).us
  dsimp[gkE.middle,V] at hl ⊢
  omega
 have hr:=h.gSU (Subset.refl I) (Q:=gkE.middle) (.inr (.inl rfl)) hq
 have hs:=(add_le_add h.aDc le_rfl).trans hr
 rw[←Nat.cast_add,Nat.cast_le,←Nat.mul_add] at hs
 have hx:=Nat.le_of_mul_le_mul_left hs (show 0<giF by decide)
 have hk:=h.card
 have hb:=h.hB
 dsimp[gkE.middle] at hx
 omega
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{I S:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{j g B U D n:ℕ}{t:ℚ}
variable{P:giz}
def gju(wide:Bool)(I S:Finset α)(b u:α→ℕ)(m:α→ℚ):Prop:=
 let B:=((∑i∈I,b i)+(∑i∈S,b i))
 let U:=((∑i∈I,u i)+(∑i∈S,u i))
 ∃μ ν:α→ℚ,(dLX 144500 63000 B U 0 0 0:ℚ)+(∑i∈I,μ i)+(∑i∈S,ν i)≤gjs ∧
  (∀i∈I,giE wide (b i) (u i) B U 0 0 (m i) (μ i)) ∧
  (∀i∈S,giE wide (b i) (u i) B U 0 0 (m i) (ν i))
theorem gSe.close(h:gSe I S b u m)(wide:Bool)
  (hv:V.has (((∑i∈I,b i)+(∑i∈S,b i))) (((∑i∈I,u i)+(∑i∈S,u i))))
  (hp:P.adG V)(hc:P.covers V V.gSW)
  (hd:P.gSV V gwW 268 1860):gju wide I S b u m:=by
 classical
 have aux (i) (hi:i∈I):∃μ,P.pay (b i) (u i) (m i) μ ∧
   giE wide (b i) (u i) (((∑i∈I,b i)+(∑i∈S,b i))) (((∑i∈I,u i)+(∑i∈S,u i))) 0 0 (m i) μ:=by
  have hl:=h.gxm hi hv
  have he:V.gSW.has (b i) (u i):=by
   have hh:=hl.gxn
   have hf:=hl.weights
   exact⟨hl.item.aaS,by dsimp[giA.gSW];omega,hl.item.us,
    by dsimp[giA.gSW];omega⟩
  exact hc hl he hv hp.1 wide
 choose! μ g f using aux
 have aux₂ (i) (hi:i∈S):=hd (h.extra i hi).1 (h.extra i hi).1.extent (h.extra i hi).2 hv hp.1 wide
 choose! ν g' f' using aux₂
 refine⟨μ,ν,?_,f,f'⟩
 have he:=sum_le_sum g'
 simp only[giz.pay,giz.gSY,giz.rank,Nat.mul_zero,Nat.cast_zero,add_zero] at he
 rw[sum_add_distrib,←mul_sum,←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at he
 have hg:=sum_le_sum g
 unfold giz.pay giz.rank at hg
 rw[sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,
  ←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hg
 rw[←Nat.cast_mul] at hg
 have hr:=Nat.cast_le (α:=ℚ) |>.mpr (hp.transfer hv)
 rw[Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul P.d] at hr
 have ht:=Nat.cast_le (α:=ℚ) |>.mpr
  (Nat.mul_le_mul_right (giF*P.fee) h.card)
 have hm:=mul_le_mul_of_nonneg_left h.aDc (Nat.cast_nonneg (α:=ℚ) P.d)
 unfold giz.rank at hr
 rw[Nat.mul_add P.s,Nat.mul_add P.t] at hr
 push_cast at hr hg ht he hm
 linarith only[hr,hg,ht,he,hm]
def gSt(V:giA):Prop:=
 ∀{α:Type*} {I S:Finset α} {b u:α→ℕ} {m:α→ℚ},gSe I S b u m →
  V.has (((∑i∈I,b i)+(∑i∈S,b i))) (((∑i∈I,u i)+(∑i∈S,u i)))→ ∀wide,gju wide I S b u m
theorem gSt.gSp(P:giz)(h:P.adG V)(s:gwS)
  (hs:s.dLS P V V.gSW=true)
  (l:gwS)(hl:l.gSX P V gwW 268 1860=true):gSt V:=
 fun hm hv wide=>hm.close wide hv h (gwS.dLS.sound hs) (gwS.gSX.sound hl)
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
/-- The allowed price for residual factors and their projection costs. -/
structure gwU where
 a:ℕ
 c:ℕ
 s:ℕ
 t:ℕ
namespace gwU
variable(G:gwU)(r j g B U:ℕ)(V:giA)
def agx(b u:ℕ):=giF*(G.a*b+G.c*u)
def cost(b u:ℕ):=giF*(G.s*b+G.t*u)
def offset (r : ℕ) := if r=0 then 84164 else if r=1 then 55239 else 264939
def gT4(r:ℕ):=if r=0 then 114 else if r=1 then 20 else 3051
def gT5(r:ℕ):=if r=0 then 979 else if r=1 then 1400 else 0
def shift(r:ℕ):=if r≤1 then 0 else 3051*335
def ghR:=G.agx j g+giF*(offset r+gT4 r*B+gT5 r*U)
def gTY:=G.agx B U+giF*shift r
def scalar:ℚ:=G.ghR r j g B U-(G.gTY r B U:ℚ)
def abe:=dLX 144500 63000 V.b0 V.u0 0 0 0+G.cost B U
def aas:ℚ:=((gjs+G.cost j g:ℕ):ℚ)-(G.abe B U V:ℚ)
def amB(r:ℕ)(V:giA):Prop:=r≤1∨36≤V.b0
instance:Decidable (amB r V):=by unfold amB;infer_instance
theorem gT3{B U V}(hv:V.has B U)(hB:B≤335)(hU:U≤145)(D:ℕ)
  (h:amB r V):offset r+gT4 r*B+gT5 r*U≤gjk B U D+shift r:=by
 have hb:=hv.1
 have h₁:=gjk.base hB hU D
 unfold offset gT4 gT5 shift
 unfold amB at h
 unfold gjk
 dsimp only
 split_ifs<;>omega
variable{G j g B U V r}{m:ℚ}
structure gwR(G:gwU) (j g B U:ℕ) (m:ℚ):Prop where
 bho:gi2 j g m
 width:j+1≤B
 weight:g+3≤U
 law:U-g≤3*(B-j)
 ati:g-j+(U-g-(B-j))≤81
 gw6:B≤335
 gw7:U≤145
 mass:((giF*gjk B U (g-j):ℕ):ℚ)≤ m+G.agx (B-j) (U-g)
theorem gwR.bound(h:G.gwR j g B U m)(hv:V.has B U)(he:amB r V):
  G.scalar r j g B U≤ m:=by
 have hB:=h.width
 have hU:=h.weight
 have h₀:=(Nat.cast_le (α:=ℚ)).mpr (Nat.mul_le_mul_left giF
  (gT3 r hv h.gw6 h.gw7 (g-j) he))
 have heq:G.agx (B-j) (U-g)+G.agx j g=G.agx B U:=by
  unfold agx
  rw[←Nat.mul_add,add_add_add_comm,←Nat.mul_add,←Nat.mul_add,
   Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
 have hm:=h.mass
 unfold scalar ghR gTY
 rw[Nat.mul_add giF (gjk _ _ _),Nat.cast_add] at h₀
 have h₁:=congrArg Nat.cast (α:=ℕ) (β:=ℚ) heq
 rw[Nat.cast_add] at h₁
 rw[Nat.cast_add,Nat.cast_add]
 linarith only[hm,h₀,h₁]
end gwU
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.gwU
open aaq Finset
/-- A rectangular family of propositions holds in the interior when it is
closed under rational line segments and verified at the four vertices. -/
def vertices(V:giA)(F:ℕ→ℕ→ Prop):Prop:=
 F V.b0 V.u0∧F V.b0 V.u1∧F V.b1 V.u0∧F V.b1 V.u1
instance (V:giA) (F:ℕ→ℕ→ Prop) [∀x y,Decidable (F x y)]:
  Decidable (vertices V F):=by unfold vertices;infer_instance
theorem vertices.all{V:giA}{F:ℕ→ℕ→ Prop}
  (h:vertices V F)
  (m:∀{a b c d j g:ℕ}{x y:ℚ},
   F a b→F c d→0≤x→0≤y→x+y=1 →
   (j:ℚ)=x*a+y*c→(g:ℚ)=x*b+y*d→F j g){j g:ℕ}(he:V.has j g):F j g:=by
 obtain⟨x,y,hx,hy,hs,hj⟩:=giD he.1 he.2.1
 obtain⟨z,w,hz,hw,ht,hg⟩:=giD he.2.2.1 he.2.2.2
 have aux (a:ℚ):a=z*a+w*a:=by rw[←add_mul,ht,one_mul]
 exact m (m h.1 h.2.1 hz hw ht (aux _) hg) (m h.2.2.1 h.2.2.2 hz hw ht (aux _) hg)
  hx hy hs hj (by rw[←add_mul,hs,one_mul])
structure dYF(G:gwU) (r:ℕ) (V:giA) (p:giC)
  (j g B U:ℕ):Prop where
 pos:0<G.scalar r j g B U
 cap:G.scalar r j g B U≤p.left
 bGl:gjH (gTX p.v j g p.s) (gjT p.v j g p.s B U) 0
  (gjT p.v j g p.s 144503 63003+p.eps) ((720/p.f)*G.scalar r j g B U)
  (144500/V.b0+1) V.b1 (gjT p.v j g p.s B U) (G.aas j g B U V) p.slope
variable{G:gwU}{r:ℕ}{V:giA}{p:giC}
 {a b c d j g B U:ℕ}{x y:ℚ}
theorem dYF.mix{A C D F:ℕ}(h:dYF G r V p a b A C)(h':dYF G r V p c d D F)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d)
  (hB:(B:ℚ)=x*A+y*D)(hU:(U:ℚ)=x*C+y*F)
  (hM:gjT p.v j g p.s B U=x*gjT p.v a b p.s A C+y*gjT p.v c d p.s D F):
  dYF G r V p j g B U:=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 have he:G.scalar r j g B U=x*G.scalar r a b A C+y*G.scalar r c d D F:=by
  unfold scalar ghR gTY agx
  push_cast
  rw[ha,hb,hB,hU]
  linear_combination aux ((giF:ℚ)*(offset r-shift r))
 constructor
 · rw[he]
   rcases hx.eq_or_lt with hx|hx
   · subst x
     rw[zero_add] at hs
     simpa[hs] using h'.pos
   exact add_pos_of_pos_of_nonneg (mul_pos hx h.pos) (mul_nonneg hy h'.pos.le)
 · rw[he]
   exact(add_le_add (mul_le_mul_of_nonneg_left h.cap hx)
    (mul_le_mul_of_nonneg_left h'.cap hy)).trans_eq (aux _).symm
 refine h.bGl.mix h'.bGl hx hy hs ?_ hM (aux _) ?_ ?_ hM ?_
 · unfold gTX
   dsimp only
   rw[ha,hb]
   ring
 · unfold gjT
   dsimp only
   rw[ha,hb]
   linear_combination aux p.eps
 · rw[he]
   ring
 apply le_of_eq
 unfold aas abe cost
 push_cast
 rw[ha,hb,hB,hU]
 linear_combination -aux ((gjs:ℚ)-dLX 144500 63000 V.b0 V.u0 0 0 0)
theorem dYF.axis(h:dYF G r V p a b B U)(h':dYF G r V p c d B U)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d):
  dYF G r V p j g B U:=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs ha hb (aux _) (aux _) ?_
 unfold gjT
 dsimp only
 rw[ha,hb]
 ring
theorem dYF.other(h:dYF G r V p j g a b)(h':dYF G r V p j g c d)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(B:ℚ)=x*a+y*c)(hb:(U:ℚ)=x*b+y*d):
  dYF G r V p j g B U:=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs (aux _) (aux _) ha hb ?_
 unfold gjT
 dsimp only
 rw[ha,hb]
 ring
end aaa.aeP.gwU
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.gwU
open aaq Finset
def bhv(G:gwU)(V:giA)(p:giC)(j g B U:ℕ):Prop:=
 let l:=G.ghR p.right j g B U
 let r:=G.gTY p.right B U
 let s:=gjs+G.cost j g
 let t:=G.abe B U V
 let k:=gjO p.v j g p.s B U
 let z:=gjO p.v j g p.s 144503 63003+p.eps
 let h:=gjN p.v j g p.s
 r<l∧l-r≤p.left∧t≤ s ∧
  gjM h k 0 z (720*(l-r)) p.f (144500/V.b0+1) (s-t) p.slope
variable{G:gwU}{p:giC}{E V:giA}{j g B U:ℕ}{wide:Bool}
instance:Decidable (G.bhv V p j g B U):=by unfold bhv;dsimp only;infer_instance
theorem bhv.sound(h:G.bhv V p j g B U)(hs:33*p.v≤p.s):
  G.dYF p.right V p j g B U:=by
 obtain⟨hl,hr,ht,hc⟩:=h
 have hi:=hc.sound V.b1
 rw[Nat.cast_zero,Nat.cast_sub ht,Nat.cast_mul,Nat.cast_sub hl.le,Nat.cast_ofNat,
   Nat.cast_add,gjR hs,gjS hs,gjS hs] at hi
 have h₂:=(Nat.cast_le (α:=ℚ)).mpr hr
 rw[Nat.cast_sub hl.le] at h₂
 refine⟨sub_pos.mpr (Nat.cast_lt.mpr hl),h₂,?_⟩
 unfold aas scalar
 rw[div_mul_eq_mul_div]
 exact hi
def dcl(G:gwU)(E V:giA)(p:giC)(wide:Bool):Prop:=
 let k:=gjO p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=gjO p.v E.b1 E.u1 p.s 144503 63003
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 (gw1 p.s p.v p.f p.rate wide∨gw0 E.b1 E.u1 p.s p.v p.f p.rate ∨
  (p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
   (p.f=118023^2∨E.b1≤251∧p.f=7766500000))) ∧
 amB p.right V∧0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.eps ∧
  p.rate*y*a*min (6*(720*(p.left+1))+3*k*p.f) (12*(720*(p.left+1))+k*p.f)
   ≤ p.eps^2*p.f*(q*6*p.f) ∧
  vertices E (fun j g=>vertices V (fun B U=>G.bhv V p j g B U))
instance:Decidable (G.dcl E V p wide):=by unfold dcl;dsimp only;infer_instance
theorem dcl.ticket(h:G.dcl E V p wide)(he:E.has j g)
  (hp:dLX 540 235 j g 0 0 0≤187475410):
  dNg j g p.s p.v p.f p.rate wide:=by
 obtain⟨_,hb,_,hu⟩:=he
 rcases h.1 with hw|hc|⟨hr,hb',hu',hf⟩
 · exact .inr ⟨hp,.inl hw⟩
 · obtain⟨hr,hg,he,hb',hu',hB⟩:=hc
   exact .inr ⟨hp,.inr ⟨hr,hb.trans hg,he,by omega,by omega,hB⟩⟩
 · refine .inl ⟨hr,by omega,h.2.2.2.1,by omega,?_⟩
   exact hf.imp_right fun h=>⟨hb.trans h.1,h.2,.inr hp⟩
theorem dcl.gT2(h:G.dcl E V p wide)(he:E.has j g)(hv:V.has B U):
  G.dYF p.right V p j g B U:=by
 obtain⟨_,_,_,hs,_,_,_,_,h₁,h₂,h₃,h₄⟩:=h
 have aux {a b:ℕ} (hh:vertices V (fun B U=>G.bhv V p a b B U)):
   G.dYF p.right V p a b B U:=by
  obtain⟨p₀,p₁,p₂,p₃⟩:=hh
  have hd:vertices V (fun B U=>G.dYF p.right V p a b B U):=
   ⟨p₀.sound hs,p₁.sound hs,p₂.sound hs,p₃.sound hs⟩
  exact hd.all (fun ha hb=>dYF.other ha hb) hv
 have hd:vertices E (fun j g=>G.dYF p.right V p j g B U):=
  ⟨aux h₁,aux h₂,aux h₃,aux h₄⟩
 exact hd.all (fun ha hb=>dYF.axis ha hb) he
def select(G:gwU)(E V:giA)(a:ℕ):Prop:=
 G.dcl E V (gw4 a) false ∧
  (if a >>> 295=0 then (gw4 a).rate=118023
   else G.dcl E V (gw4 (a >>> 295)) true)
instance (a:ℕ):Decidable (G.select E V a):=by unfold select;infer_instance
theorem select.take{a:ℕ}(h:G.select E V a)(wide:Bool):
  ∃p:giC,G.dcl E V p wide:=by
 obtain⟨h,f⟩:=h
 cases wide
 · exact⟨_,h⟩
 split at f
 · refine⟨gw4 a,?_,h.2⟩
   rcases h.1 with hf|hn
   · have:=hf.1
     omega
   exact .inr hn
 exact⟨_,f⟩
end aaa.aeP.gwU
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.gwU
open aaq Finset
variable{G:gwU}{p:giC}{E V:giA}{j g B U:ℕ}{wide:Bool}{m:ℚ}
theorem dcl.sound(h:G.dcl E V p wide)(he:E.has j g)(hv':V.has B U)
  (hmin:0<V.b0)(hp:G.gwR j g B U m):
  giE wide j g B U 0 0 m (G.aas j g B U V):=by
 let n:=G.ghR p.right j g B U-G.gTY p.right B U
 obtain⟨hn,ht,h₀⟩:=h.gT2 he hv'
 have heq:G.scalar p.right j g B U=n:=by
  unfold n scalar
  rw[Nat.cast_sub (Nat.cast_le (α:=ℚ) |>.mp (sub_nonneg.mp hn.le))]
 rw[heq] at hn ht h₀
 have hl:=Nat.cast_pos (α:=ℚ) |>.mp hn
 have hu:=Nat.cast_le (α:=ℚ) |>.mp ht
 have hnm:(n:ℚ)≤ m:=by rw[←heq];exact hp.bound hv' h.2.1
 have hupp:=hp.bho.bho.upper hp.bho.us hp.bho.ux
 refine⟨n,p.s,p.v,p.f,p.rate,p.eps,hnm,h.ticket he hupp,?_⟩
 intro box l hg
 obtain⟨_,_,hv,hs,hf,hr,her,hm,_⟩:=h
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/B≤144500/V.b0:=Nat.div_le_div_left hb hmin
 have hc:=h₀.weaken le_rfl le_rfl (Nat.succ_le_succ hd) hb'
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ha:0≤(a:ℚ)/q:=by positivity
 refine⟨hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq]
   exact h₀.pos
 · refine⟨Nat.cast_pos.mpr her,(a:ℚ)/q,ha,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (aRS hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact aSs hq h₂
   rw[hg.aDD,hg.aDD,←gjS hs,←gjS hs]
   apply gjQ hf hq
   have hg₁:=gjO.asC hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=gjO.asC hs he.2.1 he.2.2.2 hb' hw'
   refine le_trans ?_ hm
   change p.rate*gjO p.v j g p.s 144503 63003*a*_≤_
   gcongr
 have hzero:gjT p.v j g p.s 0 0=0:=by simp[gjT]
 rw[hg.volume_eq,hg.aDD,hg.aDD,hg.aDD,hzero,Nat.zero_add]
 intro J
 exact hc.valid
def aEe(E V:giA):giA:=
 ⟨max V.b0 (E.b0+1),max V.u0 (E.u0+3),V.b1,
  min V.u1 (min (E.u1+3*(V.b1-E.b0)) (E.b1+(V.b1-E.b0)+81))⟩
theorem gwR.aEe(h:G.gwR j g B U m)(hv:V.has B U)
  (he:E.has j g):(gwU.aEe E V).has B U:=by
 have hb:=h.width
 have hu:=h.weight
 have hx:=h.law
 have hd:=h.ati
 unfold gwU.aEe giA.has at *
 dsimp only
 exact⟨by omega,hv.2.1,by omega,by omega⟩
def asp(G:gwU)(j g B U:ℕ)(m:ℚ):Prop:=
 ∀wide, ∃μ,(dLX 144500 63000 B U 0 0 0:ℚ)+μ+(G.cost (B-j) (U-g):ℚ)
   ≤ gjs∧giE wide j g B U 0 0 m μ
theorem select.sound{a:ℕ}(s:G.select E (aEe E V) a)
  (he:E.has j g)(hp:G.gwR j g B U m)(hv:V.has B U):
  G.asp j g B U m:=by
 intro wide
 let W:=aEe E V
 have hw:=hp.aEe hv he
 have h₀:0<W.b0:=by unfold W aEe;dsimp only;omega
 have h₁:0<W.u0:=by unfold W aEe;dsimp only;omega
 have ho:dLX 144500 63000 B U 0 0 0 ≤
   dLX 144500 63000 W.b0 W.u0 0 0 0:=by
  rw[gj4 (h₀.trans_le hw.1) (h₁.trans_le hw.2.2.1),gj4 h₀ h₁]
  exact gw3 _ _ _ _ _ _ hw.1 hw.2.2.1
 obtain⟨p,hp'⟩:=s.take wide
 refine⟨G.aas j g B U W,?_,hp'.sound he hw h₀ hp⟩
 have hb:=hp.width
 have hu:=hp.weight
 have ht:G.cost (B-j) (U-g)+G.cost j g=G.cost B U:=by
  unfold cost
  rw[←Nat.mul_add,add_add_add_comm,←Nat.mul_add,←Nat.mul_add,
   Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
 unfold aas abe
 simp only[Nat.cast_add,←ht]
 linarith only[Nat.cast_le (α:=ℚ) |>.mpr ho]
end aaa.aeP.gwU
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.gwU
open aaq Finset
def valid(G:gwU)(V E:giA):Prop:=
 let x:=V.b1
 let y:=(aEe E V).u1
 E.b0≤E.b1∧E.u0≤E.u1∧E.b0+1≤x∧E.u0+3≤V.u1 ∧
 E.u0≤3*E.b1∧E.u0≤E.b1+81∧4939≤35*E.b1+118*E.u1 ∧
 E.u0-E.b1+(V.u0-E.u1-(V.b1-E.b0))≤81∧V.u0≤3*(V.b1-E.b0)+E.u1 ∧
 gw5 E.b0 E.u0≤giI E.b1 E.u1 ∧
 max (gjk V.b0 V.u0 (E.u0-E.b1))
  (max (84164+114*x+979*y) (55239+20*x+1400*y)) ≤
  giI E.b1 E.u1+G.a*(x-E.b0)+G.c*(y-E.u0)
variable{G:gwU}{p:giC}{E V:giA}{j g B U:ℕ}{wide:Bool}{m:ℚ}
instance:Decidable (G.valid V E):=by unfold valid;dsimp only;infer_instance
private theorem buffer{a c s t h b u x y X₀ Y₀ z:ℕ}
  (ha:s≤a)(hc:t≤c)(hb:b≤x)(hu:u≤y)(hx:x≤X₀)(hy:y≤Y₀)
  (h₀:h+s*x+t*y≤z+a*(x-b)+c*(y-u)):
  h+s*X₀+t*Y₀≤z+a*(X₀-b)+c*(Y₀-u):=by
 have h₁:=Nat.mul_le_mul_right (X₀-x) ha
 have h₂:=Nat.mul_le_mul_right (Y₀-y) hc
 have h₄:a*(x-b)+a*(X₀-x)=a*(X₀-b):=by rw[←Nat.mul_add,show x-b+(X₀-x)=X₀-b by omega]
 have h₅:c*(y-u)+c*(Y₀-y)=c*(Y₀-u):=by rw[←Nat.mul_add,show y-u+(Y₀-y)=Y₀-u by omega]
 have h₆:s*x+s*(X₀-x)=s*X₀:=by rw[←Nat.mul_add,Nat.add_sub_of_le hx]
 have h₇:t*y+t*(Y₀-y)=t*Y₀:=by rw[←Nat.mul_add,Nat.add_sub_of_le hy]
 omega
theorem gwR.valid(h:G.gwR j g B U m)(ha:114≤G.a)(hc:1400≤G.c)
  (hv:V.has B U)(he:E.has j g):G.valid V E:=by
 have hl:=h.aEe hv he
 have hh:=h.bho.cap.trans (Nat.cast_le.mpr
  (Nat.mul_le_mul_left giF (giI.mono he.2.1 he.2.2.2)))
 have hz:=Nat.le_of_mul_le_mul_left (Nat.cast_le.mp (h.bho.low.trans hh))
  (show 0<giF by decide)
 have ht:=h.mass.trans (add_le_add hh (show(G.agx (B-j) (U-g):ℚ)≤G.agx (B-E.b0) (U-E.u0) from
  Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.add_le_add
   (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left he.1 B))
   (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left he.2.2.1 U))))))
 unfold agx at ht
 rw[←Nat.cast_add,Nat.cast_le,←Nat.mul_add] at ht
 have hp:=Nat.le_of_mul_le_mul_left ht (show 0<giF by decide)
 rw[←Nat.add_assoc] at hp
 have hb:=h.width
 have hu:=h.weight
 have hq:=h.law
 have hd:=h.ati
 have hline:=h.bho.line
 have hg:=h.bho.ux
 obtain⟨h₁,h₂,h₃,h₄⟩:=hv
 obtain⟨h₅,h₆,h₇,h₈⟩:=he
 have hw:=hl.2.2.2
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
  by unfold gw5 at *;omega,max_le ?_ (max_le ?_ ?_)⟩
 · refine(gjk.mono h₁ h₃ (show E.u0-E.b1≤g-j by omega)).trans (hp.trans ?_)
   gcongr
 · exact buffer ha (show 979≤G.c by omega) (by omega) (by omega) h₂ hw
    ((gjk.base h.gw6 h.gw7 _).trans hp)
 exact buffer (show 20≤G.a by omega) hc (by omega) (by omega) h₂ hw
  ((show 55239+20*B+1400*U≤gjk B U (g-j) by
   have hB:=h.gw6
   have hU:=h.gw7
   unfold gjk
   dsimp only
   split_ifs<;>omega).trans hp)
def dLS(G:gwU)(V E:giA)(pay:Bool):gwS→Bool
 | .skip=> !decide (G.valid V E)
 | .pay a=>pay && decide (G.select E (aEe E V) a)
 | .fork u l r=>G.dLS V (E.giS u false) pay l && G.dLS V (E.giS u true) pay r
theorem dLS.sound{s:gwS}{pay:Bool}(ha:114≤G.a)(hc:1400≤G.c)
  (h:G.dLS V E pay s=true)(hp:G.gwR j g B U m)
  (hv:V.has B U)(he:E.has j g):pay=true∧G.asp j g B U m:=by
 induction s generalizing E with
 | skip=>simp[dLS,hp.valid ha hc hv he] at h
 | pay a=>
  simp only[dLS,Bool.and_eq_true,decide_eq_true_eq] at h
  exact⟨h.1,h.2.sound he hp hv⟩
 | fork u _ _ hl hr=>
  simp only[dLS,Bool.and_eq_true] at h
  rcases he.giS u with hx|hx
  · exact hl h.1 hx
  exact hr h.2 hx
def tiny(G:gwU)(V E:giA)(a:ℕ):Prop:=
 let p:=gw4 a
 let t:=gTZ E
 p.gSd E V t t∧p.left≤G.cost E.b0 E.u0
instance (a:ℕ):Decidable (G.tiny V E a):=by unfold tiny;dsimp only;infer_instance
def gwV(G:gwU)(V E:giA):gwS→Bool
 | .skip=>decide E.gT1
 | .pay a=>decide (G.tiny V E a)
 | .fork u l r=>G.gwV V (E.giS u false) l && G.gwV V (E.giS u true) r
theorem gwV.sound{s:gwS}(h:G.gwV V E s=true)
  (hp:Frugal19 j g m)(hv:V.has B U)(he:E.has j g)
  (hpos:0<V.b0)(wide:Bool):
  ∃μ,μ≤(G.cost j g:ℚ)∧giE wide j g B U 0 0 m μ:=by
 induction s generalizing E with
 | skip=>exact(hp.gT0 he (of_decide_eq_true h)).elim
 | pay a=>
  have ha:G.tiny V E a:=of_decide_eq_true h
  have ht:(gTZ E:ℚ)≤ m:=by
   refine le_trans ?_ hp.low
   have hb:=he.1
   have hu:=he.2.2.1
   exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (by unfold gw5;omega))
  have hg:G.cost E.b0 E.u0≤G.cost j g:=
   Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ he.1) (Nat.mul_le_mul_left _ he.2.2.1))
  refine⟨_,?_,ha.1.sound he hv hpos wide (x:=1) (y:=0) zero_le_one le_rfl
   (by norm_num) le_rfl le_rfl (by simp) ht⟩
  simpa using (Nat.cast_le (α:=ℚ) |>.mpr (ha.2.trans hg))
 | fork u _ _ hl hr=>
  simp only[gwV,Bool.and_eq_true] at h
  rcases he.giS u with hx|hx
  · exact hl h.1 hx
  exact hr h.2 hx
end aaa.aeP.gwU
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{S:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E V:giA}{A C j g B U:ℕ}{t:ℚ}
structure gSZ(A C j g:ℕ) (t:ℚ) (S:Finset α) (b u:α→ℕ) (m:α→ℚ):Prop where
 nonempty:S.Nonempty
 hB:j+(∑i∈S,b i)≤335
 hU:g+(∑i∈S,u i)≤145
 hD:g-j+(∑i∈S,(u i-b i))≤81
 prime:gi2 j g t
 extra:∀i∈S,Frugal19 (b i) (u i) (m i)∧m i≤(gjc A C (b i) (u i):ℚ)
 mass:((giF*gjk (j+∑i∈S,b i) (g+∑i∈S,u i)
  (g-j + ∑i∈S,(u i-b i)):ℕ):ℚ)≤t+∑i∈S,m i
def gTu(wide:Bool)(j g:ℕ)(t:ℚ)(S:Finset α)
  (b u:α→ℕ)(m:α→ℚ):Prop:=
 let B:=j + ∑i∈S,b i
 let U:=g + ∑i∈S,u i
 ∃(μ:ℚ) (ν:α→ℚ),(dLX 144500 63000 B U 0 0 0:ℚ)+μ+(∑i∈S,ν i) ≤
  gjs∧giE wide j g B U 0 0 t μ ∧
  ∀i∈S,giE wide (b i) (u i) B U 0 0 (m i) (ν i)
namespace gSZ
variable{G:gwU}
theorem basic(h:gSZ A C j g t S b u m):
  1≤ ∑i∈S,b i∧3≤ ∑i∈S,u i ∧
  (∑i∈S,u i)≤3*(∑i∈S,b i) ∧
  (∑i∈S,u i)≤(∑i∈S,b i) + ∑i∈S,(u i-b i):=by
 have hw:(∑i∈S,u i)≤3*(∑i∈S,b i):=by
  rw[mul_sum]
  exact sum_le_sum fun j hj=>(h.extra j hj).1.ux
 obtain⟨i,hi⟩:=h.nonempty
 have hn:=(h.extra i hi).1.us.trans (single_le_sum
  (f:=u) (fun _ _=>Nat.zero_le _) hi)
 refine⟨by omega,hn,hw,?_⟩
 rw[←sum_add_distrib]
 exact sum_le_sum fun j hj=>by omega
theorem extent(h:gSZ A C j g t S b u m):
  (⟨14,6,335,145⟩:giA).has (j+∑i∈S,b i) (g+∑i∈S,u i):=by
 obtain⟨ha,hc,_⟩:=h.basic
 exact⟨Nat.add_le_add h.prime.aaS ha,h.hB,Nat.add_le_add h.prime.us hc,h.hU⟩
theorem crown(h:gSZ G.a G.c j g t S b u m):
  G.gwR j g (j+∑i∈S,b i) (g+∑i∈S,u i) t:=by
 obtain⟨ha,hc,hx,hz⟩:=h.basic
 have hd:=h.hD
 refine⟨h.prime,by omega,by omega,by omega,by omega,h.hB,h.hU,?_⟩
 have hh:=sum_le_sum (s:=S) fun i hi=>(h.extra i hi).2
 unfold gjc at hh
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hh
 rw[Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
 refine le_trans ?_ (h.mass.trans (add_le_add le_rfl hh))
 exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (gjk.mono le_rfl le_rfl (Nat.le_add_right _ _)))
def scope(V:giA):giA:=⟨13,3,V.b1-1,V.u1-3⟩
theorem close(h:gSZ G.a G.c j g t S b u m)
  (hv:V.has (j+∑i∈S,b i) (g+∑i∈S,u i))(wide:Bool)
  {s l:gwS}{pay:Bool}(ha:114≤G.a)(hc:1400≤G.c)(hp:0<V.b0)
  (hf:G.dLS V (scope V) pay s=true)
  (hl:pay=true→G.gwV V gwW l=true):gTu wide j g t S b u m:=by
 classical
 obtain⟨hB,hU,_⟩:=h.basic
 have he:(scope V).has j g:=by
  obtain⟨_,hx,_,hy⟩:=hv
  exact⟨h.prime.aaS,by dsimp[scope];omega,h.prime.us,by dsimp[scope];omega⟩
 obtain⟨hpay,hclear⟩:=gwU.dLS.sound ha hc hf h.crown hv he
 obtain⟨μ,hμ,h₁⟩:=hclear wide
 have aux (i) (hi:i∈S):=
  gwU.gwV.sound (hl hpay) (h.extra i hi).1 hv (h.extra i hi).1.extent hp wide
 choose! ν hν h₂ using aux
 refine⟨μ,ν,?_,h₁,h₂⟩
 have hg:=sum_le_sum hν
 unfold gwU.cost at hg
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hg
 rw[Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at hμ
 exact(add_le_add le_rfl hg).trans hμ
end gSZ
def gTt(A C:ℕ)(V:giA):Prop:=
 ∀{α:Type*} {S:Finset α} {b u:α→ℕ} {m:α→ℚ} {j g:ℕ} {t:ℚ},
  gSZ A C j g t S b u m→V.has (j+∑i∈S,b i) (g+∑i∈S,u i) →
  ∀wide,gTu wide j g t S b u m
theorem gTt.dLS(s t:ℕ)(p l:gwS)(pay:Bool)
  (h:114≤A∧1400≤C∧0<V.b0 ∧
   (gwU.mk A C s t).dLS V (gSZ.scope V) pay p=true ∧
   (pay=true→(gwU.mk A C s t).gwV V gwW l=true)):
  gTt A C V:=
 fun hm hv wide=>gSZ.close hm hv wide h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
universe v
theorem gTt.gkL{V₀ V₁:giA}(a:gTt.{v} A C V₀)(b:gTt.{v} A C V₁)
  (h:∀x y,V.has x y→V₀.has x y∨V₁.has x y):gTt.{v} A C V:=by
 intro α S b' u m j g t p hv
 rcases h _ _ hv with h₀|h₁
 · exact a p h₀
 exact b p h₁
end aaa.aeP
end
end
end
section
section
namespace aaa.aeP
/-- Prefix maxima of the individual price over the residual affine rate.
An additive offset keeps the entries in the natural numbers. -/
def gXa (b : ℕ) : ℕ :=
  (if b < 94 then (if b < 47 then (if b < 30 then (if b < 23 then (if b < 17 then (if b < 13 then 0 else 0x1a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) else (if b < 20 then 0x1a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b599680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x1a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5996807d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) else (if b < 25 then (if b < 24 then 0x1a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d0da686d34369a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5996807d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x1bfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6fefb7f7dbfbedfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b599680a8c054600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) else (if b < 26 then 0x1e6d2f36979b4bcda5e6d2f36979b4bcda5e6d2f36979b4bcda5e6d2f36979b4bcda5e6d2f36979b4bcda5e6d2f36979b4bcda5e6d2f36979b4bcda5e6d2f36979b4bcda5e6d2f36979b4bcda5e6d2f36979b4bcda5e6d2f36979b4bcda5e6d2f36979b4bcda5e6d2f36979b4bcda5e6d2f36979b4bcda5e6d2f36979b4bcda5e6d2f36979b4bcda5e6d2f36979b4bcda5e6d2f36979b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c226054600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else (if b < 27 then 0x20dcf06e78373c1b9e0dcf06e78373c1b9e0dcf06e78373c1b9e0dcf06e78373c1b9e0dcf06e78373c1b9e0dcf06e78373c1b9e0dcf06e78373c1b9e0dcf06e78373c1b9e0dcf06e78373c1b9e0dcf06e78373c1b9e0dcf06e78373c1b9e0dcf06e78373c1b9e0dcf06e78373c1b9e0dcf06e78373c1b9e0dcf06e78373c1b9e0dcf06e78373c1b9e0dcf06e78373c1b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c226054600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x215650ab2855942aca15650ab2855942aca15650ab2855942aca15650ab2855942aca15650ab2855942aca15650ab2855942aca15650ab2855942aca15650ab2855942aca15650ab2855942aca15650ab2855942aca15650ab2855942aca15650ab2855942aca15650ab2855942aca15650ab2855942aca15650ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c226070803840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) else (if b < 34 then (if b < 32 then (if b < 31 then 0x234c91a648d324699234c91a648d324699234c91a648d324699234c91a648d324699234c91a648d324699234c91a648d324699234c91a648d324699234c91a648d324699234c91a648d324699234c91a648d324699234c91a648d324699234c91a648d324699234c91a648d324699234c91a648d324699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c22608ca04650232800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x26d4536a29b514da8a6d4536a29b514da8a6d4536a29b514da8a6d4536a29b514da8a6d4536a29b514da8a6d4536a29b514da8a6d4536a29b514da8a6d4536a29b514da8a6d4536a29b514da8a6d4536a29b514da8a6d4536a29b514da8a6d4536a29b514da8a6d4536a29b514da8a6d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c22608ca04650232800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) else (if b < 33 then 0x28ecb4765a3b2d1d968ecb4765a3b2d1d968ecb4765a3b2d1d968ecb4765a3b2d1d968ecb4765a3b2d1d968ecb4765a3b2d1d968ecb4765a3b2d1d968ecb4765a3b2d1d968ecb4765a3b2d1d968ecb4765a3b2d1d968ecb4765a3b2d1d968ecb4765a3b2d1d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c22608ca04650232800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x298214c10a6085304298214c10a6085304298214c10a6085304298214c10a6085304298214c10a6085304298214c10a6085304298214c10a6085304298214c10a6085304298214c10a6085304298214c10a6085304298214c10a6085304298214c10a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d5404650232800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) else (if b < 40 then (if b < 37 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d540514028a014500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d5405f502fa817d40bea000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) else (if b < 41 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d5406d6036b01b580dac06d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else (if b < 44 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d542d4f836b01b580dac06d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d542d4f83c281e140f0a078503c28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))) else (if b < 71 then (if b < 57 then (if b < 51 then (if b < 49 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d542d4f84330219810cc086604330219800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d542d4f9643eaab610cc086604330219800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) else (if b < 54 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d542d4f9643eaab6122a0915048a82454122a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d542d4f9643eaab613ec09f604fb027d813ec09f6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) else (if b < 64 then (if b < 61 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d542d4f9643eaab653b00ad7056b82b5c15ae0ad7056b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d542d4f9643eaab653b00b8605c302e18170c0b8605c302e18000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) else (if b < 65 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d542d4f9643eaab653b00c6706338319c18ce0c6706338319c18ce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else (if b < 67 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d542d4f9643eac295614ab0a55852319c18ce0c6706338319c18ce00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d542d4f9643eac295614ab0a5585235201a900d4806a4035201a900d480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) else (if b < 81 then (if b < 74 then (if b < 73 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d542d4f9643eac295614ab0a5585237dc1bee0df706fb837dc1bee0df706fb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d542d4f9686cb4365a1b2d0d9686cb4365a1b0df706fb837dc1bee0df706fb800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) else (if b < 78 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d542d4f9686cb4365a1b2d0d9686cb4365a1b0ed8076c03b601db00ed8076c03b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265d542d4f9686cb4365a1b2d0d9686cb4365a1b0f8707c383e1c1f0e0f8707c383e1c1f0e000000000000000000000000000000000000000000000000000000000000000000000000000000000)) else (if b < 88 then (if b < 84 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265dc62ee317718bb8c5dc62ee317718bb8c5dc62ee31771841a020d010680834041a020d0106800000000000000000000000000000000000000000000000000000000000000000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265dc62ee317718bb8c5dc62ee317718bb8c5dc62ee31771845242292114908a4845242292114908a48000000000000000000000000000000000000000000000000000000000000000000000000) else (if b < 89 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2265dc62ee317718bb8c5dc62ee317718bb8c5dc62ee31771847e023f011f808fc047e023f011f808fc047e000000000000000000000000000000000000000000000000000000000000000000000 else (if b < 91 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c08fc047e023f011f808fc047e000000000000000000000000000000000000000000000000000000000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c096c84b6425b212d9096c84b6425b20000000000000000000000000000000000000000000000000000000000000000)))))) else (if b < 185 then (if b < 118 then (if b < 105 then (if b < 98 then (if b < 97 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c09dd04ee8277413ba09dd04ee8277413ba000000000000000000000000000000000000000000000000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c17904bbf95d9693ba09dd04ee8277413ba000000000000000000000000000000000000000000000000000000000000) else (if b < 101 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c17904bbf95d9694690a34851a428d214690a3480000000000000000000000000000000000000000000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c17904bbf95d96954a0aa5055282a94154a0aa505528000000000000000000000000000000000000000000000000000)) else (if b < 111 then (if b < 108 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c17904bbf95d96acd656176ad4a549815f90afc857e42bf200000000000000000000000000000000000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c17904bbf95d96acd656176ad4a549816da0b6d05b682db416da0000000000000000000000000000000000000000000) else (if b < 113 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c17904bbf95d96acd656176ad4a549817bb0bdd85eec2f7617bb0bdd800000000000000000000000000000000000000 else (if b < 115 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c17904bbf95d96acd656176ad4a5498279753310950a481ca2f20bdd800000000000000000000000000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c17904bbf95d96acd656176ad4a5498279753310950a481ca2f20c35061a80000000000000000000000000000000000)))) else (if b < 129 then (if b < 125 then (if b < 121 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c17904bbf95d96acd656176ad4a5498279753310950a481ca2f20ca58652c3296000000000000000000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c17904bbf95d96acd656176ad4a5498279753310950a481ca2f2103327e4c3de19e93c0000000000000000000000000) else (if b < 128 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c17904bbf95d96acd656176ad4a5498279753310950a481ca2f2103327e4c3de19e93cedea000000000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c17904bbf95d96acd656176ad4a5498279753310950a481ca2f2103327e4c3de19e93cedea6ef000000000000000000)) else (if b < 161 then (if b < 131 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c17904bbf95d96acd656176ad4a5498279753310950a481ca2f2103327e4c3de19e93cedea74e600000000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c2266018300c18060c0306018300c18060c0306018300c18060c0306018300c17904bbf95d96acd656176ad4a5498279753310950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000) else (if b < 169 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c22660723039181c8c0e460723039181c8c0e460723039181c8c0e46018300c17904bbf95d96acd656176ad4a5498279753310950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000 else (if b < 177 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c279613cb09e584f2c279613cb09e584f2c279613cb09e584f2c2796053b00c17904bbf95d96acd656176ad4a5498279753310950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c42c6216310b18858c42c6216310b18858c42c6216310b18858c42c6111b00c17904bbf95d96acd656176ad4a5498279753310950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000))))) else (if b < 257 then (if b < 217 then (if b < 201 then (if b < 193 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c6076303b181d8c0ec6076303b181d8c0ec6076303b181d8c0ec60761e1b00c17904bbf95d96acd656176ad4a5498279753310950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5361a1b4d02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968c819640cb20659032c819640cb20659032c819640cb20659032c81962ccb00c17904bbf95d96acd656176ad4a5498279753310950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000) else (if b < 209 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038f96179b4bace9c99adfdf6d15b5f05a87ad23d681db40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b5a05ad02d6816b40b59968ca3a651d328e99474ca3a651d328e99474ca3a651d328e99474ca3a63bc300c17904bbf95d96acd656176ad4a5498279753310950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c699221ed0ab2855942aca15650ab2855942aca15650ab2855941b9e0038fb827bc13ce4de2caed8b75afba4bdcadce33f708637b51b92edbb76cadb61f9b0fcd87e6c3f361f9b0fcd87e6c3f361f9b0fcd87e6c3f361f9b0fcd87e6c3f361f9b0fcd02d6816b40b5a05ad02d6816b40b59968cc736639b31cd98e6cc736639b31cd98e6cc736639b31cd98e6cc7364b6300c17904bbf95d96acd656176ad4a5498279753310950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000)) else (if b < 233 then (if b < 225 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c69922f0117808bc045e022f0117808bc045e022f0117808bc04553622170eba8544c199a082700007ed4bed2dee90f4e5793dbc021db1cec7d74edba245cbaae45f71d538ea9c754e3aa71d538ea9c754e3aa71d538ea9c754e3aa71d538ea9c754d3a069d034e81a740d02d6816b40b59f48cfa467d233e919f48cfa467d233e919f48cfa467cbb3de99e9acf1165e8300c17904bbf95d96acd656176ad4a5498279753310950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f9107c7d363e9b1f4d8fa6c7d363e9b1f4d8fa6c7d363e9b1f4d8fa6c7d363e9b1f4d8f21467922ecd13128845437e21359070e8233406c9fde6fda87d5d3e4c1ec42f46279433c22ddee6ef7377b9bbdcddee6ef7377b9bbaf1dd78eebc775e3baf1dd78dcb76e5bb72ddb96ed4936a49b524da926d4936a49b524da918d4746a2535039a784d365697c349f1a3e4d15966e5300c17904bbf95d96acd656176ad4a5498279753310950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000) else (if b < 241 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d452c3f93c9c9e4e4f27279393c9c9e4e4f27279393c9c9e4e4f27279393c9c9e4e4f27279393c9c9e4e4f2726cc9207c8516395719cf8b72c4fb221cb0f5d86104294a0dd904e3815c401adfbf8fd5b7eadbf56dfab6fd5b7eadbe8f9f47cfa3e7d1f3e8f9f47ce63e731f398f9cc7cdc2f6e17b7079b7f6dbc56dbf36c91b572da3d6cd7b6445b0c6d7a66b6d35801aa32d425682b303057904bbf95d96acd656176ad4a5498279753310950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000 else (if b < 249 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc066d4530339819cc0ce606730339819cc0ce606730339819cc0ce606730339819cc0ce606730339819cc0ce606730339819cc0ce60372cfa94e3c9a0e465b21618ee6c6ed62fe51598898c441ca1b4b0b3c859e42cf216790b3c859e416720b39059c82ce416720b38ef8c77c63be31df18e4e6723f39011c6eee2d97115385a5c130dfb66f623770db966db946d34b64c1afd8d69d693f3088d7904bbf95d96acd656176ad4a5498279753310950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2cfc06732d39969ccb4e65a732d39969ccb4e65a732d39969ccb4e65a732d39969ccb4e65a732d39969ccb4e65a732d39969ccb4e65a732d39969ccb4e65a6bdb33da97f64b61a52c726b491ee4836a3b5d1a598cb8c65c632e319718cb8c452a2295114a88a54452a2294fa077ce6be60df24eedea768c3b0d5d680ea3a7491b9fedcd88e57d721438b0dc2a4dfd36f24372c9b622d9676bda357e9a876d276685733b919a34cb5164c5ac8f934f2950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000)))) else (if b < 297 then (if b < 273 then (if b < 265 then 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60851d968ecb4765a3b2d09da84ed4276a13b509da84ed4276a13b509da84ed4276a13b509da84ed4276a13b509da84ed4276a13b509da84ed4276a13b509da84ed4276a13b509da84ed4276a1304fea67643381a9a72cc60e5be92a3893e849f424fa127d093e8476623b311d8e8eba475323a2904e88223c0e5605a6f6fc7ae03d1c9e628f1a578133ba61d9f6eb4f74cab9f39cbf4e41b7118380f1bc7edc3a6d1736071ac0cd3ed68e933edd9b3ccb8764c5ac8f934f2950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000 else 0x298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a62a5315298a94c54a60852ff697fb4bfda5fed2ff697fb4bfda5fed2ff697fb4bfda5fed2ff697fb4bfda5fed2ff697fb4bfda5fed2ff697fb4bfda5fed2ff697fb4bfda5fed2ff697fb4bfda5fed2ff697fb4bfda5fed2ff697fb49c6a319509b27ced3a509bb7cd9666cb336599b2ccadae561b2aa095124a66251f90fe2876cc3702192d00227f3d3f309f5f4f9227b9dbd519e684f13077893b3a1d564e8727314b8f5dc2fadf1d6e5bb6935afc2d5736983342659c62cbcd64c5ac8f934f2950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000) else (if b < 281 then 0x2a72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5ea72f5397a9cbd4e5e9e6f4aa3a3b0514468a234511a288ce5c2715d37dd9b7dcd82e6a151afd8cc64602a2cef096483a8c14ba05f700ba7f353f035f346f72c7a54bc86ddf08ece3751d39e25c9a6e2186fac3725db3a8d7116a28b464d9db6cc2964c5ac8f934f2950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000 else (if b < 289 then 0x2b5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ad73d6b9eb5cf5ae7ab9e546f69b0b4912a48951d128c3f44e6a1ced091281b925d791fd4883a4023125a87ecc352a1559080082a3c0a05ff60fcd27cf5bdbe9e800f0fe76fb3aba1cfaae4bf70d3b7a35b6ead85e6aa5b48f59e6ccc3864c5ac8f934f2950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000 else 0x2c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6c36361b1b0d8d86c6ba175816ab6dd5646a84f5287a86bd3c629a95314b9781cb2b6548f1bec8c7fc581225f70fe58661c26560cb903197fe63f1e1f236f5b879283bb8dd6e8e8027247b8479bb5cda426b6db4deda046ccd664cb2c8f934f2950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000))) else (if b < 313 then (if b < 305 then 0x2d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b968dcb46e5a372d1b96708b2b3d8edec3ef5ff8aeefd6edeb3013c819ce74dc326877253990ef479da3603178189fa4417a197b091482b1406a5fbd4fa267b2f3ca4ddd8ceaf97396b8d8dbf3adbdc6c11351c5a194cd2f64d1ac8f934f2950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000 else 0x38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a38351c1a8e0d4706a361eb86b2af00cdbda234cee2566462c8f934f2950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000) else (if b < 321 then 0x38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea38751c3a8e1d470ea36f4f8c1eb11c4e8222746ef21664aac8f934f2950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000 else (if b < 329 then 0x38c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b8c2dc616e30b7185b7d9f91f8b369cf5de2beef06966722c8f934f2950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000 else 0x38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb38f59c7ace3d671eb389159689b525cff8a2ecaf0ea66722c8f934f2950a481ca2f2103327e4c3de19e93cedea760b3b058000000000000)))))))
def gWJ (b u : ℕ) : ℕ := (gXa b >>> (17*u)) % 131072
def gV9 (b u : ℕ) := gWJ (min 335 b) (min 145 u)
def gWK (b u : ℕ) : Prop :=
  gWJ (b-1) u ≤ gWJ b u ∧
  gWJ b (u-1) ≤ gWJ b u ∧
  (13 ≤ b → 3 ≤ u → u ≤ 3*b → u ≤ b+81 → 4939 ≤ 35*b+118*u →
    giI b u + 60000 ≤ gWJ b u + 200*b+1500*u ∧ 0 < gWJ b u)
instance (b u : ℕ) : Decidable (gWK b u) := by unfold gWK;infer_instance
def gW9 (a : ℕ) : Bool :=
  (List.range 14).all fun n => (List.range 146).all fun u => decide (gWK (a+n) u)
theorem gW9.take {a b u : ℕ} (h : gW9 a = true)
    (hb : a ≤ b) (hc : b < a+14) (hu : u ≤ 145) : gWK b u := by
  have hd := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h (b-a) (List.mem_range.mpr (by omega))) u
    (List.mem_range.mpr (by omega)))
  rwa [Nat.add_sub_of_le hb] at hd
private theorem gWL : gW9 0 = true :=Kq
private theorem gWO : gW9 14 = true :=Kq
private theorem gWZ : gW9 28 = true :=Kq
private theorem gW4 : gW9 42 = true :=Kq
private theorem gW5 : gW9 56 = true :=Kq
private theorem gW6 : gW9 70 = true :=Kq
private theorem gW7 : gW9 84 = true :=Kq
private theorem gW8 : gW9 98 = true :=Kq
private theorem gWM : gW9 112 = true :=Kq
private theorem gWN : gW9 126 = true :=Kq
private theorem gWP : gW9 140 = true :=Kq
private theorem gWQ : gW9 154 = true :=Kq
private theorem gWR : gW9 168 = true :=Kq
private theorem gWS : gW9 182 = true :=Kq
private theorem gWT : gW9 196 = true :=Kq
private theorem gWU : gW9 210 = true :=Kq
private theorem gWV : gW9 224 = true :=Kq
private theorem gWW : gW9 238 = true :=Kq
private theorem gWX : gW9 252 = true :=Kq
private theorem gWY : gW9 266 = true :=Kq
private theorem gW0 : gW9 280 = true :=Kq
private theorem gW1 : gW9 294 = true :=Kq
private theorem gW2 : gW9 308 = true :=Kq
private theorem gW3 : gW9 322 = true :=Kq
theorem gWJ.step {b u : ℕ} (hb : b ≤ 335) (hu : u ≤ 145) :
    gWK b u := by
  by_cases h0 : b < 0+14
  · exact gW9.take gWL (by omega) (by omega) hu
  by_cases h14 : b < 14+14
  · exact gW9.take gWO (by omega) (by omega) hu
  by_cases h28 : b < 28+14
  · exact gW9.take gWZ (by omega) (by omega) hu
  by_cases h42 : b < 42+14
  · exact gW9.take gW4 (by omega) (by omega) hu
  by_cases h56 : b < 56+14
  · exact gW9.take gW5 (by omega) (by omega) hu
  by_cases h70 : b < 70+14
  · exact gW9.take gW6 (by omega) (by omega) hu
  by_cases h84 : b < 84+14
  · exact gW9.take gW7 (by omega) (by omega) hu
  by_cases h98 : b < 98+14
  · exact gW9.take gW8 (by omega) (by omega) hu
  by_cases h112 : b < 112+14
  · exact gW9.take gWM (by omega) (by omega) hu
  by_cases h126 : b < 126+14
  · exact gW9.take gWN (by omega) (by omega) hu
  by_cases h140 : b < 140+14
  · exact gW9.take gWP (by omega) (by omega) hu
  by_cases h154 : b < 154+14
  · exact gW9.take gWQ (by omega) (by omega) hu
  by_cases h168 : b < 168+14
  · exact gW9.take gWR (by omega) (by omega) hu
  by_cases h182 : b < 182+14
  · exact gW9.take gWS (by omega) (by omega) hu
  by_cases h196 : b < 196+14
  · exact gW9.take gWT (by omega) (by omega) hu
  by_cases h210 : b < 210+14
  · exact gW9.take gWU (by omega) (by omega) hu
  by_cases h224 : b < 224+14
  · exact gW9.take gWV (by omega) (by omega) hu
  by_cases h238 : b < 238+14
  · exact gW9.take gWW (by omega) (by omega) hu
  by_cases h252 : b < 252+14
  · exact gW9.take gWX (by omega) (by omega) hu
  by_cases h266 : b < 266+14
  · exact gW9.take gWY (by omega) (by omega) hu
  by_cases h280 : b < 280+14
  · exact gW9.take gW0 (by omega) (by omega) hu
  by_cases h294 : b < 294+14
  · exact gW9.take gW1 (by omega) (by omega) hu
  by_cases h308 : b < 308+14
  · exact gW9.take gW2 (by omega) (by omega) hu
  exact gW9.take gW3 (by omega) (by omega) hu
theorem gWJ.mono {i j u v : ℕ} (h : i ≤ j) (g : u ≤ v)
    (hj : j ≤ 335) (hv : v ≤ 145) : gWJ i u ≤ gWJ j v := by
  refine le_trans (b:=gWJ j u) ?_ ?_
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      exact (ih (by omega)).trans (gWJ.step hj (g.trans hv)).1
  induction v, g using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    exact (ih (by omega)).trans (gWJ.step hj hv).2.1
theorem gV9.mono {b c u v : ℕ} (h : b ≤ c) (g : u ≤ v) :
    gV9 b u ≤ gV9 c v := by
  unfold gV9
  apply gWJ.mono <;> omega
theorem gV9.take {b u : ℕ} (hb : b ≤ 335) (hu : u ≤ 145)
    (h : 13 ≤ b) (g : 3 ≤ u) (hs : u ≤ 3*b) (hd : u ≤ b+81) (hl : 4939 ≤ 35*b+118*u) :
    giI b u + 60000 ≤ gV9 b u + 200*b+1500*u ∧ 0 < gV9 b u := by
  unfold gV9
  rw [min_eq_right hb,min_eq_right hu]
  exact (gWJ.step hb hu).2.2 h g hs hd hl
end aaa.aeP
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
structure gwX where
 offset:ℤ
 b:ℤ
 u:ℤ
 x:ℤ
 y:ℤ
namespace gwX
variable{a b c d j g A C D F B U:ℕ}{x y:ℚ}
def eval(G:gwX)(j g B U:ℕ):ℤ:=
 giF*(G.offset+G.b*j+G.u*g+G.x*B+G.y*U)
theorem combine(G:gwX)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d)
  (hB:(B:ℚ)=x*A+y*D)(hU:(U:ℚ)=x*C+y*F):
  (G.eval j g B U:ℚ)=x*G.eval a b A C+y*G.eval c d D F:=by
 unfold eval
 push_cast
 rw[ha,hb,hB,hU]
 linear_combination -((giF:ℚ)*G.offset)*hs
end gwX
structure gwY where
 fee:gwX
 tax:ℕ
namespace gwY
open gwU
def net(G:gwY)(j g B U:ℕ)(z:ℚ):=
 (G.fee.eval j g B U:ℚ)-G.tax*(z+1)
structure dYF(G:gwY) (V:giA) (p:giC)
  (j g B U:ℕ)(z:ℚ):Prop where
 pos:0<z
 cap:z≤p.left
 bGl:gjH (gTX p.v j g p.s) (gjT p.v j g p.s B U) 0
  (gjT p.v j g p.s 144503 63003+p.eps) ((720/p.f)*z)
  (144500/V.b0+1) V.b1 (gjT p.v j g p.s B U) (G.net j g B U z) p.slope
variable{G:gwY}{R:gwX}{V:giA}{p:giC}
 {a b c d j g B U:ℕ}{x y z z₁ z₂:ℚ}
theorem dYF.mix{A C D F:ℕ}(h:dYF G V p a b A C z₁)(h':dYF G V p c d D F z₂)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d)
  (hB:(B:ℚ)=x*A+y*D)(hU:(U:ℚ)=x*C+y*F)
  (he:z=x*z₁+y*z₂)
  (hM:gjT p.v j g p.s B U=x*gjT p.v a b p.s A C+y*gjT p.v c d p.s D F):
  dYF G V p j g B U z:=by
 have aux (t:ℚ):t=x*t+y*t:=by rw[←add_mul,hs,one_mul]
 constructor
 · rw[he]
   rcases hx.eq_or_lt with hx|hx
   · subst x
     rw[zero_add] at hs
     simpa[hs] using h'.pos
   exact add_pos_of_pos_of_nonneg (mul_pos hx h.pos) (mul_nonneg hy h'.pos.le)
 · rw[he]
   exact(add_le_add (mul_le_mul_of_nonneg_left h.cap hx)
    (mul_le_mul_of_nonneg_left h'.cap hy)).trans_eq (aux _).symm
 refine h.bGl.mix h'.bGl hx hy hs ?_ hM (aux _) ?_ ?_ hM ?_
 · unfold gTX
   dsimp only
   rw[ha,hb]
   ring
 · unfold gjT
   dsimp only
   rw[ha,hb]
   linear_combination aux p.eps
 · rw[he]
   ring
 apply le_of_eq
 unfold net
 rw[he,G.fee.combine hs ha hb hB hU]
 linear_combination -(G.tax:ℚ)*hs
theorem dYF.axis(h:dYF G V p a b B U (R.eval a b B U))
  (h':dYF G V p c d B U (R.eval c d B U))
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d):
  dYF G V p j g B U (R.eval j g B U):=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs ha hb (aux _) (aux _) (R.combine hs ha hb (aux _) (aux _)) ?_
 unfold gjT
 dsimp only
 rw[ha,hb]
 ring
theorem dYF.other(h:dYF G V p j g a b (R.eval j g a b))
  (h':dYF G V p j g c d (R.eval j g c d))
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(B:ℚ)=x*a+y*c)(hb:(U:ℚ)=x*b+y*d):
  dYF G V p j g B U (R.eval j g B U):=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs (aux _) (aux _) ha hb (R.combine hs (aux _) (aux _) ha hb) ?_
 unfold gjT
 dsimp only
 rw[ha,hb]
 ring
theorem dYF.segment(h:dYF G V p j g B U z₁)(h':dYF G V p j g B U z₂)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)(he:z=x*z₁+y*z₂):
  dYF G V p j g B U z:=by
 have aux (t:ℚ):t=x*t+y*t:=by rw[←add_mul,hs,one_mul]
 exact h.mix h' hx hy hs (aux _) (aux _) (aux _) (aux _) he (aux _)
end gwY
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
structure gUa where
 V:giA
 F:giA
 E:giA
namespace gUa
variable(Q:gUa)
def gV7:=min Q.F.b1 (Q.V.b1-Q.E.b0-1)
def gWb:=min Q.F.u1 (Q.V.u1-Q.E.u0-3)
def aEe:giA:=
 ⟨max Q.V.b0 (Q.E.b0+1+max Q.F.b0 ((4939-118*Q.gWb+34)/35)),
  max Q.V.u0 (Q.E.u0+3+max Q.F.u0 ((4939-35*Q.gV7+117)/118)),Q.V.b1,
  min Q.V.u1 (min (Q.E.u1+3*(Q.V.b1-Q.E.b0)) (Q.V.b1+Q.E.b1-Q.E.b0+81))⟩
def cap:=gV9 Q.gV7 Q.gWb
def asW:=gjk Q.V.b0 Q.V.u0 (Q.E.u0-Q.E.b1+(Q.F.u0-Q.F.b1))
def lower(r:ℕ):gwX:=
 if r%4=0 then ⟨144164-(Q.cap:ℤ),200,1500,-86,-521⟩
 else if r%4=1 then ⟨115239-(Q.cap:ℤ),200,1500,-180,-100⟩
 else if r%4=2 then ⟨(Q.asW:ℤ)+60000-Q.cap,200,1500,-200,-1500⟩
 else ⟨gw5 Q.E.b0 Q.E.u0,0,0,0,0⟩
def upper(r:ℕ):gwX:=
 if r<4 then ⟨giI Q.E.b1 Q.E.u1,0,0,0,0⟩
 else ⟨(gV9 Q.E.b1 Q.E.u1:ℤ)-60000,200,1500,0,0⟩
end gUa
namespace gwY
open gwU
def bhv(G:gwY)(V:giA)(p:giC)
  (R:gwX)(j g B U:ℕ):Prop:=
 let n:=R.eval j g B U
 let a:=G.fee.eval j g B U-G.tax*(n+1)
 let k:=gjO p.v j g p.s B U
 let z:=gjO p.v j g p.s 144503 63003+p.eps
 let h:=gjN p.v j g p.s
 0<n∧n≤p.left∧0≤a ∧
  gjM h k 0 z (720*n.toNat) p.f (144500/V.b0+1) a.toNat p.slope
variable{G:gwY}{p:giC}{R:gwX}{E V:giA}
 {j g B U:ℕ}{wide:Bool}{Q:gUa}
instance:Decidable (G.bhv V p R j g B U):=by unfold bhv;dsimp only;infer_instance
theorem of_nat{z:ℤ}(hz:0≤z):(z.toNat:ℚ)=(z:ℚ):=by
 rw[←Int.cast_natCast,Int.toNat_of_nonneg hz]
theorem bhv.sound(h:G.bhv V p R j g B U)(hs:33*p.v≤p.s):
  G.dYF V p j g B U (R.eval j g B U):=by
 obtain⟨hl,hr,ht,hc⟩:=h
 have hi:=hc.sound V.b1
 rw[Nat.cast_zero,of_nat ht,Nat.cast_mul,of_nat hl.le,Nat.cast_ofNat,
   Nat.cast_add,gjR hs,gjS hs,gjS hs] at hi
 refine⟨Int.cast_pos.mpr hl,by exact_mod_cast hr,?_⟩
 unfold net
 rw[div_mul_eq_mul_div]
 push_cast at hi
 exact hi
def faces(G:gwY)(E V:giA)(p:giC)(R:gwX):Prop:=
 gwU.vertices E (fun j g=>gwU.vertices V (fun B U=>G.bhv V p R j g B U))
instance:Decidable (G.faces E V p R):=by unfold faces;infer_instance
theorem faces.sound(h:G.faces E V p R)(he:E.has j g)(hv:V.has B U)
  (hs:33*p.v≤p.s):G.dYF V p j g B U (R.eval j g B U):=by
 obtain⟨h₁,h₂,h₃,h₄⟩:=h
 have aux {a b:ℕ} (hh:vertices V (fun B U=>G.bhv V p R a b B U)):
   G.dYF V p a b B U (R.eval a b B U):=by
  obtain⟨p₀,p₁,p₂,p₃⟩:=hh
  have hd:vertices V (fun B U=>G.dYF V p a b B U (R.eval a b B U)):=
   ⟨p₀.sound hs,p₁.sound hs,p₂.sound hs,p₃.sound hs⟩
  exact hd.all (fun ha hb=>dYF.other ha hb) hv
 have hd:vertices E (fun j g=>G.dYF V p j g B U (R.eval j g B U)):=
  ⟨aux h₁,aux h₂,aux h₃,aux h₄⟩
 exact hd.all (fun ha hb=>dYF.axis ha hb) he
def dcl(G:gwY)(Q:gUa)(p:giC)(wide:Bool):Prop:=
 let E:=Q.E
 let V:=Q.aEe
 let k:=gjO p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=gjO p.v E.b1 E.u1 p.s 144503 63003
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 (gw1 p.s p.v p.f p.rate wide∨gw0 E.b1 E.u1 p.s p.v p.f p.rate ∨
  (p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
   (p.f=118023^2∨E.b1≤251∧p.f=7766500000))) ∧
 0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.eps ∧
  p.rate*y*a*min (6*(720*(p.left+1))+3*k*p.f) (12*(720*(p.left+1))+k*p.f)
   ≤ p.eps^2*p.f*(q*6*p.f) ∧
  G.faces E V p (Q.lower p.right)∧G.faces E V p (Q.upper p.right)
instance:Decidable (G.dcl Q p wide):=by unfold dcl;dsimp only;infer_instance
theorem dcl.ticket(h:G.dcl Q p wide)(he:Q.E.has j g)
  (hp:dLX 540 235 j g 0 0 0≤187475410):
  dNg j g p.s p.v p.f p.rate wide:=by
 obtain⟨_,hb,_,hu⟩:=he
 rcases h.1 with hw|hc|⟨hr,hb',hu',hf⟩
 · exact .inr ⟨hp,.inl hw⟩
 · obtain⟨hr,hg,he,hb',hu',hB⟩:=hc
   exact .inr ⟨hp,.inr ⟨hr,hb.trans hg,he,by omega,by omega,hB⟩⟩
 · refine .inl ⟨hr,by omega,h.2.2.1,by omega,?_⟩
   exact hf.imp_right fun h=>⟨hb.trans h.1,h.2,.inr hp⟩
def select(G:gwY)(Q:gUa)(a:ℕ):Prop:=
 G.dcl Q (gw4 a) false ∧
  (if a >>> 295=0 then (gw4 a).rate=118023
   else G.dcl Q (gw4 (a >>> 295)) true)
instance (a:ℕ):Decidable (G.select Q a):=by unfold select;infer_instance
theorem select.take{a:ℕ}(h:G.select Q a)(wide:Bool):
  ∃p:giC,G.dcl Q p wide:=by
 obtain⟨h,f⟩:=h
 cases wide
 · exact⟨_,h⟩
 split at f
 · refine⟨gw4 a,?_,h.2⟩
   rcases h.1 with hf|hn
   · have:=hf.1
     omega
   exact .inr hn
 exact⟨_,f⟩
end gwY
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gwY
variable{G:gwY}{p:giC}{Q:gUa}{j g B U:ℕ}{wide:Bool}{m:ℚ}
def asp(G:gwY)(j g B U:ℕ)(m:ℚ):Prop:=
 ∀wide, ∃μ,μ+G.tax*m≤G.fee.eval j g B U∧giE wide j g B U 0 0 m μ
theorem dcl.sound(h:G.dcl Q p wide)(he:Q.E.has j g)(hv':Q.aEe.has B U)
  (hmin:0<Q.aEe.b0)(hp:gi2 j g m)
  (hlo:((Q.lower p.right).eval j g B U:ℚ)≤ m)
  (hhi:m≤((Q.upper p.right).eval j g B U:ℚ)):
  ∃μ,μ+G.tax*m≤G.fee.eval j g B U∧giE wide j g B U 0 0 m μ:=by
 let n:= ⌊m⌋₊
 let l:=(Q.lower p.right).eval j g B U
 let u:=(Q.upper p.right).eval j g B U
 have hn':m<(n:ℚ)+1:=Nat.lt_floor_add_one m
 have hnm:(n:ℚ)≤ m:=Nat.floor_le ((Nat.cast_nonneg _).trans hp.low)
 have hd₁:=(h.2.2.2.2.2.2.2.1).sound he hv' h.2.2.1
 have hd₂:=(h.2.2.2.2.2.2.2.2).sound he hv' h.2.2.1
 have hlpos:0≤l:=by exact_mod_cast hd₁.pos.le
 have hupos:0≤u:=by exact_mod_cast hd₂.pos.le
 have hh₁:(l.toNat:ℚ)≤ m:=(of_nat hlpos).le.trans hlo
 have hh₂:(n:ℚ)≤(u.toNat:ℚ):=hnm.trans (hhi.trans_eq (of_nat hupos).symm)
 obtain⟨x,y,hx,hy,hadd,hnc⟩:=giD (Nat.le_floor hh₁) (Nat.cast_le.mp hh₂)
 rw[of_nat hlpos,of_nat hupos] at hnc
 obtain⟨hn,ht,h₀⟩:=hd₁.segment hd₂ hx hy hadd hnc
 have hl:=Nat.cast_pos (α:=ℚ) |>.mp hn
 have hu:=Nat.cast_le (α:=ℚ) |>.mp ht
 have hupp:=hp.bho.upper hp.us hp.ux
 refine⟨G.net j g B U n,?_,n,p.s,p.v,p.f,p.rate,p.eps,hnm,h.ticket he hupp,?_⟩
 · unfold net
   linarith only[mul_le_mul_of_nonneg_left hn'.le (Nat.cast_nonneg G.tax)]
 intro box l hg
 obtain⟨_,hv,hs,hf,hr,her,hm,_⟩:=h
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/B≤144500/Q.aEe.b0:=Nat.div_le_div_left hb hmin
 have hc:=h₀.weaken le_rfl le_rfl (Nat.succ_le_succ hd) hb'
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ha:0≤(a:ℚ)/q:=by positivity
 refine⟨hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq]
   exact h₀.pos
 · refine⟨Nat.cast_pos.mpr her,(a:ℚ)/q,ha,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (aRS hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact aSs hq h₂
   rw[hg.aDD,hg.aDD,←gjS hs,←gjS hs]
   apply gjQ hf hq
   have hg₁:=gjO.asC hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=gjO.asC hs he.2.1 he.2.2.2 hb' hw'
   refine le_trans ?_ hm
   change p.rate*gjO p.v j g p.s 144503 63003*a*_≤_
   gcongr
 have hzero:gjT p.v j g p.s 0 0=0:=by simp[gjT]
 rw[hg.volume_eq,hg.aDD,hg.aDD,hg.aDD,hzero,Nat.zero_add]
 intro J
 exact hc.valid
end gwY
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
theorem gjk.second{B U:ℕ}(hB:B≤335)(hU:U≤145)(D:ℕ):
  55239+20*B+1400*U≤gjk B U D:=by
 unfold gjk
 dsimp only
 split_ifs<;>omega
structure hC4(j g c v B U:ℕ) (t t':ℚ):Prop where
 first:gi2 j g t
 second:gi2 c v t'
 width:j+c+1≤B
 weight:g+v+3≤U
 law:U-g-v≤3*(B-j-c)
 ati:g-j+(v-c)+(U-g-v-(B-j-c))≤81
 gw6:B≤335
 gw7:U≤145
 mass:((giF*gjk B U (g-j+(v-c)):ℕ):ℚ) ≤
  t+t'+(gjc 200 1500 (B-j-c) (U-g-v):ℚ)
def gUa.contains(Q:gUa)(j g c v B U:ℕ):Prop:=
 Q.V.has B U∧Q.E.has j g∧Q.F.has c v
namespace hC4
variable{Q:gUa}{j g c v B U:ℕ}{t t':ℚ}
theorem ghY(h:hC4 j g c v B U t t')(w:Q.contains j g c v B U):
  c≤Q.gV7∧v≤Q.gWb:=by
 have hb:=h.width
 have hu:=h.weight
 obtain⟨⟨_,hx,_,hy⟩,⟨ha,_,hr,_⟩,⟨_,hc,_,hv⟩⟩:=w
 exact⟨le_min hc (by omega),le_min hv (by omega)⟩
theorem aEe(h:hC4 j g c v B U t t')(w:Q.contains j g c v B U):
  Q.aEe.has B U:=by
 have hb:=h.width
 have hu:=h.weight
 have hs:=h.ati
 have hl:=h.law
 have hm:=h.second.line
 have hv:=h.second.ux
 obtain⟨hmax,hmay⟩:=h.ghY w
 obtain⟨⟨hx,hX,hy,hY⟩,⟨ha,hb',hr,ht⟩,⟨hc,_,hv',_⟩⟩:=w
 have hr':(4939-118*Q.gWb+34)/35≤c:=by omega
 have ht':(4939-35*Q.gV7+117)/118≤v:=by omega
 unfold gUa.aEe giA.has
 dsimp only
 exact⟨max_le hx (by omega),hX,max_le hy (by omega),le_min hY (le_min (by omega) (by omega))⟩
def aK5(j g c v B U:ℕ):=
 giI c v+(200*(B-j-c)+1500*(U-g-v))
theorem gV8(h:hC4 j g c v B U t t')(w:Q.contains j g c v B U):
  aK5 j g c v B U+60000≤Q.cap+200*(B-j)+1500*(U-g)∧0<Q.cap:=by
 have hb:=h.width
 have hu:=h.weight
 have hs:=h.ati
 have hB:=h.gw6
 have hU:=h.gw7
 obtain⟨h₀,h₁⟩:=gV9.take (show c≤335 by omega) (show v≤145 by omega)
  h.second.aaS h.second.us h.second.ux (by omega) h.second.line
 have hx:gV9 c v≤Q.cap:=gV9.mono (h.ghY w).1 (h.ghY w).2
 unfold aK5
 omega
theorem apx(h:hC4 j g c v B U t t'):
  ((giF*gjk B U (g-j+(v-c)):ℕ):ℚ) ≤
   t+((giF*aK5 j g c v B U:ℕ):ℚ):=by
 refine h.mass.trans ?_
 unfold gjc aK5
 rw[Nat.mul_add giF (giI c v),Nat.cast_add,←add_assoc]
 exact add_le_add (add_le_add le_rfl h.second.cap) le_rfl
theorem asW(h:hC4 j g c v B U t t')(w:Q.contains j g c v B U):
  Q.asW≤gjk B U (g-j+(v-c)):=by
 obtain⟨⟨hx,_,hy,_⟩,⟨_,hb,hu,_⟩,⟨_,hc,hv,_⟩⟩:=w
 exact gjk.mono hx hy (by omega)
theorem lower(h:hC4 j g c v B U t t')(w:Q.contains j g c v B U)(r:ℕ):
  ((Q.lower r).eval j g B U:ℚ)≤t:=by
 have hb:=h.width
 have hu:=h.weight
 have hz:=(h.gV8 w).1
 have h₀:=gjk.base h.gw6 h.gw7 (g-j+(v-c))
 have h₁:=gjk.second h.gw6 h.gw7 (g-j+(v-c))
 have h₂:=h.asW w
 have ha:=w.2.1.1
 have hr:=w.2.1.2.2.1
 have hs:gw5 Q.E.b0 Q.E.u0≤gw5 j g:=by unfold gw5;omega
 by_cases hn:r%4=3
 · refine le_trans ?_ h.first.low
   unfold gUa.lower gwX.eval
   simp[hn]
   norm_cast
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   omega
 have he:(Q.lower r).eval j g B U ≤
   (giF:ℤ)*((gjk B U (g-j+(v-c)):ℤ)-aK5 j g c v B U):=by
  unfold gUa.lower gwX.eval
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  split_ifs<;>dsimp only<;>omega
 have hq:=Int.cast_le (R:=ℚ) |>.mpr he
 have hp:=h.apx
 push_cast at hq hp
 linarith only[hq,hp]
theorem upper(h:hC4 j g c v B U t t')(w:Q.contains j g c v B U)(r:ℕ):
  t≤((Q.upper r).eval j g B U:ℚ):=by
 have hb:=h.width
 have hu:=h.weight
 have hs:=h.ati
 have hB:=h.gw6
 have hU:=h.gw7
 obtain⟨h₀,h₁⟩:=gV9.take (show j≤335 by omega) (show g≤145 by omega)
  h.first.aaS h.first.us h.first.ux (by omega) h.first.line
 have hx:=gV9.mono w.2.1.2.1 w.2.1.2.2.2
 have hy:=giI.mono w.2.1.2.1 w.2.1.2.2.2
 refine h.first.cap.trans ?_
 rw[←Int.cast_natCast,Int.cast_le,Int.natCast_mul]
 unfold gUa.upper gwX.eval
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 split_ifs<;>dsimp only<;>omega
end hC4
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
def gUa.gUh(Q:gUa):Prop:=
 let x:=Q.V.b1
 let y:=Q.aEe.u1
 let E:=Q.E
 let F:=Q.F
 E.b0≤E.b1∧E.u0≤E.u1∧E.u0≤3*E.b1∧E.u0≤E.b1+81 ∧
 E.u0-E.b1+(F.u0-F.b1)≤81∧E.u0-E.b1+(Q.V.u0-E.u1-(x-E.b0))≤81 ∧
 Q.V.u0≤3*(x-E.b0)+E.u1∧4939≤35*E.b1+118*E.u1 ∧
 E.b0+F.b0+1≤x∧E.u0+F.u0+3≤Q.V.u1 ∧
 4939+389≤35*(x-E.b0)+118*(Q.V.u1-E.u0)∧0<Q.cap ∧
 Q.aEe.b0≤x∧Q.aEe.u0≤y ∧
 gw5 E.b0 E.u0≤giI E.b1 E.u1 ∧
 max Q.asW (max (84164+114*x+979*y) (55239+20*x+1400*y))+60000 ≤
  giI E.b1 E.u1+200*(x-E.b0)+1500*(y-E.u0)+Q.cap
instance (Q:gUa):Decidable Q.gUh:=by unfold gUa.gUh;dsimp only;infer_instance
variable{Q:gUa}{j g c v B U:ℕ}{t t':ℚ}{G:gwY}{V F E:giA}
theorem hC4.gUh(h:hC4 j g c v B U t t')(w:Q.contains j g c v B U):
  Q.gUh:=by
 have hh:=h.first.cap.trans (Nat.cast_le.mpr
  (Nat.mul_le_mul_left giF (giI.mono w.2.1.2.1 w.2.1.2.2.2)))
 have hz:=Nat.le_of_mul_le_mul_left (Nat.cast_le.mp (h.first.low.trans hh))
  (show 0<giF by decide)
 have ht:=h.apx.trans (add_le_add hh le_rfl)
 rw[←Nat.cast_add,Nat.cast_le,←Nat.mul_add] at ht
 have hp:=Nat.le_of_mul_le_mul_left ht (show 0<giF by decide)
 have h₀:=gjk.base h.gw6 h.gw7 (g-j+(v-c))
 have h₁:=gjk.second h.gw6 h.gw7 (g-j+(v-c))
 have h₂:=h.asW w
 have hb:=h.width
 have hu:=h.weight
 have hs:=h.ati
 have hl:=h.law
 have hq:=h.first.line
 have hq':=h.second.line
 have hg:=h.first.ux
 have hv:=h.second.ux
 obtain⟨hr,hr'⟩:=h.gV8 w
 obtain⟨hx',_,hy',hY'⟩:=h.aEe w
 obtain⟨⟨hx,hX,hy,hY⟩,⟨ha,hb',hi,hk⟩,⟨hc,hd,hv',hf⟩⟩:=w
 refine⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
  by omega,by omega,hr',hx'.trans hX,hy'.trans hY',?_,?_⟩
 · unfold gw5 at *
   omega
 omega
namespace gwY
def dLS(G:gwY)(V F E:giA)(pay:Bool):gwS→Bool
 | .skip=> !decide (gUa.gUh ⟨V,F,E⟩)
 | .pay a=>pay && decide (G.select ⟨V,F,E⟩ a)
 | .fork u l r=>G.dLS V F (E.giS u false) pay l && G.dLS V F (E.giS u true) pay r
theorem dLS.sound{s:gwS}{pay:Bool}
  (h:G.dLS V F E pay s=true)(hp:hC4 j g c v B U t t')
  (hv:V.has B U)(hf:F.has c v)(he:E.has j g):
  pay=true∧G.asp j g B U t:=by
 induction s generalizing E with
 | skip=>
  have h':=hp.gUh (Q:=⟨V,F,E⟩) ⟨hv,he,hf⟩
  simp[dLS,h'] at h
 | pay a=>
  simp only[dLS,Bool.and_eq_true,decide_eq_true_eq] at h
  have hw:gUa.contains ⟨V,F,E⟩ j g c v B U:=⟨hv,he,hf⟩
  refine⟨h.1,fun wide=> ?_⟩
  obtain⟨p,hp'⟩:=h.2.take wide
  exact hp'.sound he (hp.aEe hw) (by unfold gUa.aEe;dsimp only;omega)
   hp.first (hp.lower hw p.right) (hp.upper hw p.right)
 | fork u _ _ hl hr=>
  simp only[dLS,Bool.and_eq_true] at h
  rcases he.giS u with hx|hx
  · exact hl h.1 hx
  exact hr h.2 hx
end gwY
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
structure gUb where
 s:ℕ
 t:ℕ
 d:ℕ
 v:ℤ
 w:ℤ
 h:ℕ
 a:ℤ
 c:ℤ
 mode:Bool
namespace gUb
variable(G:gUb)(V:giA)
def start:=if G.mode then 55239 else 84164
def bx:=if G.mode then 20 else 114
def uy:=if G.mode then 1400 else 979
def base(x y:ℕ):=G.start+G.bx*x+G.uy*y
def left:gwY:=
 ⟨⟨G.v+G.a*V.b1+G.c*V.u1,G.s,G.t,-G.a,-G.c⟩,G.d⟩
def right:gwY:=
 let q:=(G.s:ℤ)-G.bx*G.d-G.a
 let r:=(G.t:ℤ)-G.uy*G.d-G.c
 ⟨⟨G.w+q*V.b1+r*V.u1,G.s,G.t,-q,-r⟩,G.d⟩
def residual:gwU:=⟨200,1500,G.s-200*G.d,G.t-(1500*G.d+G.h)⟩
def amB:Prop:=
 200*G.d≤G.s∧1500*G.d+G.h≤G.t ∧
 (dLX 144500 63000 V.b0 V.u0 0 0 0:ℤ)+giF*
  ((G.s:ℤ)*V.b1+G.t*V.u1+G.v+G.w-G.d*G.base V.b1 V.u1-3*G.h)≤gjs
instance:Decidable (G.amB V):=by unfold amB;infer_instance
theorem d2V{x y:ℕ}(hx:x≤335)(hy:y≤145)(D:ℕ):
  G.base x y≤gjk x y D:=by
 unfold base start bx uy
 split
 · exact gjk.second hx hy D
 · exact gjk.base hx hy D
variable{V G}{j g c v b u D:ℕ}{t t' z μ μ' ν:ℚ}
theorem amB.sound(h:G.amB V)(hv:V.has (j+c+b) (g+v+u))
  (hB:j+c+b≤335)(hU:g+v+u≤145)(hw:3≤u)
  (hp:0<V.b0)(hp':0<V.u0)
  (hm:((giF*gjk (j+c+b) (g+v+u) D:ℕ):ℚ)≤t+t'+z)
  (hz:z≤(gjc 200 1500 b u:ℚ))
  (hμ:μ+G.d*t≤(G.left V).fee.eval j g (j+c+b) (g+v+u))
  (hμ':μ'+G.d*t'≤(G.right V).fee.eval c v (j+c+b) (g+v+u))
  (hν:ν≤(G.residual.cost b u:ℚ)):
  (dLX 144500 63000 (j+c+b) (g+v+u) 0 0 0:ℚ)+μ+μ'+ν≤gjs:=by
 have ho:dLX 144500 63000 (j+c+b) (g+v+u) 0 0 0 ≤
   dLX 144500 63000 V.b0 V.u0 0 0 0:=by
  rw[gj4 (hp.trans_le hv.1) (hp'.trans_le hv.2.2.1),gj4 hp hp']
  exact gw3 _ _ _ _ _ _ hv.1 hv.2.2.1
 have h₀:=Nat.cast_le (α:=ℚ) |>.mpr ho
 have h₁:=mul_le_mul_of_nonneg_left
  ((Nat.cast_le.mpr (Nat.mul_le_mul_left giF (G.d2V hB hU D))).trans hm)
  (Nat.cast_nonneg G.d)
 have h₂:=mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg G.d)
 have h₃:=mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℚ) |>.mpr hw)
  (mul_nonneg (Nat.cast_nonneg giF) (Nat.cast_nonneg G.h))
 have h₄:=Int.cast_le (R:=ℚ) |>.mpr h.2.2
 unfold gjc at h₂
 unfold base at h₁ h₄
 dsimp only[left,right,gwX.eval] at hμ hμ'
 dsimp only[residual,gwU.cost] at hν
 rw[Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.1,
  Nat.cast_sub h.2.1] at hν
 push_cast at h₁ h₂ h₃ h₄ hμ hμ' hν
 linarith only[h₀,h₁,h₂,h₃,h₄,hμ,hμ',hν]
end gUb
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
universe l
variable{α:Type l}{S:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E F V:giA}{j g c v B U:ℕ}{t t':ℚ}
structure hA9(j g c v:ℕ) (t t':ℚ) (S:Finset α) (b u:α→ℕ) (m:α→ℚ):Prop where
 nonempty:S.Nonempty
 hB:j+c+(∑i∈S,b i)≤335
 hU:g+v+(∑i∈S,u i)≤145
 hD:g-j+(v-c)+(∑i∈S,(u i-b i))≤81
 first:gi2 j g t
 second:gi2 c v t'
 extra:∀i∈S,Frugal19 (b i) (u i) (m i)∧m i≤(gjc 200 1500 (b i) (u i):ℚ)
 mass:((giF*gjk (j+c+∑i∈S,b i) (g+v+∑i∈S,u i)
  (g-j+(v-c)+∑i∈S,(u i-b i)):ℕ):ℚ)≤t+t'+∑i∈S,m i
def gjn(wide:Bool)(j g c v:ℕ)(t t':ℚ)(S:Finset α)
  (b u:α→ℕ)(m:α→ℚ):Prop:=
 let B:=j+c+∑i∈S,b i
 let U:=g+v+∑i∈S,u i
 ∃(μ μ':ℚ) (ν:α→ℚ),(dLX 144500 63000 B U 0 0 0:ℚ)+μ+μ'+(∑i∈S,ν i) ≤
  gjs∧giE wide j g B U 0 0 t μ∧giE wide c v B U 0 0 t' μ' ∧
  ∀i∈S,giE wide (b i) (u i) B U 0 0 (m i) (ν i)
namespace hA9
variable{G:gUb}
theorem swap(h:hA9 j g c v t t' S b u m):hA9 c v j g t' t S b u m:=by
 refine⟨h.nonempty,?_,?_,?_,h.second,h.first,h.extra,?_⟩
 · rw[add_comm c j];exact h.hB
 · rw[add_comm v g];exact h.hU
 · rw[add_comm (v-c)];exact h.hD
 rw[add_comm c j,add_comm v g,add_comm (v-c),add_comm t' t]
 exact h.mass
theorem basic(h:hA9 j g c v t t' S b u m):
  1≤ ∑i∈S,b i∧3≤ ∑i∈S,u i ∧
  (∑i∈S,u i)≤3*(∑i∈S,b i) ∧
  (∑i∈S,u i)≤(∑i∈S,b i) + ∑i∈S,(u i-b i):=by
 have hw:(∑i∈S,u i)≤3*(∑i∈S,b i):=by
  rw[mul_sum]
  exact sum_le_sum fun j hj=>(h.extra j hj).1.ux
 obtain⟨i,hi⟩:=h.nonempty
 have hn:=(h.extra i hi).1.us.trans (single_le_sum
  (f:=u) (fun _ _=>Nat.zero_le _) hi)
 refine⟨by omega,hn,hw,?_⟩
 rw[←sum_add_distrib]
 exact sum_le_sum fun j hj=>by omega
theorem agx(h:hA9 j g c v t t' S b u m):
  ∑i∈S,m i≤(gjc 200 1500 (∑i∈S,b i) (∑i∈S,u i):ℚ):=by
 have hh:=sum_le_sum (s:=S) fun i hi=>(h.extra i hi).2
 unfold gjc at *
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hh
 exact hh
theorem duo(h:hA9 j g c v t t' S b u m):
  hC4 j g c v (j+c+∑i∈S,b i) (g+v+∑i∈S,u i) t t':=by
 obtain⟨ha,hc,hx,hz⟩:=h.basic
 have hd:=h.hD
 refine⟨h.first,h.second,by omega,by omega,by omega,by omega,h.hB,h.hU,?_⟩
 rw[show j+c+(∑i∈S,b i)-j-c= ∑i∈S,b i by omega,
  show g+v+(∑i∈S,u i)-g-v= ∑i∈S,u i by omega]
 refine le_trans ?_ (h.mass.trans (add_le_add le_rfl h.agx))
 exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (gjk.mono le_rfl le_rfl (Nat.le_add_right _ _)))
theorem close(h:hA9 j g c v t t' S b u m)
  (hv:V.has (j+c+∑i∈S,b i) (g+v+∑i∈S,u i))(he:E.has j g)(hf:F.has c v)
  (wide:Bool){s l r:gwS}{pay:Bool}(hp:0<V.b0)(hp':0<V.u0)
  (hs:(G.left V).dLS V F E pay s=true)
  (ht:pay=true→(G.right V).dLS V E F pay r=true ∧
    G.amB V∧G.residual.gwV V gwW l=true):gjn wide j g c v t t' S b u m:=by
 classical
 obtain⟨hpay,hclear⟩:=gwY.dLS.sound hs h.duo hv hf he
 obtain⟨hr,hbudget,hminor⟩:=ht hpay
 have h':=h.swap.duo
 rw[add_comm c j,add_comm v g] at h'
 obtain⟨_,hclear'⟩:=gwY.dLS.sound hr h' hv he hf
 obtain⟨μ,hμ,h₁⟩:=hclear wide
 obtain⟨μ',hμ',h₂⟩:=hclear' wide
 have aux (i) (hi:i∈S):=
  gwU.gwV.sound hminor (h.extra i hi).1 hv (h.extra i hi).1.extent hp wide
 choose! ν hν h₃ using aux
 refine⟨μ,μ',ν,?_,h₁,h₂,h₃⟩
 have hg:=sum_le_sum hν
 unfold gwU.cost at hg
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hg
 exact hbudget.sound hv h.hB h.hU h.basic.2.1 hp hp' h.mass h.agx hμ hμ' hg
end hA9
def gUm(V E F:giA):Prop:=
 ∀{α:Type*} {S:Finset α} {b u:α→ℕ} {m:α→ℚ} {j g c v:ℕ} {t t':ℚ},
  hA9 j g c v t t' S b u m→c≤j →
  V.has (j+c+∑i∈S,b i) (g+v+∑i∈S,u i)→E.has j g→F.has c v →
  ∀wide,gjn wide j g c v t t' S b u m
theorem gUm.dLS(G:gUb)(s r l:gwS)(pay:Bool)
  (hh:0<V.b0∧0<V.u0∧(G.left V).dLS V F E pay s=true ∧
    (pay=true→(G.right V).dLS V E F pay r=true∧G.amB V ∧
     G.residual.gwV V gwW l=true)):
  gUm V E F:=
 fun hm _ hv he hf wide=>hA9.close hm hv he hf wide hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
theorem gUm.gkL{V₀ V₁ E₀ E₁ F₀ F₁:giA}(a:gUm.{l} V₀ E₀ F₀)
  (b:gUm.{l} V₁ E₁ F₁)
  (h:∀j g c v x y,c≤j→j+c+1≤x→ g+v+3≤y →
    g≤3*j→v≤3*c→ g≤j+81→v≤c+81 →
    4939≤35*j+118*g→4939≤35*c+118*v →
    V.has x y→E.has j g→F.has c v →
    (V₀.has x y∧E₀.has j g∧F₀.has c v)∨(V₁.has x y∧E₁.has j g∧F₁.has c v)):
  gUm.{l} V E F:=by
 intro α S b' u m j g c v t t' p hz hv he hf
 have hd:=p.hD
 rcases h _ _ _ _ _ _ hz p.duo.width p.duo.weight p.first.ux p.second.ux
  (by omega) (by omega) p.first.line p.second.line hv he hf with ⟨hv',he',hf'⟩|⟨hv',he',hf'⟩
 · exact a p hz hv' he' hf'
 exact b p hz hv' he' hf'
theorem hA9.reduce(h:hA9 j g c v t t' S b u m)
  (a:gUm.{l} ⟨27,9,335,145⟩ ⟨13,3,321,139⟩ ⟨13,3,321,139⟩)
  (wide:Bool):gjn wide j g c v t t' S b u m:=by
 have hj:=h.first.aaS
 have hg:=h.first.us
 have hc:=h.second.aaS
 have hv:=h.second.us
 have hB:=h.hB
 have hU:=h.hU
 obtain⟨hx,hy,_⟩:=h.basic
 rcases le_total c j with h₀|h₀
 · exact a (S:=S) (b:=b) (u:=u) (m:=m) h h₀ (by unfold giA.has;dsimp only;omega)
    (by unfold giA.has;dsimp only;omega) (by unfold giA.has;dsimp only;omega) wide
 obtain⟨μ,μ',ν,ha,h₁,h₂,h₃⟩:=a (S:=S) (b:=b) (u:=u) (m:=m) h.swap h₀ (by unfold giA.has;dsimp only;omega)
  (by unfold giA.has;dsimp only;omega) (by unfold giA.has;dsimp only;omega) wide
 rw[add_comm c j,add_comm v g] at ha h₁ h₂ h₃
 exact⟨μ',μ,ν,by rw[add_right_comm _ μ' μ];exact ha,h₂,h₁,h₃⟩
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gwY
variable{G:gwY}{p:giC}{R:gwX}{E V:giA}
 {j g B U:ℕ}{wide:Bool}{m:ℚ}
def single(G:gwY)(E V:giA)(p:giC)(R:gwX):Prop:=
 let k:=gjO p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=gjO p.v E.b1 E.u1 p.s 144503 63003
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.eps ∧
  p.rate*y*a*min (6*(720*(p.left+1))+3*k*p.f) (12*(720*(p.left+1))+k*p.f)
   ≤ p.eps^2*p.f*(q*6*p.f)∧G.faces E V p R
instance:Decidable (G.single E V p R):=by unfold single;dsimp only;infer_instance
theorem single.sound(h:G.single E V p R)(he:E.has j g)(hv':V.has B U)
  (hmin:0<V.b0)(hk:G.tax=0)
  (hlo:(R.eval j g B U:ℚ)≤ m)(hT:dNg j g p.s p.v p.f p.rate wide):
  giE wide j g B U 0 0 m (G.fee.eval j g B U):=by
 let n:=(R.eval j g B U).toNat
 obtain⟨hv,hs,hf,hr,her,hm,hd⟩:=h
 obtain⟨hn,ht,h₀⟩:=hd.sound he hv' hs
 have hlpos:0≤R.eval j g B U:=by exact_mod_cast hn.le
 have hnq:(n:ℚ)=R.eval j g B U:=of_nat hlpos
 rw[←hnq] at hn ht h₀
 simp only[gwY.net,hk,Nat.cast_zero,zero_mul,sub_zero] at h₀
 have hl:=Nat.cast_pos (α:=ℚ) |>.mp hn
 have hu:=Nat.cast_le (α:=ℚ) |>.mp ht
 refine⟨n,p.s,p.v,p.f,p.rate,p.eps,hnq.le.trans hlo,hT,?_⟩
 intro box l hg
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/B≤144500/V.b0:=Nat.div_le_div_left hb hmin
 have hc:=h₀.weaken le_rfl le_rfl (Nat.succ_le_succ hd) hb'
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ha:0≤(a:ℚ)/q:=by positivity
 refine⟨hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq]
   exact h₀.pos
 · refine⟨Nat.cast_pos.mpr her,(a:ℚ)/q,ha,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (aRS hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact aSs hq h₂
   rw[hg.aDD,hg.aDD,←gjS hs,←gjS hs]
   apply gjQ hf hq
   have hg₁:=gjO.asC hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=gjO.asC hs he.2.1 he.2.2.2 hb' hw'
   refine le_trans ?_ hm
   change p.rate*gjO p.v j g p.s 144503 63003*a*_≤_
   gcongr
 have hzero:gjT p.v j g p.s 0 0=0:=by simp[gjT]
 rw[hg.volume_eq,hg.aDD,hg.aDD,hg.aDD,hzero,Nat.zero_add]
 intro J
 exact hc.valid
def primary(G:gwY)(E V:giA)(p:giC)
  (R:ℕ→ gwX)(wide:Bool):Prop:=
 (gw1 p.s p.v p.f p.rate wide∨gw0 E.b1 E.u1 p.s p.v p.f p.rate ∨
  (p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
   (p.f=118023^2∨E.b1≤251∧p.f=7766500000))) ∧
 ((p.right=0∨p.right=2)→36≤V.b0)∧G.single E V p (R p.right)
instance (R:ℕ→ gwX):Decidable (G.primary E V p R wide):=by unfold primary;infer_instance
theorem primary.ticket{L:ℕ→ gwX}(h:G.primary E V p L wide)
(he:E.has j g)
  (hp:dLX 540 235 j g 0 0 0≤187475410):
  dNg j g p.s p.v p.f p.rate wide:=by
 obtain⟨_,hb,_,hu⟩:=he
 rcases h.1 with hw|hc|⟨hr,hb',hu',hf⟩
 · exact .inr ⟨hp,.inl hw⟩
 · obtain⟨hr,hg,he,hb',hu',hB⟩:=hc
   exact .inr ⟨hp,.inr ⟨hr,hb.trans hg,he,by omega,by omega,hB⟩⟩
 · refine .inl ⟨hr,by omega,h.2.2.2.1,by omega,?_⟩
   exact hf.imp_right fun h=>⟨hb.trans h.1,h.2,.inr hp⟩
def pick(G:gwY)(E V:giA)(L:ℕ→ gwX)(a:ℕ):Prop:=
 G.primary E V (gw4 a) L false ∧
  (if a >>> 295=0 then (gw4 a).rate=118023
  else G.primary E V (gw4 (a >>> 295)) L true)
instance (a:ℕ) (L:ℕ→ gwX):Decidable (G.pick E V L a):=by unfold pick;infer_instance
theorem pick.take{a:ℕ}{L:ℕ→ gwX}(h:G.pick E V L a)(wide:Bool):
  ∃p:giC,G.primary E V p L wide:=by
 obtain⟨h,f⟩:=h
 cases wide
 · exact⟨_,h⟩
 split at f
 · refine⟨gw4 a,?_,h.2⟩
   rcases h.1 with hf|hn
   · have:=hf.1
     omega
   exact .inr hn
 exact⟨_,f⟩
def gw2(G:gwY)(E V:giA)(p:giC)(R:gwX):Prop:=
 G.single E V p R∧p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
  (p.f=118023^2∨(E.b1≤251∧p.f=7766500000∧0<E.b0∧0<E.u0 ∧
   gwZ E.b0 E.u0=true))
instance:Decidable (G.gw2 E V p R):=by unfold gw2;infer_instance
theorem gw2.ticket(hm:G.gw2 E V p R)(he:E.has j g)(wide:Bool):
  dNg j g p.s p.v p.f p.rate wide:=by
 obtain⟨h,hR,hS,hV,hF⟩:=hm
 obtain⟨hb,hb₁,hu,hu₁⟩:=he
 refine .inl ⟨hR,by omega,h.2.1,by omega,?_⟩
 rcases hF with hf|⟨h₁,h₂,h₃,h₄,h₅⟩
 · exact .inl hf
 refine .inr ⟨hb₁.trans h₁,h₂,.inl ?_⟩
 unfold gwZ at *
 rw[decide_eq_true_eq,gj4 (h₃.trans_le hb) (h₄.trans_le hu)]
 rw[decide_eq_true_eq,gj4 h₃ h₄] at h₅
 exact(gw3 _ _ _ _ _ _ hb hu).trans h₅
end gwY
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
structure gwT where
 lo:ℕ
 hi:ℕ
 u:ℕ
structure gsQ where
 s:ℕ
 t:ℕ
 k:ℤ
 x:ℤ
 y:ℤ
def gja(_b u:ℕ):=200*_b+1500*u+(if u≤31 then 19100 else if u≤32 then 22900 else 24126)
namespace gwT
variable(H:gwT)
def scope(V:giA):giA:=⟨13,3,V.b1-(H.u+2)/3,V.u1-H.u⟩
def band:giA:=⟨(H.u+2)/3,H.u,33,37⟩
def aEe(E V:giA):giA:=
 ⟨max V.b0 (E.b0+(H.u+2)/3),max V.u0 (E.u0+H.u),V.b1,
  min V.u1 (min (E.u1+3*(V.b1-E.b0)) (E.b1+(V.b1-E.b0)+81))⟩
def lower(E:giA)(r:ℕ):gwX:=
 if r=0 then ⟨84794-(H.hi:ℤ),200,1500,-86,-521⟩
 else if r=1 then ⟨55239-(H.hi:ℤ),200,1500,-180,-100⟩
 else if r=2 then ⟨264939-3051*335-(H.hi:ℤ),200,1500,2851,-1500⟩
 else ⟨gw5 E.b0 E.u0,0,0,0,0⟩
def minor:gwX:=⟨H.lo,200,1500,0,0⟩
structure gwR(H:gwT) (j g B U:ℕ) (m:ℚ):Prop where
 bho:gi2 j g m
 width:j+(H.u+2)/3≤B
 weight:g+H.u≤U
 law:U-g≤3*(B-j)
 ati:g-j+(U-g-(B-j))≤81
 gw6:B≤335
 gw7:U≤145
 mass:((giF*gjk B U (g-j):ℕ):ℚ) ≤
  m+((giF*(200*(B-j)+1500*(U-g)+H.hi):ℕ):ℚ)
def valid(V E:giA):Prop:=
 let x:=V.b1
 let y:=(H.aEe E V).u1
 E.b0≤E.b1∧E.u0≤E.u1∧E.b0+(H.u+2)/3≤x∧E.u0+H.u≤V.u1 ∧
 E.u0≤3*E.b1∧E.u0≤E.b1+81∧4939≤35*E.b1+118*E.u1 ∧
 E.u0-E.b1+(V.u0-E.u1-(V.b1-E.b0))≤81∧V.u0≤3*(V.b1-E.b0)+E.u1 ∧
 gw5 E.b0 E.u0≤giI E.b1 E.u1 ∧
 max (gjk V.b0 V.u0 (E.u0-E.b1))
  (max (84164+114*x+979*y) (55239+20*x+1400*y)) ≤
  giI E.b1 E.u1+200*(x-E.b0)+1500*(y-E.u0)+H.hi
variable{H}{E V:giA}{j g B U r:ℕ}{m:ℚ}
instance:Decidable (H.valid V E):=by unfold valid;dsimp only;infer_instance
theorem gwR.aEe(h:H.gwR j g B U m)(hv:V.has B U)
  (he:E.has j g):(H.aEe E V).has B U:=by
 have hb:=h.width
 have hu:=h.weight
 have hx:=h.law
 have hd:=h.ati
 unfold gwT.aEe giA.has at *
 dsimp only
 exact⟨by omega,hv.2.1,by omega,by omega⟩
theorem gwR.valid(h:H.gwR j g B U m)
  (hv:V.has B U)(he:E.has j g):H.valid V E:=by
 have hh:=h.bho.cap.trans (Nat.cast_le.mpr
  (Nat.mul_le_mul_left giF (giI.mono he.2.1 he.2.2.2)))
 have hz:=Nat.le_of_mul_le_mul_left (Nat.cast_le.mp (h.bho.low.trans hh))
  (show 0<giF by decide)
 have ht:=h.mass.trans (add_le_add hh le_rfl)
 rw[←Nat.cast_add,Nat.cast_le,←Nat.mul_add] at ht
 have hp:=Nat.le_of_mul_le_mul_left ht (show 0<giF by decide)
 have h₀:=gjk.base h.gw6 h.gw7 (g-j)
 have h₁:=gjk.second h.gw6 h.gw7 (g-j)
 have h₂:=gjk.mono hv.1 hv.2.2.1
  (show E.u0-E.b1≤g-j by obtain⟨_,hb,hu,_⟩:=he;omega)
 have hw:=(h.aEe hv he).2.2.2
 have hb:=h.width
 have hu:=h.weight
 have hq:=h.law
 have hd:=h.ati
 have hline:=h.bho.line
 have hg:=h.bho.ux
 obtain⟨ha,hb',hi,hk⟩:=hv
 obtain⟨hc,hd',hr,ht'⟩:=he
 exact⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
  by unfold gw5 at *;omega,by omega⟩
theorem gwR.bound(h:H.gwR j g B U m)(he:E.has j g)
  (hr:r=0∨r=2→36≤B):((H.lower E r).eval j g B U:ℚ)≤ m:=by
 have hb:=h.width
 have hu:=h.weight
 have hB:=h.gw6
 have hU:=h.gw7
 by_cases hn:r=0∨r=1∨r=2
 · have hz:(H.lower E r).eval j g B U≤(giF:ℤ)*
     ((gjk B U (g-j):ℤ)-(↑(200*(B-j)+1500*(U-g)+H.hi:ℕ))):=by
    unfold lower gwX.eval
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold gjk
    dsimp only
    split_ifs<;>dsimp only<;>omega
   have hq:=Int.cast_le (R:=ℚ) |>.mpr hz
   have hp:=h.mass
   rw[Nat.cast_mul,Nat.cast_mul giF] at hp
   rw[Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast] at hq
   linarith only[hq,hp]
 refine le_trans ?_ h.bho.low
 rw[←Int.cast_natCast,Int.cast_le,Int.natCast_mul]
 unfold lower gwX.eval
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 obtain⟨hi,_,hk,_⟩:=he
 split_ifs<;>dsimp only<;>unfold gw5 at *<;>omega
end gwT
namespace gsQ
variable(G:gsQ)(V W:giA)
def residual:gwU:=⟨200,1500,G.s,G.t⟩
def aNJ:ℤ:=
 ((gjs:ℤ)-dLX 144500 63000 W.b0 W.u0 0 0 0)/giF
def main:gwY:=
 ⟨⟨aNJ W+G.k-G.x*V.b1-G.y*V.u1,G.s,G.t,G.x-G.s,G.y-G.t⟩,0⟩
def extra:gwY:=
 ⟨⟨-G.k+G.x*V.b1+G.y*V.u1,G.s,G.t,-G.x,-G.y⟩,0⟩
end gsQ
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gsQ
variable{G:gsQ}{H:gwT}{E V W:giA}
 {j g c v B U:ℕ}{t t':ℚ}
def dLS(G:gsQ)(H:gwT)(V E:giA)(pay:Bool):gwS→Bool
 | .skip=> !decide (H.valid V E)
 | .pay a=>pay && decide ((G.main V (H.aEe E V)).pick E (H.aEe E V) (H.lower E) a)
 | .fork u l r=>G.dLS H V (E.giS u false) pay l && G.dLS H V (E.giS u true) pay r
theorem dLS.sound{s:gwS}{pay:Bool}
  (h:G.dLS H V E pay s=true)(hp:H.gwR j g B U t)
  (hv:V.has B U)(he:E.has j g)(hz:0<V.b0)(hz':0<V.u0):
  pay=true∧ ∀wide, ∃W:giA,W.has B U∧0<W.b0∧0<W.u0 ∧
   giE wide j g B U 0 0 t ((G.main V W).fee.eval j g B U):=by
 induction s generalizing E with
 | skip=>
  have h':=hp.valid hv he
  simp[dLS,h'] at h
 | pay a=>
  simp only[dLS,Bool.and_eq_true,decide_eq_true_eq] at h
  have hw:=hp.aEe hv he
  have hm:0<(H.aEe E V).b0:=by unfold gwT.aEe;dsimp only;omega
  refine⟨h.1,fun wide=> ?_⟩
  obtain⟨p,hp'⟩:=h.2.take wide
  refine⟨_,hw,hm,by unfold gwT.aEe;dsimp only;omega,?_⟩
  exact hp'.2.2.sound he hw hm rfl (hp.bound he (fun h=>(hp'.2.1 h).trans hw.1))
   (hp'.ticket he (hp.bho.bho.upper hp.bho.us hp.bho.ux))
 | fork u _ _ hl hr=>
  simp only[dLS,Bool.and_eq_true] at h
  rcases he.giS u with hx|hx
  · exact hl h.1 hx
  exact hr h.2 hx
def check(G:gsQ)(H:gwT)(V E:giA):gwS→Bool
 | .skip=>decide (3*E.b1<E.u0)
 | .pay a=>decide ((G.extra V).gw2 E V (gw4 a) H.minor)
 | .fork u l r=>G.check H V (E.giS u false) l && G.check H V (E.giS u true) r
theorem check.sound{s:gwS}(h:G.check H V E s=true)
  (hv:V.has B U)(he:E.has c v)(hz:0<V.b0)(ha:v≤3*c)
  (hl:((giF*(200*c+1500*v+H.lo):ℕ):ℚ)≤t')(wide:Bool):
  giE wide c v B U 0 0 t' ((G.extra V).fee.eval c v B U):=by
 induction s generalizing E with
 | skip=>
  simp only[check,decide_eq_true_eq] at h
  obtain⟨_,hb,hu,_⟩:=he
  omega
 | pay a=>
  simp only[check,decide_eq_true_eq] at h
  refine h.1.sound he hv hz rfl (le_trans ?_ hl) (h.ticket he wide)
  rw[←Int.cast_natCast,Int.cast_le,Int.natCast_mul]
  unfold gwT.minor gwX.eval
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp only
  omega
 | fork u _ _ hl hr=>
  simp only[check,Bool.and_eq_true] at h
  rcases he.giS u with hx|hx
  · exact hl h.1 hx
  exact hr h.2 hx
theorem balance(G:gsQ)(V:giA){b u:ℕ}
  (hw:W.has (j+c+b) (g+v+u))(h₀:0<W.b0)(h₁:0<W.u0):
  (dLX 144500 63000 (j+c+b) (g+v+u) 0 0 0:ℚ) +
   ((G.main V W).fee.eval j g (j+c+b) (g+v+u):ℚ) +
   ((G.extra V).fee.eval c v (j+c+b) (g+v+u):ℚ) +
   (G.residual.cost b u:ℚ)≤gjs:=by
 have ho:dLX 144500 63000 (j+c+b) (g+v+u) 0 0 0 ≤
   dLX 144500 63000 W.b0 W.u0 0 0 0:=by
  rw[gj4 (h₀.trans_le hw.1) (h₁.trans_le hw.2.2.1),gj4 h₀ h₁]
  exact gw3 _ _ _ _ _ _ hw.1 hw.2.2.1
 have hx:aNJ W*(giF:ℤ) ≤
   (gjs:ℤ)-dLX 144500 63000 W.b0 W.u0 0 0 0:=
  Int.ediv_mul_le _ (show(giF:ℤ)≠0 by decide)
 have hh:=Int.cast_le (R:=ℚ) |>.mpr hx
 rw[Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Int.cast_natCast] at hh
 simp only[main,extra,gwX.eval,residual,gwU.cost,
  Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_mul,Int.cast_natCast,Nat.cast_add,Nat.cast_mul]
 linarith only[hh,Nat.cast_le (α:=ℚ) |>.mpr ho]
end gsQ
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
universe l
variable{α:Type l}{S:Finset α}{b u:α→ℕ}{m:α→ℚ}
variable{E F V:giA}{j g c v B U:ℕ}{t t':ℚ}
structure gi0(j g c v:ℕ) (t t':ℚ) (S:Finset α) (b u:α→ℕ) (m:α→ℚ):Prop where
 hB:j+c+(∑i∈S,b i)≤335
 hU:g+v+(∑i∈S,u i)≤145
 hD:g-j+(v-c)+(∑i∈S,(u i-b i))≤81
 first:gi2 j g t
 second:Frugal19 c v t'
 dim:c≤33
 high:25≤v
 start:(gjc 200 1500 c v:ℚ)≤t'
 cap:t'≤((giF*gja c v:ℕ):ℚ)
 extra:∀i∈S,Frugal19 (b i) (u i) (m i)∧m i≤(gjc 200 1500 (b i) (u i):ℚ)
 mass:((giF*gjk (j+c+∑i∈S,b i) (g+v+∑i∈S,u i)
  (g-j+(v-c)+∑i∈S,(u i-b i)):ℕ):ℚ)≤t+t'+∑i∈S,m i
variable{H:gwT}
def gwT.ready(H:gwT)(c v:ℕ)(t':ℚ):Prop:=
 H.u≤v∧((giF*(200*c+1500*v+H.lo):ℕ):ℚ)≤t' ∧
  t'≤((giF*(200*c+1500*v+H.hi):ℕ):ℚ)
namespace gi0
variable{G:gsQ}
theorem classify(h:gi0 j g c v t t' S b u m):
  (gwT.mk 0 19100 25).ready c v t' ∨
  (gwT.mk 19100 22900 32).ready c v t' ∨
  (gwT.mk 22900 24126 33).ready c v t':=by
 have hu:=h.cap
 unfold gja at hu
 rcases le_or_gt t' ((giF*(200*c+1500*v+19100):ℕ):ℚ) with hh|hh
 · exact .inl ⟨h.high,h.start,hh⟩
 have h₀:31<v:=by
  by_contra! h₀
  rw[if_pos h₀] at hu
  exact hh.not_ge hu
 rw[if_neg h₀.not_ge] at hu
 rcases le_or_gt t' ((giF*(200*c+1500*v+22900):ℕ):ℚ) with hy|hy
 · exact .inr (.inl ⟨h₀,hh.le,hy⟩)
 have h₁:32<v:=by
  by_contra! h₁
  rw[if_pos h₁] at hu
  exact hy.not_ge hu
 rw[if_neg h₁.not_ge] at hu
 exact .inr (.inr ⟨h₁,hy.le,hu⟩)
theorem crown(h:gi0 j g c v t t' S b u m)(hr:H.ready c v t'):
  H.gwR j g (j+c+∑i∈S,b i) (g+v+∑i∈S,u i) t:=by
 have hw:(∑i∈S,u i)≤3*(∑i∈S,b i):=by
  rw[mul_sum]
  exact sum_le_sum fun j hj=>(h.extra j hj).1.ux
 have hx:(∑i∈S,u i)≤(∑i∈S,b i) + ∑i∈S,(u i-b i):=by
  rw[←sum_add_distrib]
  exact sum_le_sum fun j hj=>by omega
 have hf:=h.second.ux
 have hd:=h.hD
 have ha:=hr.1
 refine⟨h.first,by omega,by omega,by omega,by omega,h.hB,h.hU,?_⟩
 have hh:=sum_le_sum (s:=S) fun i hi=>(h.extra i hi).2
 unfold gjc at hh
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hh
 have h₁:=h.mass.trans (add_le_add (add_le_add le_rfl hr.2.2) hh)
 rw[add_assoc t,←Nat.cast_add,←Nat.mul_add] at h₁
 refine le_trans ?_ (h₁.trans (add_le_add le_rfl (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (by omega)))))
 exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (gjk.mono le_rfl le_rfl (by omega)))
theorem close(h:gi0 j g c v t t' S b u m)(hr:H.ready c v t')
  (hv:V.has (j+c+∑i∈S,b i) (g+v+∑i∈S,u i))(wide:Bool)
  {s l r:gwS}{pay:Bool}(hp:0<V.b0)(hp':0<V.u0)
  (hs:G.dLS H V (H.scope V) pay s=true)
  (ht:pay=true→G.residual.gwV V gwW l=true ∧
    G.check H V H.band r=true):gjn wide j g c v t t' S b u m:=by
 classical
 have h₁:=hr.1
 have h₂:=h.second.ux
 have he:(H.scope V).has j g:=by
  obtain⟨_,hx,_,hy⟩:=hv
  exact⟨h.first.aaS,by dsimp[gwT.scope];omega,
   h.first.us,by dsimp[gwT.scope];omega⟩
 have hf:H.band.has c v:=
  ⟨by dsimp[gwT.band];omega,h.dim,h₁,h.second.extent.2.2.2⟩
 obtain⟨hpay,hclear⟩:=gsQ.dLS.sound hs (h.crown hr) hv he hp hp'
 obtain⟨hminor,hcheck⟩:=ht hpay
 obtain⟨W,hw,h₀,h₀',hμ⟩:=hclear wide
 have hμ':=gsQ.check.sound hcheck hv hf hp h₂ hr.2.1 wide
 have aux (i) (hi:i∈S):=
  gwU.gwV.sound hminor (h.extra i hi).1 hv (h.extra i hi).1.extent hp wide
 choose! ν hν h₃ using aux
 refine⟨_,_,ν,?_,hμ,hμ',h₃⟩
 have hg:=sum_le_sum hν
 unfold gwU.cost at hg
 rw[←Nat.cast_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum] at hg
 exact(add_le_add le_rfl hg).trans (G.balance (j:=j) (g:=g) (c:=c) (v:=v) V hw h₀ h₀')
end gi0
def goO(H:gwT)(V:giA):Prop:=
 ∀{α:Type*} {S:Finset α} {b u:α→ℕ} {m:α→ℚ} {j g c v:ℕ} {t t':ℚ},
  gi0 j g c v t t' S b u m→H.ready c v t' →
  V.has (j+c+∑i∈S,b i) (g+v+∑i∈S,u i)→ ∀wide,gjn wide j g c v t t' S b u m
theorem goO.dLS(G:gsQ)(s l r:gwS)(pay:Bool)
  (hh:0<V.b0∧0<V.u0∧G.dLS H V (H.scope V) pay s=true ∧
   (pay=true→G.residual.gwV V gwW l=true∧G.check H V H.band r=true)):
  goO H V:=
 fun hm hr hv wide=>gi0.close hm hr hv wide hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
theorem goO.gkL{V₀ V₁:giA}(a:goO.{l} H V₀)(b:goO.{l} H V₁)
  (h:∀x y,V.has x y→V₀.has x y∨V₁.has x y):goO.{l} H V:=by
 intro α S b' u m j g c v t t' p hr hv
 rcases h _ _ hv with h₀|h₁
 · exact a p hr h₀
 exact b p hr h₁
theorem gi0.reduce(h:gi0 j g c v t t' S b u m)
  (a:goO.{l} ⟨0,19100,25⟩ ⟨22,28,335,145⟩)
  (d:goO.{l} ⟨19100,22900,32⟩ ⟨24,35,335,145⟩)
  (e:goO.{l} ⟨22900,24126,33⟩ ⟨24,36,335,145⟩)
  (wide:Bool):gjn wide j g c v t t' S b u m:=by
 have hj:=h.first.aaS
 have hg:=h.first.us
 have hu:=h.second.ux
 rcases h.classify with hr | hr | hr
 · have hv:=hr.1
   exact a h hr ⟨by dsimp at *;omega,h.hB,by dsimp at *;omega,h.hU⟩ wide
 · have hv:=hr.1
   exact d h hr ⟨by dsimp at *;omega,h.hB,by dsimp at *;omega,h.hU⟩ wide
 · have hv:=hr.1
   exact e h hr ⟨by dsimp at *;omega,h.hB,by dsimp at *;omega,h.hU⟩ wide
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{h k k' c z d κ κ' σ t:ℚ}{N m N' m':ℕ}
theorem gjH.forward{c':ℚ}(hc:gjH h k c z d N m κ σ t)(hk:c≤c')
  (ha:κ'≤κ)(hN:N'≤N)(hm:m'≤ m):
  gjH h k c' z d N' m' κ' σ t:=by
 obtain⟨a,hb,ha'⟩:=hc.bound
 refine⟨hc.pos,hc.fee,a,⟨hb.1,?_⟩,?_⟩
 · intro e he hm'
   refine le_trans ?_ (hb.2 e he (hm'.trans hm))
   unfold gjI.gjJ
   refine div_le_div_of_nonneg_right ?_ gjI.gjK.le
   unfold aav
   refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono hN) ?_)
   · refine sum_le_sum fun i hi=> ?_
     unfold row
     refine sum_le_sum fun j hj=> ?_
     unfold cell aDU
     exact div_le_div_of_nonneg_right
      (aC9 (sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _))) le_rfl)) (by positivity)
   · intro i hi hni
     exact sum_nonneg fun j hj=>aCV _ _ _ _ _ _ _ _
 · exact lt_of_le_of_lt (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ha (nonneg_of_mul_nonneg_right hb.1 hc.fee))) ha'
structure gUy where
 fee:gwX
 tax:ℕ
 r:ℕ
 w:ℕ
namespace gUy
open gwU
def net(G:gUy)(j g B U:ℕ)(z:ℚ):=
 (G.fee.eval j g B U:ℚ)-G.tax*(z+1)
structure dYF(G:gUy) (V:giA) (p:giC)
  (j g B U:ℕ)(z:ℚ):Prop where
 pos:0<z
 cap:z≤p.left
 bGl:gjH (gTX p.v j g p.s) (gjT p.v j g p.s B U) (gjT p.v j g p.s G.r G.w)
  (gjT p.v j g p.s 144503 63003+p.eps) ((720/p.f)*z)
  (144500/(G.r+V.b0)+1) V.b1 (gjT p.v j g p.s B U) (G.net j g B U z) p.slope
variable{G:gUy}{R:gwX}{V:giA}{p:giC}
 {a b c d j g B U:ℕ}{x y z z₁ z₂:ℚ}
theorem dYF.mix{A C D F:ℕ}(h:dYF G V p a b A C z₁)(h':dYF G V p c d D F z₂)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d)
  (hB:(B:ℚ)=x*A+y*D)(hU:(U:ℚ)=x*C+y*F)
  (he:z=x*z₁+y*z₂)
  (hM:gjT p.v j g p.s B U=x*gjT p.v a b p.s A C+y*gjT p.v c d p.s D F):
  dYF G V p j g B U z:=by
 have aux (t:ℚ):t=x*t+y*t:=by rw[←add_mul,hs,one_mul]
 constructor
 · rw[he]
   rcases hx.eq_or_lt with hx|hx
   · subst x
     rw[zero_add] at hs
     simpa[hs] using h'.pos
   exact add_pos_of_pos_of_nonneg (mul_pos hx h.pos) (mul_nonneg hy h'.pos.le)
 · rw[he]
   exact(add_le_add (mul_le_mul_of_nonneg_left h.cap hx)
    (mul_le_mul_of_nonneg_left h'.cap hy)).trans_eq (aux _).symm
 refine h.bGl.mix h'.bGl hx hy hs ?_ hM ?_ ?_ ?_ hM ?_
 · unfold gTX
   dsimp only
   rw[ha,hb]
   ring
 · unfold gjT
   dsimp only
   rw[ha,hb]
   ring
 · unfold gjT
   dsimp only
   rw[ha,hb]
   linear_combination aux p.eps
 · rw[he]
   ring
 apply le_of_eq
 unfold net
 rw[he,G.fee.combine hs ha hb hB hU]
 linear_combination -(G.tax:ℚ)*hs
theorem dYF.axis(h:dYF G V p a b B U (R.eval a b B U))
  (h':dYF G V p c d B U (R.eval c d B U))
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d):
  dYF G V p j g B U (R.eval j g B U):=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs ha hb (aux _) (aux _) (R.combine hs ha hb (aux _) (aux _)) ?_
 unfold gjT
 dsimp only
 rw[ha,hb]
 ring
theorem dYF.other(h:dYF G V p j g a b (R.eval j g a b))
  (h':dYF G V p j g c d (R.eval j g c d))
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(B:ℚ)=x*a+y*c)(hb:(U:ℚ)=x*b+y*d):
  dYF G V p j g B U (R.eval j g B U):=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs (aux _) (aux _) ha hb (R.combine hs (aux _) (aux _) ha hb) ?_
 unfold gjT
 dsimp only
 rw[ha,hb]
 ring
theorem dYF.segment(h:dYF G V p j g B U z₁)(h':dYF G V p j g B U z₂)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)(he:z=x*z₁+y*z₂):
  dYF G V p j g B U z:=by
 have aux (t:ℚ):t=x*t+y*t:=by rw[←add_mul,hs,one_mul]
 exact h.mix h' hx hy hs (aux _) (aux _) (aux _) (aux _) he (aux _)
def bhv(G:gUy)(V:giA)(p:giC)
  (R:gwX)(j g B U:ℕ):Prop:=
 let n:=R.eval j g B U
 let a:=G.fee.eval j g B U-G.tax*(n+1)
 let k:=gjO p.v j g p.s B U
 let z:=gjO p.v j g p.s 144503 63003+p.eps
 let h:=gjN p.v j g p.s
 0<n∧n≤p.left∧0≤a ∧
  gjM h k (gjO p.v j g p.s G.r G.w) z (720*n.toNat) p.f (144500/(G.r+V.b0)+1) a.toNat p.slope
variable{G:gUy}{p:giC}{R:gwX}{E V:giA}
 {j g B U:ℕ}{wide:Bool}{Q:gUa}
instance:Decidable (G.bhv V p R j g B U):=by unfold bhv;dsimp only;infer_instance
theorem of_nat{z:ℤ}(hz:0≤z):(z.toNat:ℚ)=(z:ℚ):=by
 rw[←Int.cast_natCast,Int.toNat_of_nonneg hz]
theorem bhv.sound(h:G.bhv V p R j g B U)(hs:33*p.v≤p.s):
  G.dYF V p j g B U (R.eval j g B U):=by
 obtain⟨hl,hr,ht,hc⟩:=h
 have hi:=hc.sound V.b1
 rw[of_nat ht,Nat.cast_mul,of_nat hl.le,Nat.cast_ofNat,
   Nat.cast_add,gjR hs,gjS hs,gjS hs,gjS hs] at hi
 refine⟨Int.cast_pos.mpr hl,by exact_mod_cast hr,?_⟩
 unfold net
 rw[div_mul_eq_mul_div]
 push_cast at hi
 exact hi
def faces(G:gUy)(E V:giA)(p:giC)(R:gwX):Prop:=
 gwU.vertices E (fun j g=>gwU.vertices V (fun B U=>G.bhv V p R j g B U))
instance:Decidable (G.faces E V p R):=by unfold faces;infer_instance
theorem faces.sound(h:G.faces E V p R)(he:E.has j g)(hv:V.has B U)
  (hs:33*p.v≤p.s):G.dYF V p j g B U (R.eval j g B U):=by
 obtain⟨h₁,h₂,h₃,h₄⟩:=h
 have aux {a b:ℕ} (hh:vertices V (fun B U=>G.bhv V p R a b B U)):
   G.dYF V p a b B U (R.eval a b B U):=by
  obtain⟨p₀,p₁,p₂,p₃⟩:=hh
  have hd:vertices V (fun B U=>G.dYF V p a b B U (R.eval a b B U)):=
   ⟨p₀.sound hs,p₁.sound hs,p₂.sound hs,p₃.sound hs⟩
  exact hd.all (fun ha hb=>dYF.other ha hb) hv
 have hd:vertices E (fun j g=>G.dYF V p j g B U (R.eval j g B U)):=
  ⟨aux h₁,aux h₂,aux h₃,aux h₄⟩
 exact hd.all (fun ha hb=>dYF.axis ha hb) he
end gUy
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gUy
variable{G:gUy}{V E:giA}{j g B U r w:ℕ}
 {R S:gwX}{p:giC}{m:ℚ}{see wide:Bool}
def dual(G:gUy)(E V:giA)(p:giC)(R S:gwX):Prop:=
 let k:=gjO p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=gjO p.v E.b1 E.u1 p.s 144503 63003
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.eps ∧
  p.rate*y*a*min (6*(720*(p.left+1))+3*k*p.f) (12*(720*(p.left+1))+k*p.f)
   ≤ p.eps^2*p.f*(q*6*p.f)∧G.faces E V p R∧G.faces E V p S
instance:Decidable (G.dual E V p R S):=by unfold dual;dsimp only;infer_instance
theorem dual.sound(h:G.dual E V p R S)(he:E.has j g)(hv':V.has B U)
  (hmin:0<V.b0)(hb₀:G.r≤r)(hu₀:G.w≤w)
  (hlo:(R.eval j g B U:ℚ)≤ m)(hhi:m≤(S.eval j g B U:ℚ))
  (hT:gWB j g p.s p.v p.f p.rate wide see):
  ∃μ,μ+G.tax*m≤G.fee.eval j g B U∧gjr wide see j g B U r w m μ:=by
 let n:= ⌊m⌋₊
 let l:=R.eval j g B U
 let u:=S.eval j g B U
 have hn':m<(n:ℚ)+1:=Nat.lt_floor_add_one m
 have hd₁:=(h.2.2.2.2.2.2.1).sound he hv' h.2.1
 have hd₂:=(h.2.2.2.2.2.2.2).sound he hv' h.2.1
 have hnm:(n:ℚ)≤ m:=Nat.floor_le (hd₁.pos.le.trans hlo)
 have hlpos:0≤l:=by exact_mod_cast hd₁.pos.le
 have hupos:0≤u:=by exact_mod_cast hd₂.pos.le
 have hh₁:(l.toNat:ℚ)≤ m:=(of_nat hlpos).le.trans hlo
 have hh₂:(n:ℚ)≤(u.toNat:ℚ):=hnm.trans (hhi.trans_eq (of_nat hupos).symm)
 obtain⟨x,y,hx,hy,hadd,hnc⟩:=giD (Nat.le_floor hh₁) (Nat.cast_le.mp hh₂)
 rw[of_nat hlpos,of_nat hupos] at hnc
 obtain⟨hn,ht,h₀⟩:=hd₁.segment hd₂ hx hy hadd hnc
 have hl:=Nat.cast_pos (α:=ℚ) |>.mp hn
 have hu:=Nat.cast_le (α:=ℚ) |>.mp ht
 refine⟨G.net j g B U n,?_,n,p.s,p.v,p.f,p.rate,p.eps,hnm,hT,?_⟩
 · unfold net
   linarith only[mul_le_mul_of_nonneg_left hn'.le (Nat.cast_nonneg G.tax)]
 intro box l hg
 obtain⟨hv,hs,hf,hr,her,hm,_⟩:=h
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/(r+B)≤144500/(G.r+V.b0):=
  Nat.div_le_div_left (Nat.add_le_add hb₀ hb) (by omega)
 have hc:=h₀.forward (gjT.asC hs le_rfl le_rfl hb₀ hu₀) le_rfl
  (Nat.succ_le_succ hd) hb'
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ha:0≤(a:ℚ)/q:=by positivity
 refine⟨hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq]
   exact h₀.pos
 · refine⟨Nat.cast_pos.mpr her,(a:ℚ)/q,ha,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (aRS hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact aSs hq h₂
   rw[hg.aDD,hg.aDD,←gjS hs,←gjS hs]
   apply gjQ hf hq
   have hg₁:=gjO.asC hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=gjO.asC hs he.2.1 he.2.2.2 hb' hw'
   refine le_trans ?_ hm
   change p.rate*gjO p.v j g p.s 144503 63003*a*_≤_
   gcongr
 rw[hg.volume_eq,hg.aDD,hg.aDD,hg.aDD]
 intro J
 exact hc.valid
end gUy
theorem gjr.raise{j g B U r w:ℕ}{m m' μ:ℚ}{see wide:Bool}
  (h:gjr wide see j g B U r w m μ)(hm:m≤ m'):
  gjr wide see j g B U r w m' μ:=by
 obtain⟨n,s,v,f,R,ε,hn,hh,hp⟩:=h
 exact⟨n,s,v,f,R,ε,hn.trans hm,hh,hp⟩
theorem gjr.simple{j g B U r w:ℕ}{m μ:ℚ}{wide:Bool}
  (h:gjr wide false j g B U r w m μ):
  giE wide j g B U r w m μ:=by
 obtain⟨n,s,v,f,R,ε,hn,hh,hp⟩:=h
 exact⟨n,s,v,f,R,ε,hn,hh.resolve_right (by simp),hp⟩
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{N m:ℕ}{h k c z d p q κ σ t:ℚ}
 {z₁ d₁ σ₁ z₂ d₂ σ₂:ℚ}
variable{t₁ t₂:ℚ}
theorem gjH.between(h₀:gjH h k c z₁ d₁ N m κ σ₁ t₁)
  (h₃:gjH h k c z₂ d₂ N m κ σ₂ t₂)
  (hp:0≤p)(hq:0≤q)(hs:p+q=1)
  (ez:z=p*z₁+q*z₂)(ed:d=p*d₁+q*d₂)(eσ:p*σ₁+q*σ₂≤σ)
  (hd':d₁≤d₂)(ht':t₂≤t₁):
  gjH h k c z d N m κ σ (p*t₁+q*t₂):=by
 have aux (x:ℚ):x=p*x+q*x:=by rw[←add_mul,hs,one_mul]
 have prod:p*(d₁*t₁)+q*(d₂*t₂)≤d*(p*t₁+q*t₂):=by
  rw[ed]
  have ha:=mul_nonneg (mul_nonneg hp hq) (mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr ht'))
  linear_combination ha-(p*d₁*t₁+q*d₂*t₂)*hs
 have pos (x y:ℚ) (hx:0<x) (hy:0<y):0<p*x+q*y:=by
  rcases hp.eq_or_lt with hp'|hp'
  · subst p
    rw[zero_add] at hs
    rw[hs,zero_mul,one_mul,zero_add]
    exact hy
  exact add_pos_of_pos_of_nonneg (mul_pos hp' hx) (mul_nonneg hq hy.le)
 have hh:=h₀.pos
 have hd:=ed.symm ▸ pos _ _ h₀.fee h₃.fee
 obtain⟨a,ha,ha'⟩:=h₀.bound
 obtain⟨b,hb,hb'⟩:=h₃.bound
 refine⟨hh,hd,p*a+q*b,⟨?_,?_⟩,?_⟩
 · exact le_trans (add_nonneg (mul_nonneg hp ha.1) (mul_nonneg hq hb.1)) prod
 · intro e he hm
   have hc:gjI.gjJ h k c z d N e ≤
     p*gjI.gjJ h k c z₁ d₁ N e+q*gjI.gjJ h k c z₂ d₂ N e:=by
    unfold gjI.gjJ
    rw[←mul_div_assoc p,←mul_div_assoc q,←add_div]
    refine div_le_div_of_nonneg_right ?_ gjI.gjK.le
    unfold aav row cell
    rw[mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun i _=> ?_
    rw[mul_sum,mul_sum,←sum_add_distrib]
    refine sum_le_sum fun j _=>aDV hp hq hh h₀.pos h₃.pos (aux _) ?_
    rw[ez,ed]
    linear_combination-(i:ℚ)*aux k-((i+j+1:ℕ):ℚ)*aux c
   have hge:(1:ℚ)≤e:=by exact_mod_cast he
   have hh':=mul_le_mul_of_nonneg_left prod (mul_nonneg (sub_nonneg.mpr hge) (Nat.cast_nonneg e))
   exact hc.trans ((add_le_add (mul_le_mul_of_nonneg_left (ha.2 e he hm) hp)
    (mul_le_mul_of_nonneg_left (hb.2 e he hm) hq)).trans (by linarith only[hh']))
 · have h₁':=sub_pos.mpr ha'
   have h₂':=sub_pos.mpr hb'
   linarith only[pos _ _ h₁' h₂',eσ]
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gUy
variable{R M N f q a k A C P B G n D X₀ Y₀:ℕ}
def line(B G:ℕ)(t:ℚ):ℚ:=(B:ℚ)+G*(t/giF)
def tangent(P B G X₀ Y₀ D:ℕ):Prop:=
 2*P*D*B≥P^2*D+Y₀∧2*P*D*G≥X₀
instance:Decidable (tangent P B G X₀ Y₀ D):=by unfold tangent;infer_instance
theorem tangent.sound(h:tangent P B G X₀ Y₀ D)(t:ℚ)(ht:0≤t):
  X₀*(t/giF)+Y₀≤(line B G t)^2*D:=by
 have h₁:(P:ℚ)^2*D+Y₀≤2*P*D*B:=by exact_mod_cast h.1
 have h₂:(X₀:ℚ)≤2*P*D*G:=by exact_mod_cast h.2
 have h₃:=mul_le_mul_of_nonneg_right h₂ (show 0≤t/giF from
  div_nonneg ht (Nat.cast_nonneg _))
 have h₄:=mul_nonneg (sq_nonneg (line B G t-P)) (Nat.cast_nonneg (α:=ℚ) D)
 unfold line at *
 linarith only[h₁,h₃,h₄]
def gXK(P B G A k f q:ℕ):Prop:=
 tangent P B G (A*(6*720*giF)) (A*(6*720+3*k*f)) (f*(q*6*f)) ∨
 tangent P B G (A*(12*720*giF)) (A*(12*720+k*f)) (f*(q*6*f))
instance:Decidable (gXK P B G A k f q):=by unfold gXK;infer_instance
theorem gXK.sound(h:gXK P B G A k f q)(n:ℕ):
  (A:ℚ)*min (6*(720*((n:ℚ)+1))+3*k*f) (12*(720*((n:ℚ)+1))+k*f) ≤
   (line B G n)^2*f*(q*6*f):=by
 have w:(giF:ℚ)*(n/giF:ℚ)=n:=
  mul_div_cancel₀ _ (show(giF:ℚ)≠0 by norm_num[giF])
 rcases h with h|h
 · apply le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg A))
   have aux:=h.sound n (Nat.cast_nonneg _)
   simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at aux
   linear_combination aux-(A:ℚ)*6*720*w
 · apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg A))
   have aux:=h.sound n (Nat.cast_nonneg _)
   simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at aux
   linear_combination aux-(A:ℚ)*12*720*w
theorem gXJ(hf:0<f)(hq:0<q)
  (hh:(R:ℚ)*M*a*min (6*(720*((n:ℚ)+1))+3*k*f) (12*(720*((n:ℚ)+1))+k*f) ≤
   (line B G n)^2*f*(q*6*f)):
  (R:ℚ)*(M:ℚ)*(a/q)*min (density f (n+1)+k/2) (2*density f (n+1)+k/6) ≤
   (line B G n)^2*f:=by
 have hf':(0:ℚ)<f:=by exact_mod_cast hf
 have hq':(0:ℚ)<q:=by exact_mod_cast hq
 rcases le_total (6*(720*((n:ℚ)+1))+3*k*f) (12*(720*((n:ℚ)+1))+k*f) with ha|ha
 · rw[min_eq_left ha] at hh
   refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) ?_
   rw[aRF,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
   field_simp
   linarith only[hh]
 rw[min_eq_right ha] at hh
 refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) ?_
 rw[aRF,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
 field_simp
 linarith only[hh]
end gUy
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
structure gUx where
 s:ℕ
 v:ℕ
 f:ℕ
 rate:ℕ
 slope:ℕ
 last:ℕ
 pivot:ℕ
 base:ℕ
 aIb:ℕ
namespace gUy
open gwU
structure Node(G:gUy) (V:giA) (p:gUx) (l:ℕ)
  (j g B U:ℕ)(z:ℚ):Prop where
 pos:0<z
 bGl:gjH (gTX p.v j g p.s) (gjT p.v j g p.s B U) (gjT p.v j g p.s G.r G.w)
  (gjT p.v j g p.s 144503 63003+line p.base p.aIb z) ((720/p.f)*z)
  (144500/(G.r+V.b0)+1) V.b1 (gjT p.v j g p.s B U) (G.net j g B U z) l
variable{G:gUy}{R:gwX}{V:giA}{p:gUx}{l:ℕ}
 {a b c d j g B U:ℕ}{x y z z₁ z₂:ℚ}
theorem Node.mix{A C D F:ℕ}(h:Node G V p l a b A C z₁)(h':Node G V p l c d D F z₂)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d)
  (hB:(B:ℚ)=x*A+y*D)(hU:(U:ℚ)=x*C+y*F)
  (he:z=x*z₁+y*z₂)
  (hM:gjT p.v j g p.s B U=x*gjT p.v a b p.s A C+y*gjT p.v c d p.s D F):
  Node G V p l j g B U z:=by
 have aux (t:ℚ):t=x*t+y*t:=by rw[←add_mul,hs,one_mul]
 constructor
 · rw[he]
   rcases hx.eq_or_lt with hx|hx
   · subst x
     rw[zero_add] at hs
     simpa[hs] using h'.pos
   exact add_pos_of_pos_of_nonneg (mul_pos hx h.pos) (mul_nonneg hy h'.pos.le)
 refine h.bGl.mix h'.bGl hx hy hs ?_ hM ?_ ?_ ?_ hM ?_
 · unfold gTX
   dsimp only
   rw[ha,hb]
   ring
 · unfold gjT
   dsimp only
   rw[ha,hb]
   ring
 · unfold gjT
   dsimp only
   rw[ha,hb]
   unfold line
   rw[he]
   linear_combination aux p.base
 · rw[he]
   ring
 apply le_of_eq
 unfold net
 rw[he,G.fee.combine hs ha hb hB hU]
 linear_combination -(G.tax:ℚ)*hs
theorem Node.axis(h:Node G V p l a b B U (R.eval a b B U))
  (h':Node G V p l c d B U (R.eval c d B U))
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d):
  Node G V p l j g B U (R.eval j g B U):=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs ha hb (aux _) (aux _) (R.combine hs ha hb (aux _) (aux _)) ?_
 unfold gjT
 dsimp only
 rw[ha,hb]
 ring
theorem Node.other(h:Node G V p l j g a b (R.eval j g a b))
  (h':Node G V p l j g c d (R.eval j g c d))
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(B:ℚ)=x*a+y*c)(hb:(U:ℚ)=x*b+y*d):
  Node G V p l j g B U (R.eval j g B U):=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs (aux _) (aux _) ha hb (R.combine hs (aux _) (aux _) ha hb) ?_
 unfold gjT
 dsimp only
 rw[ha,hb]
 ring
def gUC(G:gUy)(V:giA)(p:gUx)(l:ℕ)
  (R:gwX)(j g B U:ℕ):Prop:=
 let n:=R.eval j g B U
 let a:=G.fee.eval j g B U-G.tax*(n+1)
 let k:=gjO p.v j g p.s B U
 let z:=gjO p.v j g p.s 144503 63003+(p.base+p.aIb*(n.toNat/giF))
 let h:=gjN p.v j g p.s
 0<n∧n.toNat/giF*giF=n.toNat∧0≤a ∧
  gjM h k (gjO p.v j g p.s G.r G.w) z (720*n.toNat) p.f (144500/(G.r+V.b0)+1) a.toNat l
variable{G:gUy}{p:gUx}{l:ℕ}{R:gwX}{E V:giA}
 {j g B U:ℕ}{wide:Bool}{Q:gUa}
instance:Decidable (G.gUC V p l R j g B U):=by unfold gUC;dsimp only;infer_instance
theorem gUC.sound(h:G.gUC V p l R j g B U)(hs:33*p.v≤p.s):
  G.Node V p l j g B U (R.eval j g B U):=by
 obtain⟨hl,hr,ht,hc⟩:=h
 have hi:=hc.sound V.b1
 rw[of_nat ht,Nat.cast_mul,of_nat hl.le,Nat.cast_ofNat,
   Nat.cast_add,gjR hs,gjS hs,gjS hs,gjS hs] at hi
 have eq:(((R.eval j g B U).toNat/giF:ℕ):ℚ)=((R.eval j g B U):ℚ)/giF:=by
  rw[eq_div_iff (show(giF:ℚ)≠0 by norm_num[giF]),←Nat.cast_mul,hr,of_nat hl.le]
 refine⟨Int.cast_pos.mpr hl,?_⟩
 unfold net
 rw[div_mul_eq_mul_div]
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,eq,Int.cast_sub,Int.cast_natCast,Int.cast_mul,Int.cast_add,Int.cast_one] at hi
 exact hi
def gUz(G:gUy)(E V:giA)(p:gUx)(l:ℕ)(R:gwX):Prop:=
 gwU.vertices E (fun j g=>gwU.vertices V (fun B U=>G.gUC V p l R j g B U))
instance:Decidable (G.gUz E V p l R):=by unfold gUz;infer_instance
theorem gUz.sound(h:G.gUz E V p l R)(he:E.has j g)(hv:V.has B U)
  (hs:33*p.v≤p.s):G.Node V p l j g B U (R.eval j g B U):=by
 obtain⟨h₁,h₂,h₃,h₄⟩:=h
 have aux {a b:ℕ} (hh:vertices V (fun B U=>G.gUC V p l R a b B U)):
   G.Node V p l a b B U (R.eval a b B U):=by
  obtain⟨p₀,p₁,p₂,p₃⟩:=hh
  have hd:vertices V (fun B U=>G.Node V p l a b B U (R.eval a b B U)):=
   ⟨p₀.sound hs,p₁.sound hs,p₂.sound hs,p₃.sound hs⟩
  exact hd.all (fun ha hb=>Node.other ha hb) hv
 have hd:vertices E (fun j g=>G.Node V p l j g B U (R.eval j g B U)):=
  ⟨aux h₁,aux h₂,aux h₃,aux h₄⟩
 exact hd.all (fun ha hb=>Node.axis ha hb) he
end gUy
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gUy
variable{G:gUy}{V E:giA}{j g B U r w:ℕ}
 {R S:gwX}{p:gUx}{m:ℚ}{see wide:Bool}
def gUB(G:gUy)(E V:giA)(p:gUx)(R S:gwX):Prop:=
 let k:=gjO p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=gjO p.v E.b1 E.u1 p.s 144503 63003
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.base ∧
  gXK p.pivot p.base p.aIb (p.rate*y*a) k p.f q∧p.last≤p.slope ∧
  G.gUz E V p p.slope R∧G.gUz E V p p.last S
instance:Decidable (G.gUB E V p R S):=by unfold gUB;dsimp only;infer_instance
theorem gUB.sound(h:G.gUB E V p R S)(he:E.has j g)(hv':V.has B U)
  (hmin:0<V.b0)(hb₀:G.r≤r)(hu₀:G.w≤w)
  (hlo:(R.eval j g B U:ℚ)≤ m)(hhi:m≤(S.eval j g B U:ℚ))
  (hT:gWB j g p.s p.v p.f p.rate wide see):
  ∃μ,μ+G.tax*m≤G.fee.eval j g B U∧gjr wide see j g B U r w m μ:=by
 let n:= ⌊m⌋₊
 let l:=R.eval j g B U
 let u:=S.eval j g B U
 have hn':m<(n:ℚ)+1:=Nat.lt_floor_add_one m
 have hd₁:=(h.2.2.2.2.2.2.2.1).sound he hv' h.2.1
 have hd₂:=(h.2.2.2.2.2.2.2.2).sound he hv' h.2.1
 have hnm:(n:ℚ)≤ m:=Nat.floor_le (hd₁.pos.le.trans hlo)
 have hlpos:0≤l:=by exact_mod_cast hd₁.pos.le
 have hupos:0≤u:=by exact_mod_cast hd₂.pos.le
 have hh₁:(l.toNat:ℚ)≤ m:=(of_nat hlpos).le.trans hlo
 have hh₂:(n:ℚ)≤(u.toNat:ℚ):=hnm.trans (hhi.trans_eq (of_nat hupos).symm)
 obtain⟨x,y,hx,hy,hadd,hnc⟩:=giD (Nat.le_floor hh₁) (Nat.cast_le.mp hh₂)
 rw[of_nat hlpos,of_nat hupos] at hnc
 have h₀:gjH (gTX p.v j g p.s) (gjT p.v j g p.s B U)
   (gjT p.v j g p.s G.r G.w)
   (gjT p.v j g p.s 144503 63003+line p.base p.aIb n) ((720/p.f)*n)
   (144500/(G.r+V.b0)+1) V.b1 (gjT p.v j g p.s B U) (G.net j g B U n)
   (x*p.slope+y*p.last):=by
  refine hd₁.bGl.between hd₂.bGl hx hy hadd ?_ ?_ ?_ ?_ (Nat.cast_le.mpr h.2.2.2.2.2.2.1)
  · unfold line
    rw[hnc]
    dsimp only[l,u]
    linear_combination -(gjT p.v j g p.s 144503 63003+p.base)*hadd
  · rw[hnc]
    dsimp only[l,u]
    ring
  · unfold net
    rw[hnc]
    dsimp only[l,u]
    linear_combination ((G.fee.eval j g B U:ℚ)-G.tax)*hadd
  exact mul_le_mul_of_nonneg_left (hlo.trans hhi) (by positivity)
 have hl:=Nat.cast_pos (α:=ℚ) |>.mp (show(0:ℚ)<n from hd₁.pos.trans_le
  (by rw[←of_nat hlpos];exact Nat.cast_le.mpr (Nat.le_floor hh₁)))
 refine⟨G.net j g B U n,?_,n,p.s,p.v,p.f,p.rate,line p.base p.aIb n,hnm,hT,?_⟩
 · unfold net
   linarith only[mul_le_mul_of_nonneg_left hn'.le (Nat.cast_nonneg G.tax)]
 intro box l hg
 obtain⟨hv,hs,hf,hr,her,hm,_⟩:=h
 obtain⟨hb,hb',hw,hw'⟩:=hv'
 have hd:144500/(r+B)≤144500/(G.r+V.b0):=
  Nat.div_le_div_left (Nat.add_le_add hb₀ hb) (by omega)
 have hc:=h₀.forward (gjT.asC hs le_rfl le_rfl hb₀ hu₀) le_rfl
  (Nat.succ_le_succ hd) hb'
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 have hq:0<q:=Nat.mul_pos (by omega) hv
 have h₁:144503*20*q≤a*p.s:=by
  dsimp[q,a]
  exact(show 144503*20*(p.s*p.v)=144503*20*p.v*p.s by ring).le.trans
   (Nat.mul_le_mul_right _ (le_max_left _ _))
 have h₂:63003*q≤a*p.v:=by
  rw[show 63003*q=63003*p.s*p.v by unfold q;ring]
  exact Nat.mul_le_mul_right _ (le_max_right _ _)
 have h₃:=Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
 have ha:0≤(a:ℚ)/q:=by positivity
 refine⟨hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
 · rw[hg.volume_eq]
   exact h₀.pos
 · have heps:(0:ℚ)<line p.base p.aIb n:=by unfold line;positivity
   refine⟨heps,(a:ℚ)/q,ha,?_,?_,?_⟩
   · rw[div_mul_eq_mul_div,le_div_iff₀ h₃]
     have h₄:=mul_le_mul_of_nonneg_left (aRS hq h₁) h₃.le
     have h₅:=congrArg (fun x=>((a:ℚ)/q)*x) hg.hor
     linarith only[h₄,h₅]
   · rw[hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
     exact aSs hq h₂
   rw[hg.aDD,hg.aDD,←gjS hs,←gjS hs]
   apply gXJ hf hq
   have hg₁:=gjO.asC hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
   have hg₂:=gjO.asC hs he.2.1 he.2.2.2 hb' hw'
   have hv₁:=hm.sound n
   rw[Nat.cast_mul,Nat.cast_mul] at hv₁
   refine le_trans ?_ hv₁
   gcongr
 rw[hg.volume_eq,hg.aDD,hg.aDD,hg.aDD]
 intro J
 exact hc.valid
end gUy
end aaa.aeP
end
end
end
section
noncomputable section
namespace aaa.aeP.gyF
/-- Tables of the fields other than the mantissas of the compressed slopes and pivot. -/
private def gUs:ℕ→ℕ
| 0=>0xc01c8000360000d66600dc0001b0000723100720000d80003619803500007c0002248c01b80003e0001006200e40001f00007a3300660000f80003c91803b00006c0001cccc01a80003e0001005600fc0001900006ca300660001280004c95803f00005c000190cc01e8000360000e96600d4000210000902b007a0000d80003a1a80350000a4000280a40198000560001504600ec0001d00007c8300720001080004511803700007c0001e0cc01e8000320000d92600ec0001d00007b29005e0001380005091803700007c0001e88401b8000360000e04600ec0001b00007439006e0000f80003c11803700007c000200a401c8000420001084600e40001f00007b21006a0001180004890803300009c000284a401a8000460001206200ec0001d000082210066000108000401980390000740001cccc01a8000420001005600ec0001f00008223007200010800045148031000094000244a401c8000360000e66600f40001b00006c81005e0001180004490802f0000940002448401c8000420001145200c4000230000892300720000e80003991803900007c0001f08c01d8000360000d64600ec0001900006a290066000128000489080310000940002448c01e8000360000d96200d40002700009829006e0001180004810803300009c000264a401b8000420001146200c4000270000992300660001180004894803900006c0001d0cc01c8000360000e86200cc00027000099230072000108000411180370000740001c08c01c80003a0000e45600e40001b0000723900620001280004811803d00006c0001d20401a80003a0000f06200e40001d00007423007a0000b80002e51803f000054000172c401c80003e0000f44200d40002500009029006e0000f80004111803b00007c0001f1840198000460001106600d4000210000812300760000f80004115803900007c000208ec01e8000320000d90200cc00023000090210066000128000481c802f00008c0002448401c80003a0000e86600cc0002300008929006e0000e80003d11803d0000740001d20c01b8000360000e04600f4000190000649300760000d80003a14803500008c000244a401c80003e0000f64200c40002d0000b023006600010800044918033000094000244ac01980003e0001024200c40002300009121006a0001080004418803900008400020c8c01d8000320000d64600e40001d00007a3b006a0001180004415803d00005c000172cc01a8000460001205600e40001b00006a29006e0000d80003911803b00007c0001f20401980004e0001424600ec0001d00007b2100720001080004119803d000064000192c401c80003a0000e66600ec0001f00007c2300760000e80003910803500007c000200cc01a8000420001124600d4000230000912900660001280004c10803300008c000220e401c8000360000d66200cc0002300009121006e0000e80003c1180370000840002008c01e80002e0000c94200d4000230000902900660001480005011803d0000640001920c01c80003e0000f46200dc0002300008a3300720000d80003d11803b00006c0001e88401c80003a0000e64600f40001900006cb3006e0000e80003919803d00006c0001d28c01e8000320000c94600fc0001500005ca100720000f80004111803f00005c0001928c01c8000320000d45600e40001b0000742100660001280004c9080310000940002648401980004a0001325600ec0001b0000732100720000d80003591803b0000640001a88401b8000420001144600ec0001b0000722b006e0000e80003911803700007c0001e08c01a80003a0000f24600e40001b00006b21006e0000d8000391880370000740001e8cc01c80003e0001145200e40002100008a33007e0000b8000325880350000740001c0c40198000420001124600d40001f00008121006e000118000451180370000740001e08c01c80003e0001046600fc00015000054a3006a00010800044148035000094000240cc01c80003a0000e84600fc0001700005cb300760000e80004111803900007c0002288c01a8000420001125600e40001b00007a2b007a0000d8000361880370000740001c08c01c8000360000d86600e40001b00006a31006600010800040108037000084000208cc01d80003a0000f45200bc000250000992300720000f80003d11803b0000740001d0cc01e80002e0000c96600dc0001b00006a23006e0000d80003519803d00006c0001b08c01e8000320000d94200e4000210000822300760000c80003211803d00006c0001b28c01d8000360000d44600f40001b0000742300760000e80003e19803d00006c0001d0c401a8000460001106600e40001d00007a3300720000e80003919803f00005c0001728c01c8000360000e46600ec0001900006c23006e0000f80004011803b0000740001d08401a80004a0001304600e40001d00008229006a0001180004810803700007c0001e8cc01d80003a0000f84600e40001b00006a2100720001080004511803b00006c0001b08c01c8000360000d84600e40001d00008221006e0000d8000351880330000940002408c01e80002e0000b84200d40001f0000802100660001380004c10803500009c000260840198000460001104600ec0001d00007a23007a0000b80003211803900007c0002088c01d8000320000c86600e40001d00007221006a0001080004411803900006c0001c88401b8000420001044600ec0001900006c3300760000d80003619803b00006c0001d08401b80003e0000f44600f40001700006431006a0000f80003c19803d00005c000170cc01d8000360000e86600f40001900006421006a0000e80003c11803d000064000190c401b80003a0000e44600e40001b0000722b007a0000c80003611803900007c000208ac01d8000360000e44200d40002300008821006a000108000401880370000740001c8cc01c80003a0000f45600e40001d00007a21006a0001280004811803d0000640001b0c401a80003a0000e04200dc0001b00006a21006a0000f80003c1080350000840002008
| 1=>0xc01d80003e0001084600f40001d00007c2300760000e80003e13803b00007c0001e8ac01d8000320000d85600ec0001b0000732b006e0000c80003111803b0000640001acec01e8000360000d84e00f40001b00006ca7007200010800045198037000064000188cc01e80002a0000b96200c4000210000892300660001080004495803b00006c0001acac01d8000360000e46600cc000230000892300760000e8000391980350000940002648c01d8000320000c8c600ec0001d0000743700760000e80004190803500008c000264ac01d80003a0001046200e4000210000822900620001580005411803b00005c0001908401c80003a0000e44600c4000230000912300760000f80003d19803b0000640001a8ec01d8000360000d47600dc0001f00007a33007e0000c8000361980370000740001e0a401c8000360000d84200cc0002300009029006a000108000401d803500008c000264a401a80004e0001405600fc0001700006421006e0001280004811803b00006c0001b0a401d80003a0000f44600d40001f0000783b00760000e8000399c803900008c00022c8c01d8000360000f64600ec0001b00006c4100720000e80003e1080350000840002218401c8000460001184200dc0002300008b23007a0000c80003613803b00007c000208cc01b8000460001204600d40001f0000803b007e0000c8000321080330000a40002848c01d8000320000c8e600d40001f0000792700760000c80003631803b00006c0001d14c01e8000360000d96a00d4000230000884300760000f80003e21803b00007c0001ec8401980004a0001205600ec0001f00008323007e0000c80003253803b0000740001d1c40178000520001424600f4000190000643700660001180004890803700008c0002488401c80003e0001066600ec0001f00007b3100720000e80003e1880390000740002088401a8000460001324600ec0001d00008433006a0000f80003c15803b0000740001c8ac01d8000320000d87600f4000170000642b007a0000c80003215803b00006c0001f08c01d80003a0001045600ec0001b00006c5300760000d80003a31803b00006c0001d1c401c80003a0000f64200dc000210000882b00720000e80004119803900007c000228cc01d8000320000d65200cc000270000a03b007a0000c8000361580390000740001f0cc01e80002a0000b86600d40001d0000702300720000c80003191803d0000740001d0cc01a8000460001107200bc0002b0000b12300720000d80003999803b0000740001e8e401c80003a0000f46600ec0001b00006c6300760000e80003e31803d00006c0001d09401c80003a0000f66600c40002100008921005e0001380004c908037000094000248cc01a8000460001224600ec0001b0000743700720000e80003e1080330000b40002c08401c8000460001188600f400017000064910066000118000441580350000840002049c01d80003e0000f92200d40002500009833006a0000e800038918037000084000200cc01d80003a0000f67200cc000290000a033007a0000d80003a49803b00006c0001a8ac01e80003a0000e96600f4000190000743300720000e80003d9180390000740001ecc401c8000420001088600ec0001f00007c2500720000f80003e19803500007c000204ac01a8000360000e24600cc0002100008123006a0001080004895803b00006c0001b1c401a8000460001107200c4000290000a12300760000d80003e1880310000ac0002c4a40188000520001425600fc00019000064b100720000e8000391980390000740001d0c40188000520001524600f40001900006c3b007a0000e80003a4980370000740001e8cc01d8000320000c64600dc0001b0000682100720000d80003a10802f00008c0002648c01c80003a0000e47200cc000210000912100720000f80004114803100009c000284a401c80003e0001064200dc0001f00008233006a0000f80003c19803500008c000224ac01d8000360000e47200cc000270000a021006a000108000441480330000940002848c01f8000320000d96200cc000270000983300720000c80003519803f00005c000170cc01e80003a0000e94600d4000210000803b006a0000f8000409380370000740002008c01e80003a0000e84200bc000290000a921006a0001380005011803f00005c0001708401a80004a0001207600d40001f0000792100720000f80003d99803b00006c0001cce401c8000360000e64200cc0001f0000782100620001180004c90803300009c000260ec01c8000420001045600ec0001d000073310072000118000451880370000840002008c01b8000360000e44600e40001900006a2300720000c800036118035000084000220e40198000420001024600d40001d0000812300760000d80003d14802f0000940002848401a80004a0001305600e40001b00006a3900660001280004818803300008c0002248c01d8000320000d8e600f40001b00006c91006a0001280004c94803500008c000220a401880004a0001424600ec0001d00007c2b00760000e80003991803b0000740001d20c01d80003e0000f86600ec0001d00007a3300720000d800039908031000094000264a401980004a0001225600fc00015000054b3006e0000f80003c1580350000740001c0cc01b80003e0001104600dc000210000802b00720000c80003218803100009c0002848c01c8000420001046200d4000230000903b006e000108000441580370000740001e88401c8000460001144600d40002100008023007a0000c8000361b803900007c0001e8ac01b8000420001104200dc000210000882300760000b80003219803f0000640001928c01c8000320000d86200dc0001f00008023006a0000f80003c1180390000640001908c01d80003a0000e8c200e40001f00007c2100620001580005490803700008c000240a401880004e0001304600ec0001d00007b31006a0001380004c19803700007c000200ec01e8000360000d86a00dc000190000622100720000f8000411880350000a40002808
| 2=>0x401a8000520001506600fc000190000643500720000f80003e29803300009c000264ac01b80003e0001044600e400023000092310072000108000419880350000a40002a08c01b80003a0000f07600d40001f00008033007e0000c8000361b803b0000640001b24401980003e0001124600e40001d00007c35006e00010800044308035000084000200d401a8000460001106e00f40001b00007c23006e0001080004c91803d0000740001f09401c8000420001084e00e40001d00008a2900760000f80004110803b00007c0002118c01d80003a0000f8ee00ec0001b00007c39006a0001280004c91803500008c0002248c01d80003e000108c600e40001f00008463006e0001080004895803b00007400020cc40198000520001524600ec0001f00008427007e0000c80003652803100009c0002a48c01a8000460001224a00c40002300009023006600012800048a1803f00006c0001b2840198000560001505600fc0001700005cb700760000f80003d1c8039000084000230cc01d8000320000c65200dc000190000623100720000c80003599803100007c0002248c01d80002e0000c85200dc0001b000068210072000118000459880330000b40002c0cc01d8000320000c44600f40001b00006cd3006e0000e80003d1d8037000094000248cc01b8000460001146600ec0001900006c37007a0000c800036d9803b00006c0001d2040178000460001424600ec000210000846100660001180004c10803100009c0002808401a8000460001204a00d400023000088610066000148000501d803d00006c0001d25c01e8000360000ea4200d4000250000a12b007a0000e80003e40803100009c000264a401b80003a0000e64600ec0001d0000742b007e0000c8000325a803700008c000228dc01b8000320000d46200d4000250000984700760000b800032388037000084000200cc01f8000320000d84600e40001f0000842100660001380004ca380350000940002848c01980003a0000f24600f40001500005ca300760000c80003599803d0000640001909c01e80002e0000c87200dc0001900006a33006e0001180004511803b00006c0001f0a401a80003e0001007600ec0001d00007441006a0001180004c10803100008c0002848401c80003a0001144200d4000210000902300760000c80003a19803b000074000208e401c80003e0001145200d40002300009043006a0001080004891803d00005c000196cc01a80004a0001224e00ec0001f00007a2300760000f80003e1b803d00005c000190dc01a80003a0000f06600ec0001f00007c650066000108000441d803b000064000191440198000560001605200cc0001f0000783300760000d8000359c8035000094000241840178000420001124600cc000270000b123007a0000a80002a198033000084000204ac01f80002e0000c86e00ec000190000622b006e0000c80003511803300008c000220ac01d80003a0000e47600ec0001d00007c73007200011800045198033000084000220ac01d8000360000d86a00d4000210000888100760000f80004191803100008c0002848c01e80003a0000f86600dc0001b00007821006e0001180004513803b00007c0001f21401c8000420001147200c4000230000882100760000f80004119803b0000740001f24c01d8000320000c85600f40001900006d23006e0000f8000411d803d0000640001b2dc01c80003e0001064600e400019000062290066000108000401d80390000640001a8ec01e80002e0000b92200e40001900006323006600012800048918035000094000240ac01b8000420001044600dc0001d0000703300720000f80003e31803900007c0001ecc40188000420001224200bc000210000912300660000f80004490803300007c0002008401b8000420001005200dc0002100008321005e0001380005490803700007c0001e8dc01e8000320000e84200cc0002300009129006e0001280004c1080330000b40002c0e401b8000420001106200bc0002b0000a92100760001080004210803900008c0002311c01c8000320000d66600f40001700005c8300720000c8000311880330000ac0002a0cc01f8000320000c86200cc000290000a8210066000118000481d803b00006c0001d10401b8000460001104200cc000270000a92100660001280004c148037000094000260a401c8000420001086200cc000270000982900620001580005891803900007c00020ccc01d80002e0000b86600e40001f00007c31006e0001280004911803b00006c0001accc01b8000460001104200c40002f0000b82300660001180004c948035000084000200ac01d80003a0000f86a00e40001f00007c4100720000f80004221803500008c0002249401a80004e0001307600ec0001d0000842100720000f80004511803b0000740001f0ec01a8000460001207600ec0001f0000833100660001480005095803900007c0001e8ec0188000420001224600e40001d0000823b00720000c8000319980390000640001ac8c01c8000320000c44200dc0001900006a23006a000108000401880390000740001e88c01e8000360000e96a00e40001f00008421006600010800044108037000084000208d40188000520001404600f40001b00006c2b00760000e800039948037000094000240a401a80004a0001204a00e40002100008c23007a0000b80003241803d00006c0001d0e40198000520001405600f40001500005c23006e000108000441d803b00007c000210cc01c8000420001064600d40001d0000782300760000c8000321d8035000084000204ac01d8000360000d87200e40001b00007231006e0001180004919803b0000740001d09401b8000460001105600f40001b0000742900660001480005415803500007c0002008c01f80002a0000b84200e40001b00006a2100720000d80003518803500008c0002248c01b80003e0000f07600f4000190000643b006e000108000401d803b0000640001b14c01a8000420001124a00d4000210000883b006e0000e80003c19803d0000640001b29
| 3=>0xc01e8000320000da2600f40001b00006ce1005e0001680006090803300009c0002851401b8000420001146a00cc000210000802b007a0000c80003253803f0000640001b68401a80004a0001308200e40002100008337007a0000b80002e13803d000064000191cc01e80002e0000ba4600fc0001b00006cc300760001080004619803700008c0002488c01e80003a0000f96600d40002100008833006a000118000489d803700007c0001e8ec01d80003a0000ea6600e40001f00008431006e0001380004c11803b000084000211c401d8000460001184200e40002300009433006e0000c80003410802f0000840002048c01f80002a0000a86600d40001d0000783b00620000f80004091803f0000640001968c01e8000320000cb6600dc0002100008a2100760000e80003d18803b00007c0001e8cc01a80004e0001424200c40002d0000b92100620001880006010803900008c000230c401b80004e0001346600fc0001b00006cb3007a0000e80003ad9803b0000740001d2cc01b8000460001207600cc000270000a92100620001680005891803900008400020ccc01c8000460001144600dc0002500009a31006a0000d80003811803b00006c0001e8ec01d8000360000f65200d40001f0000882100620001280004c11803b0000740001d15c01d8000360000d92200e40001d00007c3700760000e80003a32803900007c0001e8d401b80003e0001046e00fc0001b000074a300760000e80004511803b00007400020cac01d80003e0001090600ec0001f00008a2b00760000f800045108035000094000284840198000520001525200c4000230000892b006a0000f80004414803b00007c00020cac01c80003e0000f86e00f40001d0000748500720000f80004230803900008400022c8401980004e000132ca00cc0002b0000a83b00760000e80003e43803b0000640001b20401a80003e0000f07600f40001900007439006e0000f800040198037000084000220c401c80003e0001146600d40001d00007927007e0000b8000326880310000a40002c08401d80003e0000f8c600f40001b00006da5006e0001180004991803d00005c000176cc01d80003e0001047600fc0001b00006ce100760000f800042108039000084000208e401780005a0001724600ec0001b00007523006e00011800044158039000084000208ec01e80003a0000e94e00dc0002300009029006e000118000481c803b0000840002119401c800046000118ce00fc00017000064b700720000e80003e2880350000a40002a0ac01c8000420001088600e40001f00007c7300660001480005c90803300009c0002850c01e80002a0000a94600f4000150000542300760000b80002e11803b0000640001a8cc01c8000360000f47600f40001b00006c3b006e0001080004431803b0000740001d28401a8000460001125200cc000290000a833007a0000a80002a59803b00005c000190ec01a80003e0000f25600d40001b00007033006a0000d80003419803b00006400018cc401c8000320000c66600dc0001f0000812b007a0000c8000325a80390000840002114401b80004a0001210200e40002500009331006a00015800054108037000094000240cc01e80003a0000f92600ec0001f00007c7300720000f80003e298035000084000224e40198000560001604200dc0002500009a3300760000d80003d988033000084000220a40188000460001225200dc0001d00007a3700760000d80003a49803b00006c0001b20401c80003e0000f66a00ec0001f0000844700760000f80004232803b0000740002288c01d80003a0001147200d400023000098290072000108000491480330000a40002a0e401b8000460001304600f40001d00007c3700760000f80003e4b803f00005c0001b0cc01e80002e0000cb4600dc0002100009029006e0001080004891803b00007c0001eca40178000520001624200cc000250000a12b007a0000e80003a1b803d00006c0001d68c01e8000360000f86200dc000210000902300760000c80003990803900008400022ccc01e8000360000d98600f40001b00006d0300760000e80003e4b803d0000740001d25c01e8000360000ea0600ec0001b00007a3100760000e80004119803d00006c0001b25c01d8000360000e84a00e40002300008c250072000108000462080310000b40002c4a401b8000460001106200d40002500009045007600010800042208033000094000260cc0198000460001324200d40002500009861006e00011800049998035000094000240ec01d8000320000c47600d40002100008821006a000128000485080350000a4000280c401980004e0001406600cc0002300008823007a0000e80003a5a80350000840002248401980003a0000f04600ec0001900006483006e0001180004413803300008c0002458c01c80003e0000f84e00dc0002100009021006200014800054948033000094000260e401d80003e0001088600dc000210000912300720000e80004510803300008c000240cc01d80003e0001065200ec0001f00008331006e0000f80003c18803300009c000280ac01e8000360000db4200dc000230000903300760000e80003e29803500008c0002648401a80004a0001307200e40001f0000843300760000c800036218039000084000228ec01e8000360000e90e00f40001900006d3300760000d80003a99803f0000640001b44c01b80003e0001145600fc0001900006cb5006e0001080004199803d0000740001d09401b8000420001044a00dc0002300008b2500720000c80003591803900007c000228e401a80004e0001407600f40001700006427007e0000c80003213803100008c000264840188000560001525200e40001f0000845100760000f80003e1180350000740001e0a401c8000360000e44600ec0001f00007b3b00760000e80003e2180370000940002488401980003e0001024200d4000270000984100620001080004091803f0000540001508c01e80002e0000ba6600fc0001500005c3300760000e80003a49803b000084000210c
| 4=>0xc01b8000460001108e00fc0001b00006cd3007a0000d80003a61803d00006c0001d38c01e8000360000e9ee00e40001f00007c4500760000f8000421a802f0000ac0002e4840168000520001624200e40002100008c2500720001080004622803700008400022c8c01f80002a0000b86e00fc00015000054b7007a0000b80003291803d00005c000170dc01d80002e0000c8c200ec0002300008c4300760000c8000319d803500008c0002450c01b8000420001145600d4000250000982b00660001280005891803d00007c0001f0cc01b8000460001246600e40002100008b2100660001580005c1180310000ac0002e48c01b80004e0001344600f40001900007435006e0000f80004411803b00007400020cec01c80003e00010aca00e40001f00008455006e0001080004819803d00005c000192dc01e8000320000c92e00ec000190000647700760000c8000362b803900006c0001a8dc01c8000360000d8a600dc0001d0000723700760000c8000364b803b00006c0001b1dc01c80003a0000f46e00e40001f00007c5500720000f8000422280390000840002111c01d80002e0000c90600ec000190000649100720000c8000361180370000840002219c0198000460001230600f40001b0000751700760000f80004221803900007c0002110c01c80003e0001245600ec0001f00008a3300760001080004119803100009c0002c48c01b8000460001446600e40002100008b31006e000128000501980370000940002888c01b80004a0001446600d4000250000922300620001480005c91803f00005c0001768c01a8000460001204600f40001b00006d37007a0000d80003a31803700007c0001e8d401d8000420001188e00ec0001b00006a33007a0000d800036db803d00006c0001b6cc01e8000360000d9e200e4000230000923b00660001380005c91803b0000640001b4cc01d80002e0000c92600ec0001b00006d2300720000d80003d19803700007c000220ec01e8000360000ea7600ec0001d0000743900720000f80003e38803700007c00020cc401880005a0001704600d4000230000882300760000c80003690803700007c0001ecc401a80004a0001225600ec0001f00007c53007a0000d8000367a803900008c0002289c01e80002a0000bb6600e40001900007223007a0000b8000324b803500007c000224ac01e8000360000da5600dc000210000823b007a0000c80003681803f00005c0001709c01f80002e0000c94a00ec0001f00007c33007e0000a80002ed9803100009c0002a48401a80004e0001325200cc000290000a139006a000158000541d8039000084000210cc01f8000320000d84e00ec0002100008c53007a0000b800032998039000064000188ec01d80002e0000b8e600fc00015000055b3006e0000f80004091803d00005c0001918c01b8000420001025600dc0001d00007a2b006e0000f8000411980310000940002648c01b8000460001206200dc00025000090a1006a0001280004c4080330000a40002850c01e80003e0000f92600e40002300008c63006a000148000549180330000b40002e48c01880005a0001724200c40002f0000c023006a0000d8000349180330000740001c48c01980004a0001204600d40002300008947006a00010800050918037000084000208c401a80004e0001326200dc0002500009061006e0001280004861803100009c0002848c01d8000420001096600dc000270000a02100660001680005c1180310000ac0002c48c01e80002e0000b85200dc000230000884300660001380004c91803100008c0002248401a8000460001126600dc0002500009023006a0001280004890803500009c0002618c0188000520001524200e40002500009b3100660000e800038118037000074000200c401a8000420001225600cc0002100009129006a0000f80003c1a8033000084000220cc01c80003a0000f84e00ec0001b0000747500720000e80003e2880370000740001eccc01d80003e0000f88a00e40001f00007c3500720000e80003d9a803900007c0001e8a401a8000420001106e00fc0001700005ca50066000128000501180350000740001c49401b80003e0000f64200d40002700009847007a0000d80003e158035000084000264ac01e80003a0001086200dc0002100008883007a0000e80003e50803500008c0002848c01a8000460001425200dc000210000992300760000e80004215803900007c0002109401d80003a0000e88200ec0001d0000744500720000e80003a2080390000840002488c01e8000320000db4600ec0001d00007c65006600012800048a180390000640001b14c01e8000320000d8e600e40001d00007437007a0000e80003e148039000074000228cc01a8000460001305200dc0001d0000733100660001480005811803d00006c0001d6dc01d80003e0000f8ae00e40002100008427007a0000d80003688803900008c0002318c01e8000320000da7600dc0002100008a33007a0000d80003a99803b00007c00020ce401c80003e0001086a00e400021000084550066000138000541180330000840002448c01c80003e0000f46e00f40001b000074a5006e000118000441c803500007c000200ac01d8000320000e87200cc000230000892b007e0000d80003611803500009c0002a48c01b80004a0001344200d40002500009081006e0001180004850803100009c0002c48c01f80002e0000cb6600fc00019000065b100760000f8000421880310000ac0002c08c01d80003e0000fa4600e4000210000922b007a0000d8000364380350000840002051c01f8000360000d96a00dc0001f0000832100760001080004619803b0000740001f4c401c8000460001147600f40001700005da3007a0000c80003295803f00005c000170dc01f80002e0000ca4600f40001900006d290062000168000581d803b0000740001d14401980003e0001006600e40001d00007c41006e0001280004812803b0000840002118c01f80002a0000b96e00f40001700005cb7007e0000b800032d1803700007c000208a
| 5=>0x100660001280004893803d00006c0001f0d401d80003e000108ae00e40001f00008435007200010800041128039000084000208d401c8000420001064e00ec0001900006437007e0000c800036d9803f00006c0001d0cc01b8000420001045200d40002500009065006a00011800044128037000094000240ec01f80002e0000c84e00f40001700005db700760000c80003221803d0000640001b49c01e8000320000da2e00f40001b00006d15006a0001380005018803b0000840002111401c8000460001164a00c4000250000a921005e0001280005490803500008c000260cc01a8000360000f24600e4000190000722b006a0000d80003811803900006c0001b48c01b80003a0001045600ec0001d00007523007e0000c80003663803b0000740001d1dc01f8000320000da0200d4000270000982700760000d8000411180390000740001ccdc01e8000360000d8e600dc0001d0000823100720000e8000391a803700006c0001ccc401a8000420001324600d4000230000a12100660001080004815803d00006c0001f09c01e8000360000eb6600ec0001d0000749700660001180004814803500008c0002220401b8000460001208200d40002300009063006600012800048b2803300008c0002648c01e80003a0000f96e00ec0001f000084870076000108000422180390000840002118c01c80003e0001066e00e4000210000842300760000e80004599803b00007c00022c8401c8000360000e8a200cc0002100008125006e0000f800045108037000084000200940198000420001124e00ec0001d0000744500720000e80003a1280390000740001f09401c80003e0000f84a00d4000250000a02100660001380005414803b00007c0002114401a80004a0001206e00d40002500009925005e00013800058908039000084000210dc01b8000360000d46e00d40002100008947007e0000d80003680803900007c0001f18401b8000460001145600f40001700006c33007a0000c80003a99803900006c0002088401a80003a0000e06a00dc000230000992b00720001080004911803d00006c0001d44c01d80003e0001086a00cc000290000b02b007e0000b80002e69803d00005c0001b4cc01d8000320000e84600fc00017000064c300760000d80003e908037000084000200ec01e8000320000cb4200dc0001f0000803b00760000e80003e91803700008c000264a401d8000360000d88200e40001b0000744100760000f8000411480370000740001ec8401d80003a0000e8a200ec0001f00008a39006a0001080004421803d00006c0001d69
| _=>0
private def gUt:ℕ→ℕ
| 0=>0xc01e80003a0000ec0208000360000d02e00ec0001d00007e00fc0001b00006803007200010800047007a0000f80003c09803d00006c0001d804100005c0001805c01e80003a0000fc01f8000360000e00600e40002100008e00f40001f00008003007a0000d80003b007e0000c8000300b803b0000640001b803f00005c0001804c01d8000360000ec01f8000320000d01600ec0001b00007e00fc000190000700b007a0000e80003b007e0000c80003401803d00006c0001b804100005c0001801c01c80004200010c01e80003e0000f00600ec0001b00007600fc0001700006813007a0000e80003b007e0000d8000340b803d00006c0001f803f0000640001c00c01e8000360000ec01f8000320000c00e00f40001700006600fc000150000581300760000d800037007e0000c80003009803b0000740001d803f00006c0001a04c01e80003a0000fc01f8000320000e00600f4000190000760104000170000601300760000e800043007e0000c80003809803d00006c0001b80410000640001801c01e8000320000cc02080002e0000b00e00ec0001b00006e00fc000190000600300760000f800043007e0000d80003c01803d00005c00017803f0000540001400c01e8000320000dc02080002e0000c02e00ec0001d00007e00fc0001b0000681300760000e80003b007e0000c80003401803b00007c00021803f0000740001c04c01e8000360000ec02080002e0000d02600f40001900006e00fc000170000600b007a0000d80003b007e0000b80003409803d00007400021803f00006c0001c04c01e8000320000ec01f80002e0000c00600f40001b00007600fc0001b00006803007a0000d80003700820000c80003009803b00007400023803f00006c0002000c01d80003a00010c01f8000360000e02600f40001b00006e00fc000190000600700760000d80003f007e0000c80003409803d0000640001b804100005c0001601c01e8000360000ec0208000320000c02e00f4000170000660104000150000580300760000e80003b007e0000c80003409803d00006c0001d80410000640001804c01d80003a0000fc01f8000320000d02600f40001900006e01040001700005817007a0000d80003b007e0000c8000340b803b00007c00023803f00006c0001e00c01e80002e0000cc02080002a0000a02600ec0001900006e00fc0001700005803007a0000e80003b007e0000c80003409803d00006c0001d80410000640001a05c01e80003a0000fc01f8000320000e02600f40001d00007e00fc0001b0000701300760000d80003f007e0000c80003809803b0000740001f803f0000640001a00c01e8000360000dc0208000320000c02e00ec0001d00008600fc0001b00007813007a0000d80003700820000b8000300b803d00006400019804100005c0001605c01d80003a00011c01f8000360000f00600ec0001b00007600fc000170000600300760000d80003b007e0000c80003001803d0000740001d803f00006c0001a04c01d80003a00010c01f8000320000f00600f4000170000660104000150000500300760000e80003f007e0000c80003809803b00006c0001d803f0000640001804c01d8000320000ec01f80002e0000c00600f40001700006601040001500005813007a0000d80003b007e0000b80003401803d00006c0001b80410000640001800c01e8000320000cc01f80002a0000b02600f40001700006600fc0001500005803007a0000d80003f007e0000c80003409803b0000740001f803f00006c0001c04c01d8000360000dc01f80002e0000c00600f40001b00007e00fc0001900006803007a0000d80003b00820000b80003001803d00006c0001d80410000640001800c01e80003a0000fc01f8000320000d02600f40001b00006e01040001700006013007a0000d80003b00820000b80003009803d0000640001980410000540001604c01d80003a00010c01f8000320000e00600ec0001d00008600fc0001b00007003007a0000d80003b007e0000b80003009803d0000740001d803f00006c0001a00c01d80003a0000fc01f8000360000e00600f40001b00007600fc0001700006003007a0000c800033007e0000b80002c09803b00006c0001d803f0000640001a04c01e8000360000dc01f8000320000c00600ec0001b00007600fc0001700006803007a0000d80003b00820000c80003401803d00006400019804100005c0001604c01e8000320000dc01f80002e0000b02600f40001b00006e01040001700006003007a0000c80003700820000b80002c09803d0000640001980410000540001600c01e8000360000dc01f8000320000c02600ec0001d00007e00fc0001900007003007a0000c80003700820000b80002c01803d00006c0001d80410000640001a04c01d8000320000dc01f80002e0000c00600ec0001b00007e00fc0001900006803007a0000b800033007e0000a80002801803d00006400019804100005c0001600c01e8000360000dc01f80002e0000c02600f40001b00007600fc000190000600300760000d80003f007e0000c80003801803d00006c0001d803f0000640001804c01d80003a00010c01f8000360000f00600f40001900006e01040001700006013007a0000c800037007e0000b80003009803d00006c0001b803f00005c0001800c01e8000320000dc02080002e0000c00600f40001900006600fc0001500005803007a0000c800037007e0000b80002c01803d00006c0001d803f0000640001a04c01d8000360000ec01f8000320000d00600f40001900006600fc0001700005803007a0000d80003b007e0000c80003401803d0000640001b803f00005c0001800
| 1=>0xc01d80003e00011c01e80003a0000f02600e4000230000a600f4000210000981300720001180004b007a0000f80004409803900008c00027803d0000840002200c01d80004200011c01e80003e0001002600e40002100008600f40001d0000701300720001180004b007a0001080004001803900009400025803d0000840002200c01d80004200011c01e80003e0001000600dc0002500009600ec000230000880300760000f80003f007e0000d80003801803b00006c0001f803f0000640001c06c01d80003e00010c01e80003a0000f02600e40002300008e00f40001f00007813007a0000c80003700820000a80002c09803d0000640001980410000540001605c01d8000320000dc01f80002e0000c01600ec0001900007600fc0001700006803007a0000c800037007e0000b8000300b803b0000740001f803f00006c0001c02c01e8000320000cc01f80002e0000b01600ec0001b00006e00fc000170000600b00760000e800043007a0000d80003801803d00006c0001d804100006c0001a04c01e80002e0000bc01f80002a0000a02600f40001900006600fc000150000500300760000c80003b007e0000b80003009803d00006c0001b803f0000640001805c01d80003a0000ec01e8000320000d02600e40001f00009600f40001d00008013007600010800043007e0000f80003c09803900008400021803d0000740001e04c01d8000320000dc01f80002e0000b02600f40001b00006e00fc000190000680300720000f800047007a0000e80004001803900008400023803d0000740002000c01d80003a0000ec01e8000360000d02600ec0001d00007600f40001b0000680300720000e80003b007a0000d80003409803d0000740001d804100006c0001c05c01d80003a0000fc01e8000360000d00600e40001f00008e00f40001d00008013007600010800043007a0000f80003c09803b00007c0001f803d00006c0001a00c01c80003e0000fc01e8000360000e00600ec0002100008600f40001f00007803007600011800047007e0001080004409803d0000740001f80410000640001a05c01e80003a0000fc0208000320000e00e00f40001d00007e0104000190000680300760000f800047007e0000d80004001803d0000740001d803f0000640001a05c01e80003a0000fc01f8000360000e02e00f40001d00007601040001b00006803007a0000e80003f007e0000c80003403803b00007c0001f803d00006c0001c04c01c80004200011c01e80003a0000f00600e40002300008e00f40001f0000800300760000d800043007e0000c80003809803900008c00025803d0000840002200c01d80003a00010c01f8000320000e01600f40001900006e00fc0001700006007007a0000d80003700820000c80003401803d00005c00019803f0000540001602c01d80003e00010c01f8000360000f02600ec0001b00007600f4000190000681300760000f80003f007e0000d80003809803d00005c0001780410000540001400c01e8000360000ec01f8000360000d02600ec0002100008600f40001d0000781300760000d80003b007a0000c80003009803900008400021803d00007c0001e04c01c80003a0000fc01e8000360000d00600ec0001f00007e00f40001d00007003007a0000e80003f007e0000d80003803803d0000740001f80410000640001c00c01d80003a00011c01f8000360001002600f40001900007600fc000170000601300760000d800043007e0000c80003805803b00006c0001f803f0000640001a02c01e8000360000fc0208000320000d02600f40001d00007e00fc0001b00006813007a0000e80003f007e0000c80003401803b00007400023803f00006c0001e06c01c80003e00010c01e80003a0000e02600ec0001d00008600fc0001b0000781b00760000d80003b007e0000c8000340d803d0000740001d803f00006c0001a01c01e8000360000ec01f8000320000d00e00f40001900006600fc0001700005807007a0000c800037007e0000b80002c03803d00006c0001d804100006c0001a05c01d80004200010c01f80003a0000f02600ec0001d00007600fc0001b00006803007200010800043007a0000e80003c01803d0000640001b804100005c0001801c01e80002e0000bc02080002a0000a02600f40001700006600fc0001500005013007a0000c800033007e0000b80002c0b803900007c00021803d0000740001e04c01d80003a0000fc01e8000360000d02600e40001f00007e00f40001d0000701300720000e80003f007a0000d80003409803b00007c00023803f0000740002000c01e8000360000fc01f8000320000d01600ec0001d00008600fc000190000780b007a0000e80003f007e0000c80003805803b00007400021803f00006c0001e02c01d80003e00010c01f80003a0000f02600f40001b00007600fc000190000600b007a0000d800037007e0000b80003003803d00006c0001b803f00005c0001802c01e80002e0000cc02080002a0000b02e00ec0001900006600fc000170000580300760000d80003b007e0000b80003009803b00006c0001b803f00005c0001804c01c80003e0000fc01e80003a0000e00600ec0001d00007e00f40001b0000700300760000f80003f007e0000e80003809803b00008400021803d0000740001e00c01e80003a0000fc01f8000360000d00600ec0001b00008600fc0001900007003007a0000d80003b007e0000c80003405803d00006c0001d804100005c0001a00c01e8000360000fc01f8000320000e02600ec0001d00008600fc0001900007813007a0000c800037007e0000b80002c05803900008400023803d00007c0001e00
| 2=>0x3007a0000d800037007e0000b8000300b803d0000740001d80410000640001a05c01e8000320000dc01f80002e0000b02e00f40001b00007600fc000170000680b00760000d80003b007e0000b80003405803d0000740001f80410000640001a01c01e80003a00010c01f8000320000e00600f40001d00007e00fc0001900007017007a0000e800043007e0000d80003801803d0000740001f803f00006c0001a05c01d80003e00011c01f8000360000f02600ec0001f00008e00fc0001d00007803007a0000c80003b00820000b80003001803d00006c0001f80410000640001c04c01e8000360000fc0208000320000d00600f40001d00007e00fc000190000701b00760000e800047007e0000d80003c09803d00006c0001d803f00005c0001805c01d80003a00010c01f8000320000f03600ec0001f00008600fc0001b00007013007a0000e80003f007e0000c8000340b803d0000640001980410000540001601c01e8000320000cc01f80002a0000b00e00ec0001d00008600f40001b0000701300720001080004b007a0000e80004409803b00007c0001f803d00006c0001c00c01d80003a0000ec01f8000360000e00600ec0001d00007e00fc0001b0000701b00760000e800043007a0000d80003c01803900008400027803d00007c0002204c01c80004600013c01e80003e0001202600e40001f00007e00f40001b0000701300760001180004b007e0001080004409803900008c00023803d00007c0002004c01c80004200010c01d80003e0000f00600e40001f00008600f40001d00007803007200011800047007a0001080004001803d00006c0001d80410000640001801
| _=>0
def Xa(x:ℕ):gwS:=
 .pay (((gUs ((x >>> 46)%8) >>> (69*((x >>> 38)%256)))%590295810358705651712) +
  ((x%32768) <<< 15)+(((x >>> 15)%32768) <<< 37)+(((x >>> 30)%256) <<< 59))
def Xb(x:ℕ):gwS:=
 .pay (((gUt ((x >>> 83)%4) >>> (129*((x >>> 76)%128)))%680564733841876926926749214863536422912) +
  ((x%32768) <<< 15)+(((x >>> 15)%32768) <<< 37)+(((x >>> 30)%256) <<< 59) +
  (((x >>> 38)%32768) <<< 75)+(((x >>> 53)%32768) <<< 97)+(((x >>> 68)%256) <<< 119))
def Xc:gwS:= .skip
def Yh(l r:gwS):gwS:= .fork false l r
def Yv(l r:gwS):gwS:= .fork true l r
def Xd(x:ℕ):gwS:=Yv (Xa x) (Xa (x >>> 49))
def Xe(x:ℕ):gwS:=Yh (Xa x) (Xa (x >>> 49))
def Xj(x:ℕ):gwS:=Yh (Xb x) (Xb (x >>> 85))
def Xn(x:ℕ):gwS:=Yv (Xa x) (Xb (x >>> 49))
def Xp(x:ℕ):gwS:=Yv Xc (Xa x)
def Xt(x:ℕ):gwS:=Yh (Xb x) Xc
def Xu(x:ℕ):gwS:=Yh Xc (Xa x)
def Xv(x:ℕ):gwS:=Yh (Xa x) Xc
def XA(x:ℕ):gwS:=Yv (Xb x) (Xb (x >>> 85))
def XD(x:ℕ):gwS:=Yh (Xa x) (Xb (x >>> 49))
def XF(x:ℕ):gwS:=Yv (Xa x) Xc
def XDa(x:ℕ):gwS:=Yh Xc (Xb x)
def XUa(x:ℕ):gwS:=Yv Xc (Xb x)
def Xdb:gwS:=Yh Xc Xc
def Xib(x:ℕ):gwS:=Yv (Xb x) (Xa (x >>> 85))
def Xjb(x:ℕ):gwS:=Yv (Xb x) Xc
def XJc(x:ℕ):gwS:=Yh (Xb x) (Xa (x >>> 85))
def Xkd:gwS:=Yv Xc Xc
def Xf(x:ℕ):gwS:=Yh (Xd x) (Xa (x >>> 98))
def Xg(x:ℕ):gwS:=Yv (Xe x) (Xa (x >>> 98))
def Xi(x:ℕ):gwS:=Yh (Xd x) (Xd (x >>> 98))
def Xk(x:ℕ):gwS:=Yv (Xa x) (Xe (x >>> 49))
def Xl(x:ℕ):gwS:=Yv (Xe x) (Xe (x >>> 98))
def Xm(x:ℕ):gwS:=Yh (Xa x) (Xd (x >>> 49))
def Xq(x:ℕ):gwS:=Yh Xc (Xd x)
def Xr(x:ℕ):gwS:=Yh Xc (Xp x)
def Xx(x:ℕ):gwS:=Yv (Xj x) (Xb (x >>> 170))
def XG(x:ℕ):gwS:=Yh (Xe x) (Xa (x >>> 98))
def XJ(x:ℕ):gwS:=Yv (Xe x) (Xb (x >>> 98))
def XR(x:ℕ):gwS:=Yv (XD x) (Xb (x >>> 134))
def XW:gwS:=Yh Xc Xkd
def XZ(x:ℕ):gwS:=Yh Xkd (Xa x)
def Xba(x:ℕ):gwS:=Yh (Xn x) (Xb (x >>> 134))
def Xca(x:ℕ):gwS:=Yh (Xp x) (Xp (x >>> 49))
def Xea(x:ℕ):gwS:=Yh (Xp x) (Xd (x >>> 49))
def Xha(x:ℕ):gwS:=Yh (Xa x) (Xn (x >>> 49))
def Xia(x:ℕ):gwS:=Yh (Xp x) (Xa (x >>> 49))
def Xka(x:ℕ):gwS:=Yh (Xa x) (Xe (x >>> 49))
def Xla(x:ℕ):gwS:=Yh (Xa x) (XA (x >>> 49))
def Xpa:gwS:=Yh Xkd Xkd
def Xsa(x:ℕ):gwS:=Yh (Xv x) Xc
def Xta(x:ℕ):gwS:=Yh (Xa x) (Xv (x >>> 49))
def Xua(x:ℕ):gwS:=Yv (Xu x) (Xa (x >>> 49))
def Xva(x:ℕ):gwS:=Yh (Xu x) (Xa (x >>> 49))
def Xwa(x:ℕ):gwS:=Yv Xc (Xe x)
def Xxa(x:ℕ):gwS:=Yh (Xd x) Xc
def XAa(x:ℕ):gwS:=Yv Xc (Xu x)
def XHa(x:ℕ):gwS:=Yv (Xa x) (Xv (x >>> 49))
def XKa(x:ℕ):gwS:=Yh (Xn x) (Xn (x >>> 134))
def XNa(x:ℕ):gwS:=Yh (XA x) (Xb (x >>> 170))
def XOa(x:ℕ):gwS:=Yv (Xa x) (XD (x >>> 49))
def XQa(x:ℕ):gwS:=Yh (Xd x) (Xn (x >>> 98))
def XRa(x:ℕ):gwS:=Yh Xc (Xu x)
def XWa(x:ℕ):gwS:=Yh (Xn x) (XA (x >>> 134))
def XXa(x:ℕ):gwS:=Yh (Xa x) (XF (x >>> 49))
def XYa(x:ℕ):gwS:=Yh (Xe x) (Xe (x >>> 98))
def Xcb(x:ℕ):gwS:=Yh (XF x) Xc
def Xlb(x:ℕ):gwS:=Yv (Xv x) (Xv (x >>> 49))
def Xnb(x:ℕ):gwS:=Yv (Xe x) Xc
def Xpb(x:ℕ):gwS:=Yv (Xt x) Xc
def Xsb(x:ℕ):gwS:=Yh (Xn x) (Xa (x >>> 134))
def Xtb(x:ℕ):gwS:=Yv (Xd x) (Xa (x >>> 98))
def Xvb(x:ℕ):gwS:=Yh Xc (Xn x)
def Xwb(x:ℕ):gwS:=Yv (Xe x) (Xj (x >>> 98))
def Xzb(x:ℕ):gwS:=Yv (Xu x) Xc
def XHb(x:ℕ):gwS:=Yv (Xv x) Xc
def XKb(x:ℕ):gwS:=Yv (Xv x) (Xa (x >>> 49))
def XMb(x:ℕ):gwS:=Yh (Xb x) (XA (x >>> 85))
def XRb(x:ℕ):gwS:=Yv (XD x) (XD (x >>> 134))
def XTb(x:ℕ):gwS:=Yh (XD x) Xc
def XWb(x:ℕ):gwS:=Yv (Xe x) (XD (x >>> 98))
def Xdc(x:ℕ):gwS:=Yv (Xv x) (Xb (x >>> 49))
def Xic(x:ℕ):gwS:=Yv (Xa x) (Xu (x >>> 49))
def Xnc(x:ℕ):gwS:=Yv (Xa x) (Xj (x >>> 49))
def Xoc(x:ℕ):gwS:=Yv Xc (Xv x)
def Xqc(x:ℕ):gwS:=Yh (XD x) (Xb (x >>> 134))
def XGc(x:ℕ):gwS:=Yv (Xj x) (Xt (x >>> 170))
def XTc(x:ℕ):gwS:=Yh (XA x) Xc
def XUc(x:ℕ):gwS:=Yh (Xd x) (Xb (x >>> 98))
def XYc(x:ℕ):gwS:=Yh (Xa x) (XD (x >>> 49))
def Xcd(x:ℕ):gwS:=Yv (Xu x) (Xe (x >>> 49))
def Xfd(x:ℕ):gwS:=Yv (Xu x) (Xu (x >>> 49))
def Xmd(x:ℕ):gwS:=Yv (XDa x) (Xb (x >>> 85))
def Xh(x:ℕ):gwS:=Yv (Xi x) (Xe (x >>> 196))
def Xo(x:ℕ):gwS:=Yv (Xf x) (Xa (x >>> 147))
def Xs(x:ℕ):gwS:=Yv (Xi x) (Xa (x >>> 196))
def Xw(x:ℕ):gwS:=Yv (Xa x) (Xf (x >>> 49))
def Xy(x:ℕ):gwS:=Yh (Xa x) (Xlb (x >>> 49))
def Xz(x:ℕ):gwS:=Yv (Xm x) (Xe (x >>> 147))
def XC(x:ℕ):gwS:=Yv (Xa x) (Xi (x >>> 49))
def XE(x:ℕ):gwS:=Yh (Xg x) (Xd (x >>> 147))
def XH(x:ℕ):gwS:=Yh (Xa x) (Xk (x >>> 49))
def XI(x:ℕ):gwS:=Yv (Xm x) (Xa (x >>> 147))
def XK(x:ℕ):gwS:=Yh (Xg x) (Xg (x >>> 147))
def XL(x:ℕ):gwS:=Yh (Xf x) (Xa (x >>> 147))
def XM(x:ℕ):gwS:=Yv (Xia x) (Xa (x >>> 98))
def XO(x:ℕ):gwS:=Yh Xc (XAa x)
def XP(x:ℕ):gwS:=Yh (Xlb x) Xc
def XQ(x:ℕ):gwS:=Yh (Xd x) (Xg (x >>> 98))
def XS(x:ℕ):gwS:=Yh (Xg x) (Xa (x >>> 147))
def XT(x:ℕ):gwS:=Yv Xc (Xr x)
def XU(x:ℕ):gwS:=Yh (Xb x) (Xx (x >>> 85))
def XV(x:ℕ):gwS:=Yv (Xi x) (Xi (x >>> 196))
def XY(x:ℕ):gwS:=Yh (Xk x) (Xd (x >>> 147))
def Xaa(x:ℕ):gwS:=Yv (Xf x) (Xe (x >>> 147))
def Xda(x:ℕ):gwS:=Yv (Xa x) (Xm (x >>> 49))
def Xfa(x:ℕ):gwS:=Yh (Xd x) (Xk (x >>> 98))
def Xga(x:ℕ):gwS:=Yv (Xr x) (Xa (x >>> 49))
def Xma(x:ℕ):gwS:=Yh (Xk x) (Xk (x >>> 147))
def Xna(x:ℕ):gwS:=Yh (Xic x) (Xd (x >>> 98))
def Xoa(x:ℕ):gwS:=Yh (Xa x) (Xg (x >>> 49))
def Xqa(x:ℕ):gwS:=Yh (XAa x) (Xd (x >>> 49))
def Xra(x:ℕ):gwS:=Yv Xc (Xia x)
def Xza(x:ℕ):gwS:=Yv (Xba x) (Xb (x >>> 219))
def XBa(x:ℕ):gwS:=Yv (Xea x) (Xa (x >>> 147))
def XCa(x:ℕ):gwS:=Yh (Xi x) (Xi (x >>> 196))
def XEa(x:ℕ):gwS:=Yv (Xca x) (Xa (x >>> 98))
def XFa(x:ℕ):gwS:=Yh (Xua x) (Xa (x >>> 98))
def XGa(x:ℕ):gwS:=Yh Xc (Xua x)
def XIa(x:ℕ):gwS:=Yv (Xi x) (Xm (x >>> 196))
def XJa(x:ℕ):gwS:=Yh (Xa x) (Xl (x >>> 49))
def XLa(x:ℕ):gwS:=Yv (Xf x) (Xf (x >>> 147))
def XMa(x:ℕ):gwS:=Yv (Xe x) (Xm (x >>> 98))
def XPa(x:ℕ):gwS:=Yh (Xa x) (XR (x >>> 49))
def XSa(x:ℕ):gwS:=Yh (Xic x) (Xa (x >>> 98))
def XZa(x:ℕ):gwS:=Yh (Xd x) (Xl (x >>> 98))
def Xbb(x:ℕ):gwS:=Yh (Xa x) (Xoc (x >>> 49))
def Xeb(x:ℕ):gwS:=Yv Xc (Xca x)
def Xfb(x:ℕ):gwS:=Yv (Xi x) (Xta (x >>> 196))
def Xhb(x:ℕ):gwS:=Yh (XAa x) (Xp (x >>> 49))
def Xkb(x:ℕ):gwS:=Yv (Xe x) (Xf (x >>> 98))
def Xmb(x:ℕ):gwS:=Yv (Xia x) (Xe (x >>> 98))
def Xob(x:ℕ):gwS:=Yh (Xua x) (Xd (x >>> 98))
def Xqb(x:ℕ):gwS:=Yv (XMb x) (Xb (x >>> 255))
def Xxb(x:ℕ):gwS:=Yv (Xf x) (Xi (x >>> 147))
def XBb(x:ℕ):gwS:=Yh (Xia x) (Xa (x >>> 98))
def XCb(x:ℕ):gwS:=Yv Xc (Xva x)
def XEb(x:ℕ):gwS:=Yv (Xa x) (Xva (x >>> 49))
def XFb(x:ℕ):gwS:=Yh (Xl x) (Xd (x >>> 196))
def XIb(x:ℕ):gwS:=Yv (Xa x) (Xq (x >>> 49))
def XJb(x:ℕ):gwS:=Yv (Xm x) (Xm (x >>> 147))
def XNb(x:ℕ):gwS:=Yh (Xb x) (XR (x >>> 85))
def XOb(x:ℕ):gwS:=Yv (Xha x) (Xb (x >>> 183))
def XPb(x:ℕ):gwS:=Yv (Xe x) (Xi (x >>> 98))
def XSb(x:ℕ):gwS:=Yv (XNa x) (Xb (x >>> 255))
def XVb(x:ℕ):gwS:=Yh (Xfd x) (Xd (x >>> 98))
def XXb(x:ℕ):gwS:=Yh (XA x) (Xx (x >>> 170))
def XZb(x:ℕ):gwS:=Yh (Xi x) (Xa (x >>> 196))
def Xac(x:ℕ):gwS:=Yv (Xsa x) (Xsa (x >>> 49))
def Xbc(x:ℕ):gwS:=Yh (Xd x) (XHa (x >>> 98))
def Xec(x:ℕ):gwS:=Yh (XR x) (Xb (x >>> 219))
def Xhc(x:ℕ):gwS:=Yh (Xi x) (Xd (x >>> 196))
def Xlc(x:ℕ):gwS:=Yv (Xia x) (Xf (x >>> 98))
def Xrc(x:ℕ):gwS:=Yh (Xf x) (Xcb (x >>> 147))
def Xuc(x:ℕ):gwS:=Yh (Xk x) (Xa (x >>> 147))
def Xzc(x:ℕ):gwS:=Yv Xc (Xf x)
def XAc(x:ℕ):gwS:=Yh (Xf x) (Xv (x >>> 147))
def XBc(x:ℕ):gwS:=Yv (Xa x) (XG (x >>> 49))
def XCc(x:ℕ):gwS:=Yv (Xf x) (Xb (x >>> 147))
def XDc(x:ℕ):gwS:=Yv Xc (Xea x)
def XHc(x:ℕ):gwS:=Yv (Xr x) (Xe (x >>> 49))
def XKc(x:ℕ):gwS:=Yh (Xq x) (Xf (x >>> 98))
def XMc(x:ℕ):gwS:=Yv (Xv x) (Xta (x >>> 49))
def XOc(x:ℕ):gwS:=Yh Xc (Xcd x)
def XQc(x:ℕ):gwS:=Yv (Xi x) (Xf (x >>> 196))
def XVc(x:ℕ):gwS:=Yh (Xi x) (Xf (x >>> 196))
def XWc:gwS:=Yv Xc Xpa
def XZc(x:ℕ):gwS:=Yh (Xl x) (Xl (x >>> 196))
def Xed(x:ℕ):gwS:=Yh Xc (Xwa x)
def Xgd(x:ℕ):gwS:=Yh (Xmd x) (Xb (x >>> 170))
def Xid(x:ℕ):gwS:=Yh (Xfd x) (Xa (x >>> 98))
def Xjd(x:ℕ):gwS:=Yh (XAa x) (Xa (x >>> 49))
def Xld(x:ℕ):gwS:=Yh (Xcd x) (Xd (x >>> 147))
def Xnd(x:ℕ):gwS:=Yv (Xu x) (Xq (x >>> 49))
def Xod(x:ℕ):gwS:=Yh Xc (Xr x)
def XB(x:ℕ):gwS:=Yh (Xo x) (Xa (x >>> 196))
def XN(x:ℕ):gwS:=Yh (Xw x) (Xd (x >>> 196))
def XX(x:ℕ):gwS:=Yh Xc (XT x)
def Xja(x:ℕ):gwS:=Yh (Xo x) (Xd (x >>> 196))
def Xya(x:ℕ):gwS:=Yh (XM x) (Xa (x >>> 147))
def XTa(x:ℕ):gwS:=Yh (Xs x) (Xs (x >>> 245))
def XVa(x:ℕ):gwS:=Yv Xc (Xjd x)
def Xab(x:ℕ):gwS:=Yv (XS x) (Xa (x >>> 196))
def Xgb(x:ℕ):gwS:=Yv (Xa x) (XL (x >>> 49))
def Xrb(x:ℕ):gwS:=Yv (XE x) (Xa (x >>> 245))
def Xub(x:ℕ):gwS:=Yh (Xra x) (Xd (x >>> 98))
def Xyb(x:ℕ):gwS:=Yh (Xga x) (Xd (x >>> 98))
def XAb(x:ℕ):gwS:=Yv (XK x) (Xa (x >>> 294))
def XDb(x:ℕ):gwS:=Yh (XT x) (Xp (x >>> 49))
def XLb(x:ℕ):gwS:=Yh (Xw x) (Xa (x >>> 196))
def XQb(x:ℕ):gwS:=Yv (Xy x) (Xy (x >>> 147))
def XUb(x:ℕ):gwS:=Yv (XE x) (Xta (x >>> 245))
def XYb(x:ℕ):gwS:=Yh (XLa x) (Xa (x >>> 294))
def Xfc(x:ℕ):gwS:=Yh (Xo x) (Xg (x >>> 196))
def Xgc(x:ℕ):gwS:=Yv (Xob x) (Xa (x >>> 196))
def Xjc(x:ℕ):gwS:=Yv Xc (Xhb x)
def Xmc(x:ℕ):gwS:=Yh (Xra x) (Xa (x >>> 98))
def Xpc(x:ℕ):gwS:=Yv (Xob x) (Xe (x >>> 196))
def Xsc(x:ℕ):gwS:=Yh (XLa x) (Xd (x >>> 294))
def Xtc(x:ℕ):gwS:=Yh Xc (Xra x)
def Xvc(x:ℕ):gwS:=Yv Xc (Xed x)
def Xwc(x:ℕ):gwS:=Yv Xc (Xod x)
def Xxc(x:ℕ):gwS:=Yv Xc (XO x)
def XFc(x:ℕ):gwS:=Yv (XFa x) (Xa (x >>> 147))
def XLc(x:ℕ):gwS:=Yv (Xld x) (Xe (x >>> 245))
def XNc(x:ℕ):gwS:=Yv (Xi x) (XK (x >>> 196))
def XPc(x:ℕ):gwS:=Yv (Xi x) (Xrc (x >>> 196))
def XSc(x:ℕ):gwS:=Yh (Xga x) (XM (x >>> 98))
def Xad(x:ℕ):gwS:=Yh (Xnd x) (Xd (x >>> 147))
def Xhd(x:ℕ):gwS:=Yv (Xgd x) (Xb (x >>> 255))
def Xqd(x:ℕ):gwS:=Yv (XSa x) (Xva (x >>> 147))
def Xtd(x:ℕ):gwS:=Yv (XBb x) (Xa (x >>> 147))
def Xud(x:ℕ):gwS:=Yv (Xid x) (Xu (x >>> 147))
def Xcc(x:ℕ):gwS:=Yh (XFc x) (Xa (x >>> 196))
def Xkc(x:ℕ):gwS:=Yv (XB x) (Xf (x >>> 245))
def Xyc(x:ℕ):gwS:=Yv (XB x) (Xa (x >>> 245))
def XEc(x:ℕ):gwS:=Yh (Xtd x) (Xa (x >>> 196))
def XIc(x:ℕ):gwS:=Yh (Xhd x) (Xb (x >>> 340))
def Xdd(x:ℕ):gwS:=Yh (Xqd x) (Xa (x >>> 245))
def Xpd(x:ℕ):gwS:=Yv (Xya x) (Xa (x >>> 196))
def Xsd(x:ℕ):gwS:=Yh (Xud x) (Xa (x >>> 196))
def XGb(x:ℕ):gwS:=Yh (Xyc x) (Xa (x >>> 294))
def Xbd(x:ℕ):gwS:=Yh (Xpd x) (Xa (x >>> 245))
def Xrd(x:ℕ):gwS:=Yv (Xdd x) (Xsd (x >>> 294))
def XRc(x:ℕ):gwS:=Yh (Xrd x) (Xa (x >>> 539))
def XXc(x:ℕ):gwS:=Yv (Xbd x) (Xa (x >>> 294))
end aaa.aeP.gyF
end
end
