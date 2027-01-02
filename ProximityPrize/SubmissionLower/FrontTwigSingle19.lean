import ProximityPrize.SubmissionLower.ClaimBasis19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 58000000
set_option maxRecDepth 48000
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
def hP4(j g:ℕ):=200*j+1500*g
structure giY(j g:ℕ) (t:ℚ):Prop extends Frugal19 j g t where
 start:(gjc 200 1500 j g:ℚ)<t
 top:t≤((giF*dLT j g:ℕ):ℚ)
def h3n(j g:ℕ):Prop:=
 3≤g∧g≤3*j∧187475410<dLX 540 235 j g 0 0 0 ∧
 hP4 j g<dLT j g
instance:Decidable (h3n j g):=by unfold h3n;infer_instance
theorem giY.valid(h:giY j g t):h3n j g:=by
 have hb:=h.us
 have hu:=h.ux
 refine⟨hb,hu,?_,?_⟩
 · have ha:=h.toFrugal19.gT0 (E:=⟨j,g,j,g⟩) ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
   exact lt_of_not_ge fun hn=>ha ⟨show 0<j by omega,show 0<g by omega,Or.inr hn⟩
 have hm:=Nat.cast_lt (α:=ℚ) |>.mp (h.start.trans_le h.top)
 exact lt_of_not_ge fun hn=>(not_le_of_gt hm) (Nat.mul_le_mul_left _ hn)
theorem giY.h3x(h:giY j g t):j≤61:=by
 have ht:=h.valid.2.2.2
 unfold hP4 at ht
 by_cases he:g≤24
 · unfold dLT at ht
   dsimp only at ht
   split_ifs at ht<;>omega
 exact(dLT.high ht (by omega)).1.trans (by decide)
structure gjC(D H:Finset α) (b u:α→ℕ) (m:α→ℚ) (see:α→Bool):Prop where
 prev:D.Nonempty
 h4G: ∑i∈D,b i≤322
 h4H: ∑i∈D,u i≤142
 defect: ∑i∈D,(u i-b i)≤81
 leading:∀i∈D,giY (b i) (u i) (m i)
 high:∀i∈D,25≤u i→see i=true∧H.Nonempty ∧
   (D.card=1→((giF*(200*b i+1500*u i+7000):ℕ):ℚ)≤ m i)
 bio:(∑i∈D,m i)≤((giF*gjk (∑i∈D,b i) (∑i∈D,u i)
  (∑i∈D,(u i-b i)):ℕ):ℚ)
 edge:H.Nonempty→(∑i∈D,b i)≤313∧(∑i∈D,u i)≤117
namespace gjC
theorem aNg(p:gjC D H b u m see)(D₀:Finset α)(h:D₀⊆D)
  (hu: ∑i∈D₀,u i≤13):
  ∑i∈D₀,m i≤((giF*g6H (∑i∈D₀,b i) (∑i∈D₀,u i):ℕ):ℚ):=by
 apply g6H.bound _ hu
 intro i hi
 have ha:=p.leading i (h hi)
 exact⟨ha.us,ha.ux,ha.h3x.trans (by decide),ha.extent.2.2.2,ha.start,ha.top⟩
theorem h3o{s v f R:ℕ}(h:gWB j g s v f R wide (decide (25≤g)))
  (ht:25≤g→seen=true):gWB j g s v f R wide seen:=by
 rcases h with h|⟨hn,h⟩
 · exact Or.inl h
 exact Or.inr ⟨ht (of_decide_eq_true hn),h⟩
def point(b u:ℕ):giA:=⟨b,u,b,u⟩
theorem h4F(b u:ℕ):(point b u).has b u:=⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
end gjC
end aaa.aeP
end
end
section
namespace aaa.aeP.gjC
/-- Rebuild a tariff from its speeds, two endpoint slopes and pivot.
The pivot determines the intercept and gradient by integer ceiling division. -/
def h3F(B U b u p y z:ℕ):gUx:=
 let s:=z%8192
 let v:=(z >>> 13)%128
 let f:=if (z >>> 20)%4=0 then 13929428529
  else if (z >>> 20)%4=1 then 7766500000 else 4364375538
 let r:=(z >>> 22)%2
 let m:=(z >>> 23)%y
 let n:=(z >>> (23+p))%y
 let J:=(z >>> (23+2*p))%68719476736
 let k:=fun x t:ℕ=>v*(120*v*(u*x+b*t)+(12*s-220*v)*u*t)
 let A:=118023*k 144503 63003*max (2890060*v) (63003*s)
 let D:=f*f*6*s*v
 let q:=2*J*D
 let xx:=4320*(1+r)
 let yy:=xx+(3-2*r)*k B U*f
 ⟨s,v,f,118023,m,n,J,(J*J*D+A*yy+q-1)/q,(A*xx*1000000000000+q-1)/q⟩
end aaa.aeP.gjC
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
namespace gjC
def h3A(dQN:List gjB)(j g:ℕ)(t:ℚ)(wide seen:Bool):Prop:=
 ∃A∈dQN, ∃μ e:ℚ,A.accept j g t e (25≤g) ∧
  μ≤(A.C:ℚ)*giF+A.tax*e∧gjr wide seen j g j g 0 0 t μ
def h5l(A:gjB)(j g:ℕ):gUy:=
 ⟨⟨A.C+A.tax*A.Q j g,0,0,0,0⟩,A.tax,0,0⟩
def flat(n:ℕ):gwX:=⟨n,0,0,0,0⟩
structure h3z where
 idx:ℕ
 top:ℕ
 p:gUx
def h3z.pass(r:h3z)(dQN:List gjB)(j g a:ℕ):Prop:=
 let A:=dQN.getD r.idx ⟨0,0,0,0,0,0,0,0,false⟩
 let p:=r.p
 let see:=decide (25≤g)
 r.idx<dQN.length∧A.r≤j∧A.w≤g∧(r.top:ℤ)≤A.Q j g∧A.Q j g≤(A.E:ℤ)+a ∧
  A.η+A.Q j g≤55239+20*(j:ℤ)+1400*(g:ℤ) ∧
  A.β+A.Q j g≤264939-3051*(335-(j:ℤ)) ∧
  (A.asW=true→25≤g) ∧
  gWB j g p.s p.v p.f p.rate false see ∧
  gWB j g p.s p.v p.f p.rate true see ∧
  (h5l A j g).gUB (point j g) (point j g) p (flat a) (flat r.top)
variable{dQN:List gjB}{r:h3z}{a c:ℕ}
instance:Decidable (r.pass dQN j g a):=by unfold h3z.pass;dsimp only;infer_instance
theorem h3z.sound(h:r.pass dQN j g a)(hj:0<j)
  (hs:25≤g→seen=true)(h₁:((giF*a:ℕ):ℚ)≤t)
  (h₂:t≤((giF*r.top:ℕ):ℚ)):h3A dQN j g t wide seen:=by
 obtain⟨hi,hj₁,hg₁,hq,hqa,hη,hβ,hn,hf,ht,hg⟩:=h
 let A:=dQN.getD r.idx ⟨0,0,0,0,0,0,0,0,false⟩
 have hA:A∈dQN:=by
  unfold A
  rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi
 have hT:gWB j g r.p.s r.p.v r.p.f r.p.rate wide (decide (25≤g)):=by
  cases wide
  · exact hf
  exact ht
 have hlo:((flat a).eval j g j g:ℚ)≤t:=by simpa[flat,gwX.eval] using h₁
 have hhi:t≤((flat r.top).eval j g j g:ℚ):=by simpa[flat,gwX.eval] using h₂
 obtain⟨μ,hμ,hw⟩:=gUy.gUB.sound (r:=0) (w:=0) hg (h4F _ _) (h4F _ _)
  hj le_rfl le_rfl hlo hhi (h3o hT hs)
 refine⟨A,hA,μ,(A.Q j g:ℚ)*giF-t,⟨hj₁,hg₁,by linarith,hη,hβ,?_,?_,hn⟩,?_,hw⟩
 · have h₃:(r.top:ℚ)≤(A.Q j g:ℚ):=by exact_mod_cast hq
   push_cast at h₂
   linarith only[h₂,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg giF:(0:ℚ)≤_)]
 · have h₃:(A.Q j g:ℚ)≤A.E+(a:ℚ):=by exact_mod_cast hqa
   push_cast at h₁ ⊢
   linarith only[h₁,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg giF:(0:ℚ)≤_)]
 · dsimp only[h5l,gwX.eval,A] at hμ ⊢
   push_cast at hμ
   linarith only[hμ]
def h3E(dQN:List gjB)(j g c:ℕ):ℕ→ List h3z→Bool
 | _,[]=>false
 | a,r :: rs=>decide (r.pass dQN j g a) && if rs.isEmpty then decide (c≤r.top)
  else h3E dQN j g c r.top rs
theorem h3D{rs:List h3z}(h:h3E dQN j g c a rs=true)(hj:0<j)
  (hs:25≤g→seen=true)(h₁:((giF*a:ℕ):ℚ)≤t)
  (h₂:t≤((giF*c:ℕ):ℚ)):h3A dQN j g t wide seen:=by
 induction rs generalizing a with
 | nil=>simp[h3E] at h
 | cons e es ih=>
  rw[h3E,Bool.and_eq_true] at h
  by_cases he:t≤((giF*e.top:ℕ):ℚ)
  · exact h3z.sound (of_decide_eq_true h.1) hj hs h₁ he
  have hn:=h.2
  split at hn
  · have hv:c≤e.top:=of_decide_eq_true hn
    exact False.elim (he (h₂.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ hv))))
  exact ih hn (le_of_not_ge he)
end gjC
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
namespace gjC
variable{dQN:List gjB}{xs:List h3z}{xs₀:List (List h3z)}
def floor(j g:ℕ):=hP4 j g+if 25≤g then 7000 else 0
def limit(j g:ℕ):=min (dLT j g) (gjk j g (g-j))
def cell(dQN:List gjB)(j g:ℕ)(xs:List h3z):Bool:=
 if h3n j g then h3E dQN j g (limit j g) (floor j g) xs else true
def Cells(dQN:List gjB)(j g:ℕ):Prop:=
 ∀{t:ℚ} {wide seen:Bool},giY j g t →
  (25≤g→seen=true) →
  ((giF*floor j g:ℕ):ℚ)≤t →
  t≤((giF*gjk j g (g-j):ℕ):ℚ) →
  h3A dQN j g t wide seen
theorem h3C(h:cell dQN j g xs=true):Cells dQN j g:=by
 intro t wide seen hp hs h₁ h₂
 rw[cell,if_pos hp.valid] at h
 have hj:=hp.us
 have hg:=hp.ux
 apply h3D h (by omega) hs h₁
 unfold limit
 rcases le_total (dLT j g) (gjk j g (g-j)) with h|h
 · rw[min_eq_left h]
   exact hp.top
 rw[min_eq_right h]
 exact h₂
def dLS(dQN:List gjB)(g:ℕ):ℕ→ List (List h3z)→Bool
 | j,[]=>decide (61<j)
 | j,x::xs=>cell dQN j g x && dLS dQN g (j+1) xs
def Row(dQN:List gjB)(g:ℕ):= ∀j,j≤61→1≤j→ Cells dQN j g
theorem h3B(h:dLS dQN g i xs₀=true):
  ∀j,j≤61→i≤j→ Cells dQN j g:=by
 induction xs₀ generalizing i with
 | nil=>
  simp only[dLS,decide_eq_true_eq] at h
  intro j h₀ h₁
  omega
 | cons x xs ih=>
  rw[dLS,Bool.and_eq_true] at h
  intro j h₀ h₁
  rcases h₁.eq_or_lt with rfl|hlt
  · exact h3C h.1
  exact ih h.2 j h₀ hlt
theorem one(p:gjC D H b u m see)(h:D.card=1)(wide:Bool)
  (cert:∀g,3≤g→ g≤37→Row dQN g):
  ∃A∈dQN,A.covers wide D H b u m see:=by
 obtain⟨r,rfl⟩:=card_eq_one.mp h
 have st:=p.leading r (mem_singleton_self _)
 have he:=p.high r (mem_singleton_self _)
 have hh:=st.us
 have ht:=st.ux
 have h₁:((giF*floor (b r) (u r):ℕ):ℚ)≤ m r:=by
  unfold floor
  by_cases hu:25≤u r
  · rw[if_pos hu]
    exact(he hu).2.2 h
  rw[if_neg hu,Nat.add_zero]
  exact st.start.le
 have h₂:=p.bio
 simp only[sum_singleton] at h₂
 obtain⟨A,ha,μ,e,hc,hμ,hf⟩:=
  cert (u r) hh st.extent.2.2.2 (b r) st.h3x (by omega)
   (wide:=wide) (seen:=see r) st (fun h=>(he h).1) h₁ h₂
 refine⟨A,ha,fun _=>μ,e,?_⟩
 simp only[sum_singleton,mem_singleton,forall_eq]
 exact⟨⟨hc.small,hc.few,hc.first,hc.second,hc.arP,hc.aLs,hc.top,
  fun hh=>(he (hc.gate hh)).2.1⟩,hμ,hf⟩
end gjC
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aaq
open aeP
variable{h k c z d f n m μ t:ℕ}
/-- For an integral order other than one, the first possible value is two. -/
private theorem gXC{A B C D T:ℚ}
  (hc:0≤C)(hd:0<D)(ht:0≤T)
  (slope:A*D≤(C+4*D)*T)
  (drop:A*(C+2*D)≤2*T*(C+2*D)+B*D)
  (e:ℕ)(he:1≤e):
  ((e:ℚ)-1)*A+B*(C+D)/(C+e*D)≤B+((e:ℚ)-1)*e*T:=by
 rcases eq_or_ne e 1 with rfl|hne
 · simp[mul_div_cancel_right₀ B (show C+D≠0 from (by positivity:0<C+D).ne')]
 have he':(2:ℚ)≤e:=by exact_mod_cast (show 2≤e by omega)
 have step:A*(C+e*D)≤(e:ℚ)*T*(C+e*D)+B*D:=by
  linarith only[drop,mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr slope),
   mul_nonneg (sq_nonneg ((e:ℚ)-2)) (mul_nonneg ht hd.le)]
 have hr:=mul_le_mul_of_nonneg_left step (show 0≤(e:ℚ)-1 by linarith only[he'])
 rw[←le_sub_iff_add_le',div_le_iff₀ (show 0<C+(e:ℚ)*D by positivity)]
 linarith only[hr]
def gXB(h k c z d f n μ t:ℕ):Prop:=
 let b:=gjL h k c z d f n
 let p:=aR7 h z (k+c) n
 let y:=d*t/f
 0<h∧0<k∧0<d∧0<f∧b+2+k*t≤μ ∧
  (aR9 b p y (c*f+d) d ∨
   p*d≤(c*f+4*d)*y∧p*(c*f+2*d)≤2*y*(c*f+2*d)+b*d)
instance:Decidable (gXB h k c z d f n μ t):=by
 unfold gXB;dsimp only;infer_instance
theorem gXB.sound(h₀:gXB h k c z d f n μ t)(m:ℕ):
  gjH h k c z ((d:ℚ)/f) n m k μ t:=by
 obtain⟨hh,hk,hd,hf,ha,hp|⟨hs,hq⟩⟩:=h₀
 · exact gjM.sound ⟨hh,hk,hd,hf,ha,hp⟩ m
 have hb:=aRz hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 have hp:=aR8 hh (show 0<k+c by omega) z n
 rw[aRu hf,Nat.cast_add] at hb
 rw[Nat.cast_add] at hp
 have hr:0<(d:ℚ)/f:=by positivity
 have ht:(↑(d*t/f:ℕ):ℚ)≤((d:ℚ)/f)*t:=by
  rw[div_mul_eq_mul_div,le_div_iff₀ (by positivity:(0:ℚ)<f)]
  exact_mod_cast (Nat.div_mul_le_self (d*t) f)
 let A:=aDI h z ((k:ℚ)+c) n
 let B:=basic h z ((k:ℚ)+c) ((c:ℚ)+d/f) n
 let y:=(↑(d*t/f:ℕ):ℚ)
 have slope:A*((d:ℚ)/f)≤(c+4*((d:ℚ)/f))*y:=by
  refine(mul_le_mul_of_nonneg_right hp hr.le).trans ?_
  have he:(aR7 h z (k+c) n:ℚ)*d≤(c*(f:ℚ)+4*d)*y:=by
   unfold y
   exact_mod_cast hs
  field_simp
  linarith only[he]
 have drop:A*(c+2*((d:ℚ)/f))≤2*y*(c+2*((d:ℚ)/f))+B*((d:ℚ)/f):=by
  apply(mul_le_mul_of_nonneg_right hp (show 0≤(c:ℚ)+2*((d:ℚ)/f) by positivity)).trans
  apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hb.1 hr.le))
  unfold gjL at hq
  have he:(aR7 h z (k+c) n:ℚ)*(c*(f:ℚ)+2*d) ≤
    2*y*(c*(f:ℚ)+2*d)+(aRy h z (k+c) f (c*f+d) n:ℚ)*d:=by
   unfold y
   exact_mod_cast hq
  field_simp
  linarith only[he]
 refine⟨Nat.cast_pos.mpr hh,hr,B,⟨(Nat.cast_nonneg _).trans ht,?_⟩,?_⟩
 · intro e he _
   have he':(1:ℚ)≤e:=by exact_mod_cast he
   have hg:=gjI.aCT he (Nat.cast_nonneg c) hr (show(0:ℚ)<h by positivity)
    (show(0:ℚ)<(k:ℚ)+c by positivity) z n
   exact hg.trans ((gXC (Nat.cast_nonneg c) hr (Nat.cast_nonneg _)
    slope drop e he).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht
     (mul_nonneg (sub_nonneg.mpr he') (Nat.cast_nonneg _)))))
 · unfold gjL at ha
   have hq:(↑(aRy h z (k+c) f (c*f+d) n):ℚ)+2+k*t≤μ:=by exact_mod_cast ha
   unfold B
   linarith only[hq,hb.2]
end aaa.aaq
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
structure hPP where
 j:ℤ
 g:ℤ
 o:ℤ
 jr:ℤ
 gr:ℤ
 ro:ℤ
 jw:ℤ
 gw:ℤ
 wo:ℤ
def hPP.cost(M:hPP)(j g h B U:ℕ):ℤ:=
 (M.j+M.jr*B+M.jw*U)*j+(M.g+M.gr*B+M.gw*U)*g +
 (M.o+M.ro*B+M.wo*U)*h
structure hPU where
 coeff:hPP
 aqL:ℕ
 ν:ℕ
def hPU.eval(F:hPU)(j g B U:ℕ):ℤ:=
 giF*(F.coeff.cost j g F.aqL B U+(F.ν:ℤ)*(200*j+1500*g))
namespace hPU
variable{a b c d j g B U:ℕ}{x y:ℚ}
theorem row(F:hPU)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d):
  (F.eval j g B U:ℚ)=x*F.eval a b B U+y*F.eval c d B U:=by
 unfold eval hPP.cost
 push_cast
 rw[ha,hb]
 linear_combination -((giF:ℚ)*(F.coeff.o+F.coeff.ro*(B:ℚ)+F.coeff.wo*(U:ℚ))*F.aqL)*hs
theorem col(F:hPU)(hs:x+y=1)
  (ha:(B:ℚ)=x*a+y*c)(hb:(U:ℚ)=x*b+y*d):
  (F.eval j g B U:ℚ)=x*F.eval j g a b+y*F.eval j g c d:=by
 unfold eval hPP.cost
 push_cast
 rw[ha,hb]
 linear_combination -((giF:ℚ)*(F.coeff.j*(j:ℚ)+F.coeff.g*(g:ℚ)+
  F.coeff.o*F.aqL+F.ν*(200*(j:ℚ)+1500*(g:ℚ))))*hs
end hPU
structure hPR where
 fee:hPU
 tax:ℕ
 r:ℕ
 w:ℕ
namespace hPR
open gUy (line gXK of_nat gXJ)
def net(G:hPR)(j g B U:ℕ)(z:ℚ):=
 (G.fee.eval j g B U:ℚ)-G.tax*(z+1)
open gwU
structure Node(G:hPR) (V:giA) (p:gUx) (l:ℕ)
  (j g B U:ℕ)(z:ℚ):Prop where
 pos:0<z
 bGl:gjH (gTX p.v j g p.s) (gjT p.v j g p.s B U) (gjT p.v j g p.s G.r G.w)
  (gjT p.v j g p.s 144503 63003+line p.base p.aIb z) ((720/p.f)*z)
  (144500/(G.r+V.b0)+1) V.b1 (gjT p.v j g p.s B U) (G.net j g B U z) l
variable{G:hPR}{R:gwX}{V:giA}{p:gUx}{l:ℕ}
 {a b c d j g B U:ℕ}{x y z z₁ z₂:ℚ}
theorem Node.mix{A C D F:ℕ}(h:Node G V p l a b A C z₁)(h':Node G V p l c d D F z₂)
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d)
  (hB:(B:ℚ)=x*A+y*D)(hU:(U:ℚ)=x*C+y*F)
  (he:z=x*z₁+y*z₂)
  (hf:(G.fee.eval j g B U:ℚ)=x*G.fee.eval a b A C+y*G.fee.eval c d D F)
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
 rw[he,hf]
 linear_combination -(G.tax:ℚ)*hs
theorem Node.axis(h:Node G V p l a b B U (R.eval a b B U))
  (h':Node G V p l c d B U (R.eval c d B U))
  (hx:0≤x)(hy:0≤y)(hs:x+y=1)
  (ha:(j:ℚ)=x*a+y*c)(hb:(g:ℚ)=x*b+y*d):
  Node G V p l j g B U (R.eval j g B U):=by
 have aux (z:ℚ):z=x*z+y*z:=by rw[←add_mul,hs,one_mul]
 refine h.mix h' hx hy hs ha hb (aux _) (aux _) (R.combine hs ha hb (aux _) (aux _)) (G.fee.row hs ha hb) ?_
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
 refine h.mix h' hx hy hs (aux _) (aux _) ha hb (R.combine hs (aux _) (aux _) ha hb) (G.fee.col hs ha hb) ?_
 unfold gjT
 dsimp only
 rw[ha,hb]
 ring
def gUC(G:hPR)(V:giA)(p:gUx)(l:ℕ)
  (R:gwX)(j g B U:ℕ):Prop:=
 let n:=R.eval j g B U
 let a:=G.fee.eval j g B U-G.tax*(n+1)
 let k:=gjO p.v j g p.s B U
 let z:=gjO p.v j g p.s 144503 63003+(p.base+p.aIb*(n.toNat/giF))
 let h:=gjN p.v j g p.s
 0<n∧n.toNat/giF*giF=n.toNat∧0≤a ∧
  gXB h k (gjO p.v j g p.s G.r G.w) z (720*n.toNat) p.f (144500/(G.r+V.b0)+1) a.toNat l
variable{G:hPR}{p:gUx}{l:ℕ}{R:gwX}{E V:giA}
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
def gUz(G:hPR)(E V:giA)(p:gUx)(l:ℕ)(R:gwX):Prop:=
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
variable{G:hPR}{V E:giA}{j g B U r w:ℕ}
 {R S:gwX}{p:gUx}{m:ℚ}{see wide:Bool}
def gUB(G:hPR)(E V:giA)(p:gUx)(R S:gwX):Prop:=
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
end hPR
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
namespace gjC
def hW9(f:ℕ→Bool):ℕ→Bool
 | 0=>f 0
 | n+1=>f (n+1) && hW9 f n
theorem h3y{f:ℕ→Bool}{i n:ℕ}(h:hW9 f n=true)
  (hi:i≤n):f i=true:=by
 induction n with
 | zero=>simpa[show i=0 by omega] using (show f 0=true from h)
 | succ n ih=>
  rw[hW9,Bool.and_eq_true] at h
  rcases hi.eq_or_lt with h'|h'
  · exact h' ▸ h.1
  exact ih h.2 (by omega)
def h3u(z:ℕ):ℕ:=
 if z=6 then 0x5ac815db05410142cc4d56127e4469d10d003fe30f218392a0d7343270000000000000000000000000000000000000000000000000000000000000000000000000000000000 else
 if z=7 then 0x183d060f4183d060f4183d060f4183d060f4183d060f4183d070a41b52069eb19a38633117f545c7813c1441920d07c0000000000000000000000000000000000000000000000000000000000 else
 if z=8 then 0x71c01c70071c01c70071c024bd0b0402c100ace42a61ca62a28b349f712705076d01db40b8ed2d644b2342bb5cab7a2a078a4c11e43472531bbd850b410d0435ce000000000000000000000000000000000000 else
 if z=9 then 0x220b084d0205d07e181eaec775e20f7cd174345d0d174345d0d1743c2d119b84903120b04754d19f645a65133d43f8101a433860cabb31d78c40130294bf192fc64bf192fc64bf192fc64cec930558b3e3299c08b8b1f86070a5000000000000000000000000000 else
 if z=10 then 0x8e58239608e58239608e58239608e5857e795c42563955588548ad4ecf52dc947fd5121141084f6253a054da5933104bde92bdf4a8e12f944e7a12c7547c09118f43994e75539d40e75036774cfe52fbdc9a1a26869171238520e1473851cab7d2adf0ab7c000000000000000000 else
 if z=11 then 0x27c909f2427c909f2427c90c0583769165ca5972965ca5972965ca5972965ca5972965ca5972965ca5d5e972055e61179845ad21640d582795d185660955e75491977dd608c573f5531994c664f8a92f994be652f993e73cf9ce3e7380000000000000000000000000000000000000000000000000 else
 if z=12 then 0xb5902c8d0aed82adf0a8202930cb1433fb60fed83fb60fed83fb611e185da5997db6539591eb63bbd97ca6d459b5166c685ae286aab1a72d6be91d8a878bf1ed5077c51d0d86db55b3596bf69ac566a39da5616872d9e3066a3d96e864ce58f83584755d6e566e1356b4b86926b547cd9179f428b0fcb93bd180000000000000000000000000000000 else
 if z=13 then 0x2eef0bbbc2eef0bbbc2eef0bbbc2eef18d0262699864a60bb57f905f0cd88b575929d64a75929d64a75929f58a87a3a28e2895b621f4879e21af985dd61406842020cea8253e05ae8081dfe587ea89ec666f8b5be2d6f8b5af6f6af01a80a625c58971625c58971684059a2d64ca58c12613b17db45d98d6efe59dfd5fe84e4cd31b44a8740000000000000000000000 else
 0
def h3t(r z:ℕ):ℕ:=(h3u z >>> (18*r))%262144
def h3v(g:ℕ):Bool:=hW9 (fun j=>
 if hP4 j g<dLT j g then
  hW9 (fun z=>if 3≤z then hW9 (fun r=>
   decide (0<g6H r z→dLT j g+g6H r z ≤
    h3t (j+r) (g+z))) (5*z) else true) (13-g)
 else true) 61
def h3q(g:ℕ):Bool:=hW9 (fun j=>
 if 0<j∧g≤3*j∧hP4 j g<dLT j g then
  decide (2≤j∧j≤5*g∧(4≤j∨5≤g))
 else true) 61
theorem h3w(g:ℕ)(h:3≤g)(h₁:g≤10):h3v g=true:=by
 interval_cases g<;>decide+kernel
theorem h3s{r z:ℕ}(hv:h3n j g)(hj:j≤61)
  (hz:3≤z)(hr:r≤5*z)(h₁:g+z≤13)(hc:0<g6H r z):
  dLT j g+g6H r z≤h3t (j+r) (g+z):=by
 have hv':=hv.1
 have h:=h3w g hv' (by omega)
 unfold h3v at h
 have q:=h3y h hj
 rw[if_pos hv.2.2.2] at q
 have q':=h3y q (show z≤13-g by omega)
 rw[if_pos hz] at q'
 exact(of_decide_eq_true (h3y q' hr)) hc
theorem attrs:hW9 (fun g=>if 3≤g then h3q g else true) 37=true:=by decide+kernel
theorem h3r(h:giY j g t):2≤j∧j≤5*g∧(4≤j∨5≤g):=by
 have hv:=h.valid
 have ha:g≤37:=h.extent.2.2.2
 have h₁:=h3y attrs ha
 rw[if_pos hv.1] at h₁
 unfold h3q at h₁
 have h₂:=h3y h₁ h.h3x
 have h₃:=hv.1
 have h₄:=hv.2.1
 rw[if_pos (show 0<j∧g≤3*j∧hP4 j g<dLT j g
   from ⟨by omega,h₄,hv.2.2.2⟩)] at h₂
 exact of_decide_eq_true h₂
theorem d4r(p:gjC D H b u m see){L:Finset α}(hl:L⊆D)(hn:L.Nonempty):
  2≤ ∑i∈L,b i∧3≤ ∑i∈L,u i∧(∑i∈L,u i)≤3*∑i∈L,b i ∧
  (∑i∈L,b i)≤5*∑i∈L,u i∧(4≤ ∑i∈L,b i∨5≤ ∑i∈L,u i):=by
 obtain⟨a,ha⟩:=hn
 have hb:=single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) ha
 have hu:=single_le_sum (f:=u) (fun _ _=>Nat.zero_le _) ha
 have h₁:=p.leading a (hl ha)
 have h₂:=h3r h₁
 refine⟨h₂.1.trans hb,h₁.us.trans hu,?_,?_,h₂.2.2.imp (fun t=>t.trans hb) (fun t=>t.trans hu)⟩
 · rw[mul_sum]
   exact sum_le_sum fun i hi=>(p.leading i (hl hi)).ux
 · rw[mul_sum]
   exact sum_le_sum fun i hi=>(h3r (p.leading i (hl hi))).2.1
theorem hP8(p:gjC D H b u m see){L:Finset α}
  (hl:L⊆D)(hn:L.Nonempty):
  ((giF*hP4 (∑i∈L,b i) (∑i∈L,u i):ℕ):ℚ) < ∑i∈L,m i:=by
 have h: ∑i∈L,((gjc 200 1500 (b i) (u i):ℕ):ℚ) < ∑i∈L,m i:=
  sum_lt_sum_of_nonempty hn fun i hi=>(p.leading i (hl hi)).start
 simpa only[gjc,hP4,mul_sum,←sum_add_distrib,Nat.cast_sum] using h
end gjC
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
namespace gjC
variable{r z:ℕ}
def idB(j g B U:ℕ)(k:Bool):Prop:=
 j+2≤B∧g+3≤U∧U+3*j≤3*B+g∧B+5*g≤5*U+j ∧
 (j+4≤B∨g+5≤U)∧(k=false→ g<25)∧(k=true→ g<25→j+9≤B∧g+25≤U) ∧
 (U-g≤13→0<g6H (B-j) (U-g))
def hOb(j g B U:ℕ)(k:Bool):Prop:=
 h3n j g∧j≤61∧g≤37∧idB j g B U k
def aas(B U:ℕ):=if U≤13 then min (gjk B U 81) (h3t B U)
 else gjk B U 81
def boa(B U:ℕ)(k:Bool):Prop:=
 4≤B∧6≤U∧B≤322∧U≤142∧B≤5*U∧U≤3*B∧U≤B+81 ∧
 (k=true→11≤B∧28≤U∧B≤313∧U≤117)∧hP4 B U<aas B U
variable{k:Bool}{a:α} [DecidableEq α]
def Flag(D:Finset α)(u:α→ℕ)(k:Bool):Prop:=
 k=true↔ ∃i∈D,25≤u i
theorem idC(p:gjC D H b u m see)(hh:2≤D.card)(ha:a∈D):
  let L:=D.erase a
  (∑i∈D,b i)=b a + ∑i∈L,b i ∧
  (∑i∈D,u i)=u a + ∑i∈L,u i ∧
  (∑i∈D,m i)=m a + ∑i∈L,m i∧L.Nonempty ∧
  ((∑i∈L,u i)≤13→0<g6H (∑i∈L,b i) (∑i∈L,u i)):=by
 classical
 have hn:(D.erase a).Nonempty:=card_pos.mp (by rw[card_erase_of_mem ha];omega)
 refine⟨(add_sum_erase _ b ha).symm,(add_sum_erase _ u ha).symm,(add_sum_erase _ m ha).symm,hn,?_⟩
 intro hs
 have h₁:=p.hP8 (erase_subset a D) hn
 have h₂:=p.aNg _ (erase_subset a D) hs
 have h₃:=Nat.cast_lt (α:=ℚ) |>.mp (h₁.trans_le h₂)
 by_contra! h
 rw[Nat.eq_zero_of_le_zero h,Nat.mul_zero] at h₃
 omega
theorem atj(p:gjC D H b u m see)(hh:2≤D.card)(hk:Flag D u k)
  (a:α)(ha:a∈D):
  hOb (b a) (u a) (∑i∈D,b i) (∑i∈D,u i) k:=by
 classical
 obtain⟨hr,hz,_,hn,hg⟩:=p.idC hh ha
 have h:=p.leading a ha
 obtain⟨hb,hu,h₁,h₂,h₃⟩:=p.d4r (erase_subset a D) hn
 refine⟨h.valid,h.h3x,h.extent.2.2.2,by omega,by omega,by omega,by omega,by omega,?_,?_,?_⟩
 · intro he
   exact lt_of_not_ge fun ht=>Bool.false_ne_true (he.symm.trans (hk.mpr ⟨a,ha,ht⟩))
 · intro ht hlow
   obtain⟨x,hx,hux⟩:=hk.mp ht
   have hxl:x∈D.erase a:=mem_erase.mpr ⟨by rintro rfl;omega,hx⟩
   have hl:=single_le_sum (f:=u) (fun _ _=>Nat.zero_le _) hxl
   have hl':=single_le_sum (f:=b) (fun _ _=>Nat.zero_le _) hxl
   have hv:=(p.leading x hx).ux
   omega
 · intro tt
   rw[hr,hz,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
   exact hg (by omega)
theorem budget(p:gjC D H b u m see)(hh:2≤D.card):
  ∑i∈D,m i≤((giF*aas (∑i∈D,b i) (∑i∈D,u i):ℕ):ℚ):=by
 have h₀:=p.bio.trans (Nat.cast_le (α:=ℚ) |>.mpr
  (Nat.mul_le_mul_left _ (gjk.mono le_rfl le_rfl p.defect)))
 unfold aas
 split
 case isFalse=>exact h₀
 rename_i hu
 rcases le_total (gjk (∑i∈D,b i) (∑i∈D,u i) 81) (h3t (∑i∈D,b i) (∑i∈D,u i)) with hmin|hmin
 · rw[min_eq_left hmin];exact h₀
 rw[min_eq_right hmin]
 obtain⟨a,ha⟩:=p.prev
 obtain⟨hr,hz,hm,hn,hg⟩:=p.idC hh ha
 have h:=p.leading a ha
 have hd:=p.d4r (erase_subset a D) hn
 have hu':(∑i∈D.erase a,u i)≤13:=by omega
 rw[hm,hr,hz]
 refine(add_le_add h.top (p.aNg _ (erase_subset a D) hu')).trans ?_
 rw[←Nat.cast_add,←Nat.mul_add]
 exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (h3s h.valid h.h3x hd.2.1 hd.2.2.2.1
  (by omega) (hg hu')))
theorem site(p:gjC D H b u m see)(hh:2≤D.card)(hk:Flag D u k):
  boa (∑i∈D,b i) (∑i∈D,u i) k:=by
 obtain⟨a,ha⟩:=p.prev
 obtain⟨hr,hz,_⟩:=p.idC hh ha
 have h:=p.atj hh hk a ha
 have h₁:=h3r (p.leading a ha)
 have h₂:=h.1.1
 have hd:=p.d4r (show D⊆D from Subset.rfl) p.prev
 have hb:=h.2.2.2.1
 have hu:=h.2.2.2.2.1
 refine⟨by omega,by omega,p.h4G,p.h4H,hd.2.2.2.1,hd.2.2.1,?_,?_,?_⟩
 · calc
    _≤ ∑i∈D,(b i+(u i-b i)):=sum_le_sum fun i _=>by omega
    _≤_:=by rw[sum_add_distrib];exact Nat.add_le_add_left p.defect _
 · intro hi
   obtain⟨x,hx,hu'⟩:=hk.mp hi
   have hs:=(p.atj hh hk x hx).2.2.2
   have h₃:=hs.1
   have h₄:=hs.2.1
   have h₅:=(p.leading x hx).ux
   exact⟨by omega,by omega,p.edge (p.high x hx hu').2.1⟩
 exact Nat.lt_of_mul_lt_mul_left
  (Nat.cast_lt (α:=ℚ) |>.mp ((p.hP8 (show D⊆D from Subset.rfl) p.prev).trans_le (p.budget hh)))
end gjC
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
namespace gjC
def hPY(g:ℕ):=if 25≤g then 1 else 0
def hPX(k:Bool):=if k=true then 1 else 0
structure gwR where
 hP6:giA
 agx:gjB
 coeff:hPP
 tax:ℕ
 hot:Bool
namespace gwR
variable{c:gwR}
def aav(c:gwR)(h:ℕ):hPR:=⟨⟨c.coeff,h,c.tax⟩,c.tax,0,0⟩
def good(c:gwR)(B U:ℕ):Prop:=
 let A:=c.agx
 let q:=A.Q B U
 let f:=c.coeff
 A.r≤B∧A.w≤U∧(aas B U:ℤ)≤q∧q≤(A.E:ℤ)+hP4 B U ∧
 A.η+q≤55239+20*(B:ℤ)+1400*(U:ℤ)∧A.β+q≤264939-3051*(335-(B:ℤ)) ∧
 (A.asW=true→c.hot=true)∧c.tax≤A.tax∧f.o+f.ro*B+f.wo*U≤0 ∧
 f.cost B U (hPX c.hot) B U≤A.C+c.tax*(q-(hP4 B U:ℤ))
instance:Decidable (c.good B U):=by unfold good;dsimp only;infer_instance
def hPN(c:gwR)(j g B U:ℕ):=
 ∀{t:ℚ} {wide seen:Bool},giY j g t→(25≤g→seen=true) →
  ∃ξ:ℚ,ξ+c.tax*t≤(c.aav (hPY g)).fee.eval j g B U ∧
   gjr wide seen j g B U 0 0 t ξ
def Pay(c:gwR)(B U:ℕ):=
 ∀j g:ℕ,hOb j g B U c.hot→c.hPN j g B U
theorem aAN(hk:Flag D u c.hot):hPX c.hot≤ ∑i∈D,hPY (u i):=by
 unfold hPX
 split
 next h=>
  obtain⟨a,ha,hg⟩:=hk.mp h
  exact le_trans (by simp[hPY,hg]) (single_le_sum (f:=fun i=>hPY (u i)) (fun _ _=>Nat.zero_le _) ha)
 exact Nat.zero_le _
theorem hP7(hk:Flag D u c.hot)(hc:c.good B U)
  (hb:B=∑i∈D,b i)(hu:U=∑i∈D,u i):
  (∑i∈D,((c.aav (hPY (u i))).fee.eval (b i) (u i) B U:ℚ)) ≤
   (giF:ℚ)*((c.agx.C:ℚ)+c.tax*(c.agx.Q B U:ℚ)):=by
 obtain⟨_,_,_,_,_,_,_,_,h₁,h₂⟩:=hc
 have hp:=mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr (aAN hk)) h₁
 have he:(∑i∈D,(c.aav (hPY (u i))).fee.eval (b i) (u i) B U) =
   (giF:ℤ)*(c.coeff.cost B U (∑i∈D,hPY (u i)) B U +
    c.tax*(hP4 B U:ℤ)):=by
  simp only[aav,hPU.eval,hPP.cost,hP4,Finset.sum_add_distrib,
   ←Finset.mul_sum,←Nat.cast_sum,←hb,←hu,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
 have h':(∑i∈D,(c.aav (hPY (u i))).fee.eval (b i) (u i) B U) ≤
   (giF:ℤ)*(c.agx.C+c.tax*c.agx.Q B U):=by
  rw[he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold hPP.cost at h₂ ⊢
  linarith only[h₂,hp]
 exact_mod_cast h'
theorem ground[DecidableEq α](p:gjC D H b u m see)(hh:2≤D.card)
  (hk:Flag D u c.hot)(hc:c.good B U)
  (hb:B=∑i∈D,b i)(hu:U=∑i∈D,u i):
  c.agx.accept B U (∑i∈D,m i)
   ((c.agx.Q B U:ℚ)*giF-∑i∈D,m i) H.Nonempty:=by
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,_⟩:=hc
 refine⟨h₁,h₂,by linarith,h₅,h₆,?_,?_,?_⟩
 · have hq:(aas B U:ℚ)≤(c.agx.Q B U:ℚ):=by exact_mod_cast h₃
   have h:=p.budget hh
   rw[←hb,←hu,Nat.cast_mul] at h
   linarith only[h,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg giF)]
 · have hq:(c.agx.Q B U:ℚ)≤c.agx.E+(hP4 B U:ℚ):=by exact_mod_cast h₄
   have h:=p.hP8 (show D⊆D from Subset.rfl) p.prev
   rw[←hb,←hu,Nat.cast_mul] at h
   rw[Nat.cast_mul]
   linarith only[h,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg giF)]
 intro hs
 obtain⟨a,ha,ht⟩:=hk.mp (h₇ hs)
 exact(p.high a ha ht).2.1
theorem use[DecidableEq α](p:gjC D H b u m see)(hh:2≤D.card)
  (hk:Flag D u c.hot)(hc:c.good B U)
  (hb:B=∑i∈D,b i)(hu:U=∑i∈D,u i)(hp:c.Pay B U)
  (wide:Bool):c.agx.covers wide D H b u m see:=by
 classical
 have hx (a:α):∃ξ:ℚ,a∈D →
   ξ+c.tax*m a≤(c.aav (hPY (u a))).fee.eval (b a) (u a) B U ∧
    gjr wide (see a) (b a) (u a) B U 0 0 (m a) ξ:=by
  by_cases ha:a∈D
  · have h:=p.atj hh hk a ha
    rw[←hb,←hu] at h
    obtain⟨x,hr⟩:=hp _ _ h (t:=m a) (wide:=wide) (seen:=see a)
     (p.leading a ha) (fun hg=>(p.high a ha hg).1)
    exact⟨x,fun _=>hr⟩
  exact⟨0,fun a=>False.elim (ha a)⟩
 choose ξ hξ using hx
 have ht:=ground p hh hk hc hb hu
 have hs:=(sum_le_sum fun i hi=>(hξ i hi).1).trans (hP7 hk hc hb hu)
 rw[sum_add_distrib,←mul_sum] at hs
 have hb':c.tax≤c.agx.tax:=hc.2.2.2.2.2.2.2.1
 have hle:=mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr hb') ht.aLs
 unfold gjB.covers
 dsimp only
 rw[←hb,←hu]
 exact⟨ξ,_,ht,by linarith only[hs,hle],fun a ha=>(hξ a ha).2⟩
end gwR
end gjC
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
namespace gjC
variable{c:gwR}{E V:giA}{k:Bool}{d:ℕ}{h:gUx}
def giN(V:giA)(k:Bool)(j g:ℕ):Prop:=
 j+2≤V.b1∧g+3≤V.u1 ∧
 V.u0+3*j≤3*V.b1+g∧V.b0+5*g≤5*V.u1+j ∧
 (j+4≤V.b1∨g+5≤V.u1) ∧
 (k=false→ g<25)∧(k=true→ g<25→j+9≤V.b1∧g+25≤V.u1) ∧
 (V.b0=V.b1→V.u0=V.u1→V.u1-g≤13→0<g6H (V.b1-j) (V.u1-g))∧h3n j g
instance:Decidable (giN V k j g):=by unfold giN;infer_instance
theorem hOb.h3p(h₀:hOb j g B U k)(hv:V.has B U):giN V k j g:=by
 obtain⟨hj,_,_,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=h₀
 obtain⟨hb,hr,hu,ht⟩:=hv
 refine⟨by omega,by omega,by omega,by omega,by omega,h₆,fun hk hg=> ?_,?_,hj⟩
 · have:=h₇ hk hg
   omega
 · intro h h'
   rwa[show V.b1=B by omega,show V.u1=U by omega]
def lo(d:ℕ):gwX:=⟨d,200,1500,0,0⟩
def hW5(E:giA)(d:ℕ)(h:gUx)(j g:ℕ):Prop:=
 E.has j g∧hPY g=hPY E.u0∧dLT j g≤d+hP4 j g ∧
 gWB j g h.s h.v h.f h.rate false (decide (25≤g)) ∧
 gWB j g h.s h.v h.f h.rate true (decide (25≤g))
instance:Decidable (hW5 E d h j g):=by unfold hW5 giA.has;infer_instance
def valid(c:gwR)(E:giA)(d:ℕ)(h:gUx):=
 (c.aav (hPY E.u0)).gUB E c.hP6 h (lo 0) (lo d)
instance:Decidable (valid c E d h):=by unfold valid;infer_instance
theorem hWY(j g d:ℕ):(lo d).eval j g B U =
  (↑(giF*(d+hP4 j g):ℕ):ℤ):=by
 unfold lo hP4 gwX.eval
 push_cast
 ring
theorem hW5.sound(hv:c.hP6.has B U)(hpos:0<c.hP6.b0)
  (hp:valid c E d h)(ok:hW5 E d h j g):c.hPN j g B U:=by
 intro t wide seen q hs
 obtain⟨he,h₀,h₁,h₂,h₃⟩:=ok
 have ht:gWB j g h.s h.v h.f h.rate wide (decide (25≤g)):=by
  cases wide
  · exact h₂
  exact h₃
 have hmin:((lo 0).eval j g B U:ℚ)≤t:=by
  rw[hWY,Nat.zero_add,Int.cast_natCast]
  exact q.start.le
 have hmax:t≤((lo d).eval j g B U:ℚ):=by
  rw[hWY,Int.cast_natCast]
  exact q.top.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ h₁))
 rw[h₀]
 exact hPR.gUB.sound (r:=0) (w:=0) hp he hv hpos le_rfl le_rfl hmin hmax (h3o ht hs)
end gjC
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
namespace gjC
def frame(S:giA)(f:ℕ→ℕ→Bool):=
 hW9 (fun j=>hW9 (fun g=>f (j+S.b0) (g+S.u0)) (S.u1-S.u0)) (S.b1-S.b0)
theorem h3m{S:giA}{f:ℕ→ℕ→Bool}(h:frame S f=true)
  (hj:S.has j g):f j g=true:=by
 obtain⟨ha,hb,hc,hd⟩:=hj
 unfold frame at h
 have h₀:=h3y h (show j-S.b0≤S.b1-S.b0 by omega)
 have h₁:=h3y h₀ (show g-S.u0≤S.u1-S.u0 by omega)
 rwa[Nat.sub_add_cancel ha,Nat.sub_add_cancel hc] at h₁
inductive Fork
 | pay (E:giA) (d:ℕ) (h:gUx)
 | col (a:ℕ) (l r:Fork)
 | row (a:ℕ) (l r:Fork)
variable{c:gwR}{S:giA}{x:Fork}
def Fork.check(c:gwR):Fork→ giA→Bool
 | .pay E d h,S=>
  decide (valid c E d h) && frame S (fun j g=>
   if giN c.hP6 c.hot j g then decide (hW5 E d h j g) else true)
 | .col a l r,S=>check c l {S with b1:=a} && check c r {S with b0:=a+1}
 | .row a l r,S=>check c l {S with u1:=a} && check c r {S with u0:=a+1}
theorem Fork.prove(hv:c.hP6.has B U)(hpos:0<c.hP6.b0)
  (hq:hOb j g B U c.hot)(hs:S.has j g)(h:x.check c S=true):c.hPN j g B U:=by
 intro t wide seen h₀ h₅
 induction x generalizing S with
 | pay E d p=>
  rw[check,Bool.and_eq_true] at h
  have ht:=h3m h.2 hs
  rw[if_pos (hq.h3p hv)] at ht
  exact hW5.sound hv hpos (of_decide_eq_true h.1) (of_decide_eq_true ht) h₀ h₅
 | col a l r il ir=>
  rw[check,Bool.and_eq_true] at h
  obtain⟨h₁,h₂,h₃,h₄⟩:=hs
  rcases le_or_gt j a with hj|hj
  · exact il (S:={S with b1:=a}) ⟨h₁,hj,h₃,h₄⟩ h.1
  exact ir (S:={S with b0:=a+1}) ⟨hj,h₂,h₃,h₄⟩ h.2
 | row a l r il ir=>
  rw[check,Bool.and_eq_true] at h
  obtain⟨h₁,h₂,h₃,h₄⟩:=hs
  rcases le_or_gt g a with hg|hg
  · exact il (S:={S with u1:=a}) ⟨h₁,h₂,h₃,hg⟩ h.1
  exact ir (S:={S with u0:=a+1}) ⟨h₁,h₂,hg,h₄⟩ h.2
def hW4(c:gwR):giA:=
 ⟨1,3,min 61 (c.hP6.b1-2),min (if c.hot then 37 else 24) (c.hP6.u1-3)⟩
def hWP(c:gwR):= ∀B U:ℕ,c.hP6.has B U→ boa B U c.hot →
  c.good B U∧c.Pay B U
instance {k:Bool}:Decidable (boa B U k):=by unfold boa;infer_instance
theorem dQN(c:gwR)(x:Fork)(hs:0<c.hP6.b0)
  (hx:x.check c (hW4 c)=true)
  (hp:frame c.hP6 (fun B U=>decide (boa B U c.hot→c.good B U))=true):
  hWP c:=by
 intro B U h₀ h
 refine⟨of_decide_eq_true (h3m hp h₀) h,?_⟩
 intro j g hj
 refine Fork.prove h₀ hs hj ?_ hx
 obtain⟨ha,hb,hu,ht⟩:=h₀
 obtain⟨hn,hj,hg,he,hf,_,_,_,hk,_⟩:=hj
 have hx':=hn.1
 have hy':=hn.2.1
 unfold hW4 giA.has
 dsimp only
 cases hm:c.hot
 · have hlt:=hk hm
   simp only[Bool.false_eq_true,↓reduceIte]
   omega
 simp only[↓reduceIte]
 omega
end gjC
end aaa.aeP
end
end
section
namespace aaa.aeP.gjC
/-- Preorder code. A leaf occupies 187 bits. Each 15-bit fork stores
its direction, cut, and the number of leaves in the left subtree. -/
def h4m(V:giA):ℕ→ℕ→Fork
 | 0,_=> .pay V 0 ⟨0,0,0,0,0,0,0,0,0⟩
 | k+1,z=>
  if z%2=0 then
   let b:=(z >>> 13)%64
   let u:=(z >>> 19)%64
   .pay ⟨(z >>> 1)%64,(z >>> 7)%64,b,u⟩ ((z >>> 25)%131072)
    (h3F V.b1 V.u1 b u 43 8796093022208 (z >>> 42))
  else
   let a:=(z >>> 2)%64
   let l:=h4m V k (z >>> 15)
   let r:=h4m V k (z >>> (202*((z >>> 8)%128)))
   if z%4=1 then .col a l r else .row a l r
end aaa.aeP.gjC
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
variable{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
variable{j g i B U:ℕ}{wide seen:Bool}{t:ℚ}
namespace gjC
variable{k:Bool}{E:giA}{c:gwR}
def Job(S:giA)(hot:Bool):= ∀B U:ℕ,S.has B U→ boa B U hot →
 ∃c:gwR,c.agx∈gSb∧c.hot=hot∧c.hP6.has B U∧hWP c
theorem Job.col(S:giA)(a:ℕ)
  (l:Job {S with b1:=a} k) (r:Job {S with b0:=a+1} k):Job S k:=by
 rintro B U ⟨h₁,h₂,h₃,h₄⟩ hs
 rcases le_or_gt B a with hb|hb
 · exact l _ _ ⟨h₁,hb,h₃,h₄⟩ hs
 exact r _ _ ⟨hb,h₂,h₃,h₄⟩ hs
theorem Job.row(S:giA)(a:ℕ)
  (l:Job {S with u1:=a} k) (r:Job {S with u0:=a+1} k):Job S k:=by
 rintro B U ⟨h₁,h₂,h₃,h₄⟩ hs
 rcases le_or_gt U a with hu|hu
 · exact l _ _ ⟨h₁,h₂,h₃,hu⟩ hs
 exact r _ _ ⟨h₁,h₂,hu,h₄⟩ hs
def fits(c:gwR)(B U:ℕ):Bool:=
 if c.hP6.b0≤B∧B≤c.hP6.b1∧c.hP6.u0≤U∧U≤c.hP6.u1
 then true else decide (¬ boa B U c.hot)
theorem Job.pay(S:giA)(x:gwR)(p:hWP x)
  (hm:x.agx∈gSb)(hq:frame S (fits x)=true):Job S x.hot:=by
 intro B U hbu hs
 have hf:=h3m hq hbu
 unfold fits at hf
 refine⟨x,hm,rfl,?_,p⟩
 split at hf
 · assumption
 exact False.elim ((of_decide_eq_true hf) hs)
theorem Job.aKV(x:gwR)(p:hWP x)
  (hm:x.agx∈gSb):Job x.hP6 x.hot:=
 fun _ _ h _=>⟨x,hm,rfl,h,p⟩
theorem Job.hPB[DecidableEq α](h:Job E k)(p:gjC D H b u m see)
  (hh:2≤D.card)(hk:Flag D u k)
  (hbox:boa (∑i∈D,b i) (∑i∈D,u i) k→E.has (∑i∈D,b i) (∑i∈D,u i))
  (wide:Bool):∃A∈gSb,A.covers wide D H b u m see:=by
 have hs:=p.site hh hk
 obtain⟨x,hm,rfl,hp,hf⟩:=h _ _ (hbox hs) hs
 have hx:=hf _ _ hp hs
 exact⟨_,hm,gwR.use p hh hk hx.1 rfl rfl hx.2 wide⟩
end gjC
end aaa.aeP
end
end
end
section
namespace aaa.aeP
open gjC
def gyX:List gjB:=[
 ⟨9,3,72585,43513,-747187,9242,653,14860728,false⟩,
 ⟨4,4,67564,38909,-766893,14172,653,20531111,false⟩,
 ⟨2,5,64883,36559,-775448,16504,653,6618164,false⟩,
 ⟨5,5,50204,21643,-781316,30925,653,9118585,false⟩,
 ⟨9,6,49064,20920,-771687,31200,653,44188662,false⟩,
 ⟨15,6,31476,3385,-771653,48272,392,4509035,false⟩,
 ⟨16,6,28718,815,-771474,50944,392,4003537,false⟩,
 ⟨13,7,25945,-1255,-785016,53454,653,4228191,false⟩,
 ⟨14,7,25109,-2185,-781936,54204,653,4698030,false⟩,
 ⟨15,7,24280,-3108,-779828,54947,653,4983230,false⟩,
 ⟨16,7,23459,-4023,-777712,55682,392,4832428,false⟩,
 ⟨17,7,22644,-4932,-775590,56411,392,5139032,false⟩,
 ⟨18,7,21835,-5978,-773462,57134,653,5832381,false⟩,
 ⟨19,7,21031,-6876,-771329,57852,653,5842753,false⟩,
 ⟨20,7,20243,-7758,-769180,58554,653,6110932,false⟩,
 ⟨21,7,19478,-8474,-767008,59233,653,6445908,false⟩,
 ⟨22,7,18692,-9403,-764857,59933,653,6796046,false⟩,
 ⟨23,7,17911,-10229,-762701,60628,653,7114454,false⟩,
 ⟨24,7,17133,-11101,-760542,61320,653,7605969,false⟩,
 ⟨25,7,16358,-11970,-758380,62009,653,7777302,false⟩,
 ⟨26,7,15587,-12835,-756214,62694,653,8411134,false⟩,
 ⟨3,8,34327,8300,-806983,45411,653,8757965,false⟩,
 ⟨6,8,29065,2756,-802455,50415,392,5309752,false⟩,
 ⟨9,8,25648,-849,-797061,53574,392,5067418,false⟩,
 ⟨11,8,23966,-2625,-792869,55084,392,4987765,false⟩,
 ⟨12,8,22332,-4353,-791566,56632,392,5007028,false⟩,
 ⟨20,8,15776,-11849,-774626,62500,653,8065924,false⟩,
 ⟨4,9,28921,3221,-810431,50210,653,11450190,false⟩,
 ⟨7,9,23721,-2261,-806820,55152,653,10153977,false⟩,
 ⟨10,9,20358,-5812,-800393,58257,653,6869694,false⟩,
 ⟨12,9,17117,-9241,-797760,61326,392,6723433,false⟩,
 ⟨14,9,15577,-10875,-793426,62694,392,6819178,false⟩,
 ⟨15,9,14250,-12296,-791816,63935,653,6923460,false⟩,
 ⟨16,9,13505,-13135,-789624,64594,653,7156299,false⟩,
 ⟨17,9,12788,-13946,-787404,65225,653,7473514,false⟩,
 ⟨18,9,12083,-14745,-785172,65844,653,7817657,false⟩,
 ⟨19,9,11390,-15532,-782928,66451,653,8185201,false⟩,
 ⟨20,9,10742,-16274,-780639,67013,653,8576647,false⟩,
 ⟨21,9,10324,-16786,-778120,67345,653,9008847,false⟩,
 ⟨22,9,9642,-17562,-775865,67941,653,9430749,false⟩,
 ⟨23,9,8967,-18331,-773603,68530,653,9866128,false⟩,
 ⟨24,9,8297,-19095,-771336,69114,653,10312605,false⟩,
 ⟨25,9,7632,-19854,-769064,69693,653,10768085,false⟩,
 ⟨26,9,6971,-20609,-766788,70268,653,11230388,false⟩,
 ⟨27,9,6314,-21360,-764508,70839,653,11697760,false⟩,
 ⟨28,9,5660,-22108,-762225,71407,653,12168651,false⟩,
 ⟨29,9,5010,-22852,-759938,71971,653,12641612,false⟩,
 ⟨30,9,4362,-23594,-757649,72533,653,13115305,false⟩,
 ⟨31,9,3718,-24332,-755356,73091,653,13764566,false⟩,
 ⟨5,10,24145,-1134,-813249,54379,653,19652098,false⟩,
 ⟨8,10,18647,-7008,-809936,59619,653,13391223,false⟩,
 ⟨11,10,15369,-10474,-803424,62639,653,9017834,false⟩,
 ⟨13,10,12232,-13799,-800687,65604,653,8775148,false⟩,
 ⟨15,10,10739,-15386,-796306,66925,653,8803461,false⟩,
 ⟨16,10,9289,-16930,-794819,68289,653,8908488,false⟩,
 ⟨17,10,8451,-17862,-792720,69041,653,9127672,false⟩,
 ⟨18,10,7751,-18656,-790483,69655,653,9403727,false⟩,
 ⟨19,10,7073,-19428,-788224,70247,653,9756509,false⟩,
 ⟨20,10,6630,-19965,-785730,70604,522,10172333,false⟩,
 ⟨22,10,5542,-21241,-780944,71520,522,11787781,false⟩,
 ⟨24,10,4319,-22652,-776293,72571,653,12000511,false⟩,
 ⟨25,10,3696,-23369,-773979,73108,653,12495909,false⟩,
 ⟨26,10,3079,-24080,-771659,73639,653,13004977,false⟩,
 ⟨27,10,2468,-24785,-769333,74164,653,13525733,false⟩,
 ⟨28,10,1861,-25486,-767003,74685,653,14098093,false⟩,
 ⟨29,10,1259,-26182,-764668,75201,653,14993378,false⟩,
 ⟨30,10,660,-26875,-762330,75714,783,15137948,false⟩,
 ⟨31,10,66,-27563,-759987,76222,783,15686667,false⟩,
 ⟨32,10,0,-27919,-761032,76202,1370,17759329,false⟩,
 ⟨4,11,25974,-2039,-814357,52115,1175,47582869,false⟩,
 ⟨6,11,19475,-5477,-815961,58442,653,29093684,false⟩,
 ⟨9,11,12287,-13135,-813359,65372,783,15382718,false⟩,
 ⟨13,11,9180,-16430,-804718,68135,653,11353502,false⟩,
 ⟨15,11,6221,-19577,-801803,70922,653,11173768,false⟩,
 ⟨17,11,4825,-21067,-797325,72146,653,11251408,false⟩,
 ⟨18,11,3857,-22129,-795356,73028,653,11445842,false⟩,
 ⟨19,11,3196,-22884,-793080,73603,653,11729213,false⟩,
 ⟨21,11,2215,-24053,-788187,74412,653,12485280,false⟩,
 ⟨23,11,1036,-25420,-783492,75419,653,13409750,false⟩,
 ⟨25,11,0,-26738,-778654,76283,653,15315149,false⟩,
 ⟨28,11,0,-27114,-769843,76025,783,17793513,false⟩,
 ⟨31,11,0,-29186,-769843,75767,1175,29125261,false⟩,
 ⟨36,11,-630,-29301,-755788,75967,1436,40998472,false⟩,
 ⟨4,12,23104,-4157,-818206,54464,1893,56244619,false⟩,
 ⟨5,12,16451,-8080,-823880,61031,1436,29860006,false⟩,
 ⟨8,12,11051,-13856,-820469,66173,1109,25259123,false⟩,
 ⟨12,12,6402,-18787,-812391,70478,1109,18179394,false⟩,
 ⟨15,12,4915,-20368,-804088,71707,522,22145429,false⟩,
 ⟨16,12,2044,-23427,-804022,74492,653,13931066,false⟩,
 ⟨18,12,701,-24864,-799491,75663,653,13971428,false⟩,
 ⟨23,12,0,-26693,-787465,75934,979,24985179,false⟩,
 ⟨7,13,15127,-8983,-820309,61662,1697,43679935,false⟩,
 ⟨10,13,7830,-16656,-817816,68701,1109,24193623,false⟩,
 ⟨13,13,2433,-22429,-813423,73840,914,17803702,false⟩,
 ⟨16,13,0,-25520,-807045,76015,914,18770117,false⟩,
 ⟨6,14,14631,-12724,-825700,61723,1860,59276372,false⟩,
 ⟨7,14,9206,-14671,-825251,67062,1305,30829970,false⟩,
 ⟨11,14,4304,-19855,-819384,71620,1436,31605876,false⟩,
 ⟨13,14,0,-25099,-817814,75752,1109,26240021,false⟩,
 ⟨35,14,-630,-27188,-754809,74490,1109,70777505,false⟩,
 ⟨9,15,5896,-17654,-823666,69679,1697,41578731,false⟩,
 ⟨12,15,0,-25806,-821730,75317,1305,37622056,false⟩,
 ⟨31,16,0,-25385,-766906,73162,1109,64843535,false⟩,
 ⟨18,17,0,-24588,-811940,73759,1697,56472577,false⟩,
 ⟨6,18,51878,29685,-789432,22392,1436,169104511,false⟩,
 ⟨8,18,47079,24931,-794231,27019,1436,158305988,false⟩,
 ⟨8,19,37683,15159,-802648,35894,1436,169456491,false⟩,
 ⟨7,20,51157,29994,-789174,21985,1436,194427749,false⟩,
 ⟨8,20,45290,24033,-792104,27766,1436,183106082,false⟩,
 ⟨9,25,47117,25615,-794193,16248,914,238235954,true⟩,
 ⟨10,30,50011,32351,-791299,10663,914,272494363,true⟩,
 ⟨11,31,56567,39659,-782785,3500,914,288314458,true⟩,
 ⟨11,31,46591,28179,-792761,12702,783,266664610,true⟩,
 ⟨12,31,55353,38257,-783020,4628,783,287269326,true⟩,
 ⟨14,31,51746,34462,-781732,8063,783,280116327,true⟩,
 ⟨11,32,56046,39559,-784285,3500,914,289680794,true⟩,
 ⟨11,32,52446,35959,-787885,3600,914,280571529,true⟩,
 ⟨12,32,50460,33879,-786934,5500,914,276553889,true⟩,
 ⟨13,32,43216,26259,-791241,12658,914,267604677,true⟩,
 ⟨17,32,38965,20410,-788639,19807,783,258349787,true⟩,
 ⟨11,33,55525,39459,-785785,3500,914,287048435,true⟩,
 ⟨11,33,50025,33959,-791285,5500,914,276432902,true⟩,
 ⟨12,33,41813,25653,-796560,13626,914,266591260,true⟩,
 ⟨13,33,39906,23370,-798467,15447,914,262772718,true⟩,
 ⟨12,34,39385,23646,-801925,12533,914,258967486,true⟩,
 ⟨21,10,6148,-21857,-783275,71000,1631,10652963,false⟩,
 ⟨23,10,4947,-21930,-778602,72029,1827,11568539,false⟩,
 ⟨20,11,2726,-23448,-790613,73987,653,12079395,false⟩,
 ⟨22,11,1615,-24747,-785850,74926,653,12933150,false⟩,
 ⟨24,11,507,-26043,-781084,75862,653,13916543,false⟩,
 ⟨27,11,0,-27302,-779633,76111,1370,19257135,false⟩,
 ⟨33,11,0,-27396,-758095,75595,1077,34780462,false⟩,
 ⟨19,12,0,-25847,-797255,76278,653,14984801,false⟩,
 ⟨22,12,0,-25941,-788444,76020,653,15599364,false⟩,
 ⟨27,14,-630,-26906,-776347,75178,1175,55270414,false⟩,
 ⟨23,15,0,-24866,-788444,74371,522,63035145,false⟩,
 ⟨10,30,46596,27199,-794714,13648,914,248962938,true⟩,
 ⟨15,31,46075,27099,-781529,12530,914,247490516,true⟩,
 ⟨11,32,48546,32059,-791785,3900,914,271952573,true⟩,
 ⟨11,32,43646,27159,-796685,4900,914,258611594,true⟩,
 ⟨12,34,50876,35043,-790434,7542,914,278726955,true⟩,
 ⟨12,32,43560,26979,-793834,6900,914,262934895,true⟩,
 ⟨11,33,41899,25833,-799411,8126,914,261824130,true⟩]
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
def gXT:List gjB:=[
 ⟨9,3,72585,43513,-747187,9242,653,14860728,false⟩,
 ⟨4,4,67564,38909,-766893,14172,653,20531111,false⟩,
 ⟨2,5,64883,36559,-775448,16504,653,6618164,false⟩,
 ⟨5,5,50204,21643,-781316,30925,653,9118585,false⟩,
 ⟨9,6,49064,20920,-771687,31200,653,44188662,false⟩,
 ⟨15,6,31476,3385,-771653,48272,392,4509035,false⟩,
 ⟨16,6,28718,815,-771474,50944,392,4003537,false⟩,
 ⟨13,7,25945,-1255,-785016,53454,653,4228191,false⟩,
 ⟨14,7,25109,-2185,-781936,54204,653,4698030,false⟩,
 ⟨15,7,24280,-3108,-779828,54947,653,4983230,false⟩,
 ⟨16,7,23459,-4023,-777712,55682,392,4832428,false⟩,
 ⟨17,7,22644,-4932,-775590,56411,392,5139032,false⟩,
 ⟨18,7,21835,-5978,-773462,57134,653,5832381,false⟩,
 ⟨19,7,21031,-6876,-771329,57852,653,5842753,false⟩,
 ⟨20,7,20243,-7758,-769180,58554,653,6110932,false⟩,
 ⟨21,7,19478,-8474,-767008,59233,653,6445908,false⟩,
 ⟨22,7,18692,-9403,-764857,59933,653,6796046,false⟩,
 ⟨23,7,17911,-10229,-762701,60628,653,7114454,false⟩,
 ⟨24,7,17133,-11101,-760542,61320,653,7605969,false⟩,
 ⟨25,7,16358,-11970,-758380,62009,653,7777302,false⟩,
 ⟨26,7,15587,-12835,-756214,62694,653,8411134,false⟩,
 ⟨3,8,34327,8300,-806983,45411,653,8757965,false⟩,
 ⟨6,8,29065,2756,-802455,50415,392,5309752,false⟩,
 ⟨9,8,25648,-849,-797061,53574,392,5067418,false⟩,
 ⟨11,8,23966,-2625,-792869,55084,392,4987765,false⟩,
 ⟨12,8,22332,-4353,-791566,56632,392,5007028,false⟩,
 ⟨20,8,15776,-11849,-774626,62500,653,8065924,false⟩,
 ⟨4,9,28921,3221,-810431,50210,653,11450190,false⟩,
 ⟨7,9,23721,-2261,-806820,55152,653,10153977,false⟩,
 ⟨10,9,20358,-5812,-800393,58257,653,6869694,false⟩,
 ⟨12,9,17117,-9241,-797760,61326,392,6723433,false⟩,
 ⟨14,9,15577,-10875,-793426,62694,392,6819178,false⟩,
 ⟨15,9,14250,-12296,-791816,63935,653,6923460,false⟩,
 ⟨16,9,13505,-13135,-789624,64594,653,7156299,false⟩,
 ⟨17,9,12788,-13946,-787404,65225,653,7473514,false⟩,
 ⟨18,9,12083,-14745,-785172,65844,653,7817657,false⟩,
 ⟨19,9,11390,-15532,-782928,66451,653,8185201,false⟩,
 ⟨20,9,10742,-16274,-780639,67013,653,8576647,false⟩,
 ⟨21,9,10324,-16786,-778120,67345,653,9008847,false⟩,
 ⟨22,9,9642,-17562,-775865,67941,653,9430749,false⟩,
 ⟨23,9,8967,-18331,-773603,68530,653,9866128,false⟩,
 ⟨24,9,8297,-19095,-771336,69114,653,10312605,false⟩,
 ⟨25,9,7632,-19854,-769064,69693,653,10768085,false⟩,
 ⟨26,9,6971,-20609,-766788,70268,653,11230388,false⟩,
 ⟨27,9,6314,-21360,-764508,70839,653,11697760,false⟩,
 ⟨28,9,5660,-22108,-762225,71407,653,12168651,false⟩,
 ⟨29,9,5010,-22852,-759938,71971,653,12641612,false⟩,
 ⟨30,9,4362,-23594,-757649,72533,653,13115305,false⟩,
 ⟨31,9,3718,-24332,-755356,73091,653,13764566,false⟩,
 ⟨5,10,24145,-1134,-813249,54379,653,19652098,false⟩,
 ⟨8,10,18647,-7008,-809936,59619,653,13391223,false⟩,
 ⟨11,10,15369,-10474,-803424,62639,653,9017834,false⟩,
 ⟨13,10,12232,-13799,-800687,65604,653,8775148,false⟩,
 ⟨15,10,10739,-15386,-796306,66925,653,8803461,false⟩,
 ⟨16,10,9289,-16930,-794819,68289,653,8908488,false⟩,
 ⟨17,10,8451,-17862,-792720,69041,653,9127672,false⟩,
 ⟨18,10,7751,-18656,-790483,69655,653,9403727,false⟩,
 ⟨19,10,7073,-19428,-788224,70247,653,9756509,false⟩,
 ⟨20,10,6630,-19965,-785730,70604,522,10172333,false⟩,
 ⟨22,10,5542,-21241,-780944,71520,522,11787781,false⟩,
 ⟨24,10,4319,-22652,-776293,72571,653,12000511,false⟩,
 ⟨25,10,3696,-23369,-773979,73108,653,12495909,false⟩,
 ⟨26,10,3079,-24080,-771659,73639,653,13004977,false⟩,
 ⟨27,10,2468,-24785,-769333,74164,653,13525733,false⟩,
 ⟨28,10,1861,-25486,-767003,74685,653,14098093,false⟩,
 ⟨29,10,1259,-26182,-764668,75201,653,14993378,false⟩,
 ⟨30,10,660,-26875,-762330,75714,783,15137948,false⟩,
 ⟨31,10,66,-27563,-759987,76222,783,15686667,false⟩,
 ⟨32,10,0,-27919,-761032,76202,1370,17759329,false⟩,
 ⟨4,11,25974,1304,-814357,52115,914,14645917,false⟩,
 ⟨6,11,19475,-5477,-815961,58442,653,29093684,false⟩,
 ⟨9,11,12287,-13135,-813359,65372,783,15382718,false⟩,
 ⟨13,11,9180,-16430,-804718,68135,653,11353502,false⟩,
 ⟨15,11,6221,-19577,-801803,70922,653,11173768,false⟩,
 ⟨17,11,4825,-21067,-797325,72146,653,11251408,false⟩,
 ⟨18,11,3857,-22129,-795356,73028,653,11445842,false⟩,
 ⟨19,11,3196,-22884,-793080,73603,653,11729213,false⟩,
 ⟨21,11,2215,-24053,-788187,74412,653,12485280,false⟩,
 ⟨23,11,1036,-25420,-783492,75419,653,13409750,false⟩,
 ⟨25,11,0,-26738,-778654,76283,653,15315149,false⟩,
 ⟨28,11,0,-27114,-769843,76025,783,17793513,false⟩,
 ⟨31,11,0,-29186,-769843,75767,1175,29125261,false⟩,
 ⟨36,11,-630,-29301,-755788,75967,1436,40998472,false⟩,
 ⟨4,12,23104,-1145,-818206,54464,1958,52890554,false⟩,
 ⟨5,12,16451,-8080,-823880,61031,1436,29860006,false⟩,
 ⟨8,12,11051,-13856,-820469,66173,1109,25259123,false⟩,
 ⟨12,12,6402,-18787,-812391,70478,1109,18179394,false⟩,
 ⟨15,12,4915,-20368,-804088,71707,522,22145429,false⟩,
 ⟨16,12,2044,-23427,-804022,74492,653,13931066,false⟩,
 ⟨18,12,701,-24864,-799491,75663,653,13971428,false⟩,
 ⟨23,12,0,-26693,-787465,75934,979,24985179,false⟩,
 ⟨7,13,15127,-8983,-820309,61662,1697,43679935,false⟩,
 ⟨10,13,7830,-16656,-817816,68701,1109,24193623,false⟩,
 ⟨13,13,2433,-22429,-813423,73840,914,17803702,false⟩,
 ⟨16,13,0,-25520,-807045,76015,914,18770117,false⟩,
 ⟨6,14,14631,-8964,-825700,61723,1697,54203688,false⟩,
 ⟨7,14,9206,-14671,-825251,67062,1305,30829970,false⟩,
 ⟨11,14,4304,-19855,-819384,71620,1436,31605876,false⟩,
 ⟨13,14,0,-25099,-817814,75752,1109,26240021,false⟩,
 ⟨35,14,-630,-27188,-754809,74490,1109,70777505,false⟩,
 ⟨9,15,5896,-17654,-823666,69679,1697,41578731,false⟩,
 ⟨12,15,0,-25806,-821730,75317,1305,37622056,false⟩,
 ⟨31,16,0,-25385,-766906,73162,1109,64843535,false⟩,
 ⟨18,17,0,-24588,-811940,73759,1697,56472577,false⟩,
 ⟨6,18,51878,29685,-789432,22392,1436,169104511,false⟩,
 ⟨8,18,47079,24931,-794231,27019,1436,158305988,false⟩,
 ⟨8,19,42459,20781,-793956,31118,1175,161071858,false⟩,
 ⟨7,20,67942,46779,-772389,5200,1175,219840098,false⟩,
 ⟨8,20,67856,46599,-769538,5200,914,218151027,false⟩,
 ⟨9,25,47117,25615,-794193,16248,914,238235954,true⟩,
 ⟨10,30,50011,32351,-791299,10663,914,272494363,true⟩,
 ⟨11,31,56567,39659,-782785,3500,914,288314458,true⟩,
 ⟨11,31,46591,28179,-792761,12702,783,266664610,true⟩,
 ⟨12,31,55353,38257,-783020,4628,783,287269326,true⟩,
 ⟨14,31,51746,34462,-781732,8063,783,280116327,true⟩,
 ⟨11,32,56046,39559,-784285,3500,914,289680794,true⟩,
 ⟨11,32,52446,35959,-787885,3600,914,280571529,true⟩,
 ⟨12,32,50460,33879,-786934,5500,914,276553889,true⟩,
 ⟨13,32,43216,26259,-791241,12658,914,267604677,true⟩,
 ⟨17,32,38965,20410,-788639,19807,783,258349787,true⟩,
 ⟨11,33,55525,39459,-785785,3500,914,287048435,true⟩,
 ⟨11,33,50025,33959,-791285,5500,914,276432902,true⟩,
 ⟨12,33,41813,25653,-796560,13626,914,266591260,true⟩,
 ⟨13,33,39906,23370,-798467,15447,914,262772718,true⟩,
 ⟨12,34,39385,23646,-801925,12533,914,258967486,true⟩,
 ⟨21,10,6148,-21857,-783275,71000,1631,10652963,false⟩,
 ⟨23,10,4947,-21930,-778602,72029,1827,11568539,false⟩,
 ⟨20,11,2726,-23448,-790613,73987,653,12079395,false⟩,
 ⟨22,11,1615,-24747,-785850,74926,653,12933150,false⟩,
 ⟨24,11,507,-26043,-781084,75862,653,13916543,false⟩,
 ⟨27,11,0,-27302,-779633,76111,1370,19257135,false⟩,
 ⟨33,11,0,-27396,-758095,75595,1077,34780462,false⟩,
 ⟨19,12,0,-25847,-797255,76278,653,14984801,false⟩,
 ⟨22,12,0,-25941,-788444,76020,653,15599364,false⟩,
 ⟨27,14,-630,-26906,-776347,75178,1175,55270414,false⟩,
 ⟨23,15,0,-24866,-788444,74371,522,63035145,false⟩,
 ⟨10,30,46596,27199,-794714,13648,914,248962938,true⟩,
 ⟨15,31,46075,27099,-781529,12530,914,247490516,true⟩,
 ⟨11,32,48546,32059,-791785,3900,914,271952573,true⟩,
 ⟨11,32,43646,27159,-796685,4900,914,258611594,true⟩,
 ⟨12,34,50876,35043,-790434,7542,914,278726955,true⟩,
 ⟨12,32,43560,26979,-793834,6900,914,262934895,true⟩,
 ⟨11,33,41899,25833,-799411,8126,914,261824130,true⟩,
 ⟨19,14,28221,208,-775887,44410,914,61569808,false⟩,
 ⟨8,16,31570,8347,-806803,43570,914,112329446,false⟩,
 ⟨13,17,24490,1218,-799198,49699,914,104523980,false⟩,
 ⟨21,14,24871,-2390,-776300,48129,914,105835932,false⟩,
 ⟨8,18,39103,16628,-800249,34823,914,137736850,false⟩,
 ⟨13,18,19050,-4083,-805617,54618,914,116047106,false⟩,
 ⟨21,14,60296,32941,-741854,12618,914,146154394,false⟩,
 ⟨14,19,37683,15159,-781110,35378,914,152171036,false⟩,
 ⟨7,20,60642,39479,-779689,7300,914,187528651,false⟩,
 ⟨7,20,51157,29994,-789174,9485,914,153612869,false⟩,
 ⟨8,20,60556,39299,-776838,7300,914,185106786,false⟩,
 ⟨8,20,45290,24033,-792104,15266,914,146484381,false⟩,
 ⟨9,20,48939,27494,-785518,24031,1762,177786001,false⟩,
 ⟨8,23,43578,23396,-796753,27915,914,149448046,false⟩]
end aaa.aeP
end
section
namespace aaa.aeP.gjC
def h4l(dQN:List gjB)(j g:ℕ):ℕ→ℕ→ List h3z
 | 0,_=>[]
 | k+1,z=>
  ⟨z%256,(z >>> 8)%131072,
   h3F j g j g 48 281474976710656 (z >>> 25)⟩ ::
    h4l dQN j g k (z >>> 180)
/-- The first two octal digits give the widths for the two price books.
A second digit of seven indicates that both use the same witnesses. -/
def h4k(twig:Bool)(dQN:List gjB)(g:ℕ):ℕ→ℕ→ List (List h3z)
 | 0,_=>[]
 | k+1,z=>
  let i:=z%8
  let j:=(z >>> 3)%8
  let right:=twig && (j != 7)
  let h:=h4l dQN (61-k) g (if right then j else i)
   (z >>> (if right then 6+180*i else 6))
  h :: h4k twig dQN g k (z >>> (6+180*(i+if j=7 then 0 else j)))
def h3G:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e02e9c53e84032c1590212003a4afa620e80f2a818ca5f79152dad99c0042cc462f7c00edf7bed8cb03ca513d477de45b85b123000e0662950bc03c262edd2fc0f2805f6d11391685b27d200381317a94b00f225a2e07e03c9b17d4244e4589b39b0800e053e8907003cecef0de680f2585f2390f915b78da9b0038600cefa100f54021a61303c91179ca42e43a2c043f800e536093bcc03cbaeda903c0f2305dc0507914d5f377100390693916900f89db9c50003c871743540e4518df9ad400e5a0b50fbc03ea2b0b2ae80f2085c590ff913efdc4ce0039d923662b00fcbb32c3df03c7d16e8f3ee44debb6d2400e97dbb244403fd210c327c0f1e05aed0f7913049f9df003b02116aa4010250f73f9203c73168d33ce44a338dc8c00ef26f5b74c0417ed1be1dc0f1b8597b5fb90c4e1ab08003d7e65cf6b0105919bca6a03c69163283be44669f11f400f7a12571ac043fbc6ee79c0f19058161f791121bf513003f4aecdd880116b103761603c5f15e043ae442a00b19401040d7883f4047c43959ce40f16856f5ce79103f1f16200436f232b760129b2d5020d03c55158bf38e440d932658011b5ae2fa7c04e0019ed2200f14055644df9102b5e9e1004b51a4a299014a5210e56503c4b151d936e4404c3cb540146c7fa07300588addfbe640f11852ef4d790ffb18db7005a3899c9070182234e8edc03c411457634e43f36bf1f8018df7607ac80692a9b587ac0f0f7cfbe0d390f7b72cd8006a78cad9ef01bdfd5dd30b03c3df385133e43ca15e0b401ca297186f0076bea356d4c0f0f7cc61ccf90ed47d0e9007bf010ea6001fc6f2fb53503c3df2a9f32e43a00567c0021be121c890088d961810f80f0f7c8e84cb90df497f8d0081c3568f27020c36d12bb203c4571c8532e4368d188ec023629469a3808d1ab40b31c0f115c55447390d5123e99009b8bb941410263b24243c003c4570dfd31e43393c46bc026d3a38ad7009742e55b3280f12c41a60c7908d402fa100adcc4b87690285a4f82a9e03c4b0ff1a1be78e38
def h3H:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e380d253f6d300b3e609f33b00bd32c7e158044b9063257de43a5df731801bf6d644efc02f981d0dd40112d02868df79197aa096400302d325af500c22941fa37044af1855352e464229833800c1c68ffe08030d2ceedcc4112a8609ad47918aa1101200306bee0a9400c477ab358b044a5181f951e461292856800c19aa7466c0316a9f39a38112806061e0f917e942eeb003064301bf000c6ed2ab1c20449b1811582e45e1bb04a000c197a6eb44032118a7a43c112586028d479172334c8800306de3782000c9bec1ba21044911803150e45af82bd3c00c1fbebb9d8032d8e9a1658112305fefd43916575aee600309c6152bd00cd436b64c20448717f4d50e457bc3d32000c32813b8d4033dbf980608112085fb6e0b90ecbbc8a9003184af963500cf031ffdf10447d17e694fe4546515e6000c5a565067803541fb30e48111e05f7dd3f9149ddc937003224c8521600d8a1619dcc0447317b8a81e45081603d000cc342977540373cd9a53f8111b85e41d3b9139fe79f900342fa6bffe00e2284678cb044691765280e44c74f0e5800d658d0991c03a1e2f62290111905ce2137912d8b3cf600375e5bc94b00f07b8bae3e0445f171177fe44b51192dc00e6b8fa0ea803eabf345fcc111685bb3d33912cc0e831003cb3668c8701076694e27b0445516bc84be44af49348c0102ed6388f4045de7a068901114059e392b912a4662ec00463909cfd7012c2da1ace40444b161a849e44a2925260013584634320051c92d9cde411118d6e3d2791234b2ee500520adfed5201581d8b5b4f044463553548e447797610c015d556bc4f405acdbb6306011118d3afd23911874f954005d5f806e5c0180d6fa22c6044463482e47e444bdb5afc019147099eb40665f63c376c11118d05f91f910d6a8c1f006c5f4fcf8301b5cd17a5880444633aad47e440f4ee38c019f7562718006873fb28d8c1113acceed1f90b15ce3710071916b3e7601b666d672d40444eb2ca832e42b89bf13401edd3f33cb0075b69b061881113ac95f11b90aaea69110087208a3a4401fcb652a0990444eb1e2a46e429ea1860c025418ba301408a559c30ab41113ac5af8c790e6e3c0870091ad3fa3c20225f424abcd0445510f2745e78e38
def h3I:ℕ:=0x38e38e38e38e38e38e38e38e38e38e03c251ee08024d8b38275c02732ca58918133201b42547910062c8bd006bac3cb6c6009daa5ebfe704cc30963651e445990776401251853fcf0027a746234cc132f837d294791bac0743e002a5b92ae0a00a12571039a04cb918a0a52e46d2e387d400a95dbfae000288390e24a0132d0626614b91ae9fbc9d002a540d09e800a2fd49b1b704caf1892652e469c861c2800aa4f75afbc028fcda5554c132a8618f94791a0e77000002a95f6ee9f00a4fe6da20104ca5185cc51e466a65a22c00aa723b881802987c06f2a413280615694791943681d1002aa9c6f4f300a75dd9045d04c9b184e851e4636f6e9c000aafe706bd802a30deba98813258611d94791872dfc6f002ae088c67000aa5a93c97504c91184045ae4602186b7800ac3e21631402b0bfe6adbc1323060e496b9179c4cf1e002b500a4e7c00ae5277846104c87183205ae45cba2d6d400ae97ccee4402c34c2447d81320860ab96b916bf04aa4002c15b43dfd00b3c4fb9cf504c7d1823c5ae459367946400b291c11b3002dcfce81cec131e0607296b915da3b262002d588bfeb600bb5eb4765804c73181585ae45592ebfb400b8e915f56c030122ba81e4131b8603996b90ec0d3d19002fda32f80500c3de9271af04c691807485e4555fc61f000c3e9f28e4c0338120470f0131906000a13915604e72d0032e6e0d4a400d73ccfb93804c5f17f9084e455a7dec6c00d54cc402b4038a8503185c131685fc7a139156184f610038c9bc728a00f0dcff7f5e04c5517bef59e45521e9ce000f65dcc7824040bea9f7e78131405d8f96391504be7650041b28ebab50112266ab08804c4e7704658e4391f69a2c0118a3d37a5c046a14d2111813139da88d5f91451dc38900498192d10d012e35400b7004c4e763e256e44fdc8b0980138bb11509804fb38756a8413139d760d5b9139b7f59c00538161980301518763c1fa04c4e7570456e44cfb8b4dc01666aeb6c24059b241a5ca413139d418d57912e18e3c60060a24ef3da017f167dbd9504c4e749a947e448fa27c6c016f66abeeb005a9430f202c1315fd0b2157911e3c756000630908ccda01822ad43a2704c57f3bbd55e446208dac401ad7c5468a8067635d0e0bc1315fcd2515390c242a0f900763004e7a601b70d58027404c57f2d4146e442bbf527401cd29ae5d0806c6ad5598ac1317c497415391052e251f007e3684444101d395bd3ba304c5f11e3053e78e38
def h3J:ℕ:=0x94b22911c010dd07a4518011090da35dc954b01f48547924a9674290044a0b4054b0044a9e8234c2552707b1d51e78e38e38e38e38e38e38e381155e898a0072726bc3bf00842cbb04f1054d70800e52e446a48d9e8019172bf41cc021365a63fbc15348248c94b91268c464e00504155ef6a00858c78e8fb054cd0b79352e451ac6609800c920e4231002196774cbec153204a5214b91de44fcd10025c2af0e8e00881ba9feb4054c318ec152e47604a68a40097042a073402236a58f060152f86393d4b91d1cf63a20025c0d472f40089a157a32a054b918ddd52e472deaa45800970d2f083c0229d272b7d0152d0635ad4b91c513ae8e0025c9399ef3008b5791b111054af18cf952e46f4e56a800098377b4db002313090ad64152a8628454791b6b0259500261efb55f3008d5ec67821054a51899f51e46c048f5d40098dfda8ca8023a4a8ce2a815280624b54791a95eaaf600265ae013c1008feffb907c0549b188bb51e468a518ecc009a27afc0140245ff78da70152586212547919bb248110026c7acb5fd00934cd41f9405491187d75ae4652dc8338009c5c13cdb002558b00ed101523061d956b918da19c3800277b32fa530097cf1036fe05487186f35ae4619c12bb8009fdfd607e4026a874e08ec1520861a056b917f219c22002892050dd1009def25a5590547d1860f5ae45e1658e2800a544bdb7b802875411899c151e0616756b9178b5d5bb002a51b2d53100a6a7333605054731852b5ae45e48175c800ae2b8d32f402b18a775e98151b8612e56b91799af460002d0ae7ba6a00b34209b14a05469184475ee45e89fdc9c00bb9314c70402ee5267e2501519060f557b917aca3ec4003132af02db00c5c73c00f30545f183635ee45ee15093c00d0667c17840349ce2c3e101516860bc57b917b13d427003719db82cd00dfc723779a05456b827f5ee45dff77ad000e45017597003a5cb47603c1515ae08357b9172ff3935003bd42922a600f40d0a340605456b7db15ee45b4c2843000fc8e4c311403ff10d293dc1515addea17791675285ae0042da989223010ccd41933205456b717f5de45858db5c8011c2f637760046d82ae38c41515adaccd77915b62d386004bcddea102012bc39fb7d005456b64c356e45554692280144f04764bc04f92eea083c1515ad78c573914f32bcee0057780a85c901536434851005456b57835ce4511b60b9c0149dd7ff07004f8c72f5e1415184d42b157913e78ece70058b4600fb901526f03b4d605461349ae55e44e1b65248017fa9a630fc05a61e2325b415184d0a096f91324d2df500684fa765aa0184156e108d0546133b2c54e44a833f8d40197fb3cb6bc05dd8d8449dc151a44cec5539e38e38
def h3K:ℕ:=0x38275cc799f003b27e51b48003c2c9b341625d270833052e49d05dba7800e5e2b738cc00f23d9258c09748821cd9479272cc548b0037a5ea7216003cefd3838925d1d08bd051e49ae8fe07000dfaf8b905400f541783a2c9746022c914792629f985a0038dde0b5bd003dae0656a625d13088c151e49664d3dd400e75d0dfa2800f82d36a89c974382197547925085da37003ad592280c003e6599091c25d09083f951e491dd3b6d800ef730e9fc800fb04c3e040974102065a3c91dd3b6d800ef730e9fc800fb04c3e040974102065914923e5e44e4003ce9daaf60003f1992bfc225cff07f3244e48d5104ffc00f801f3662400fdca26be8c973e81f339f7922c2887b7003f1ea0b72c003fc9fe18bf25cf507a6b7de78e08b297f7fc00d95e7fd4b401032b21e47497398239b5f79141af36060050a096e62a00718cd7e39e05ce10a74295141af36060050a096e62a00718cd7e39e05ce10a7425f2451ec8c8e8011b7fde9d5401c86fd242c4173702fa2a4851ec8c8e8011b7fde9d5401c86fd242c4173702fa294c9155627bf50038eca52f170072b1d35d7305cd70ee4452e45af143d7000a764d37c7c01cd5150f95c1734851bc94b920248b8c300220919ea9d0074a233ce4b05ccd1937852e47efb0d488008827b8de9001d50dac5ca01732064c194b91f57f957200220cbdda950075ed8f1d2705cc31929452e47bc08e4800088497aea6401da8ecc49b0172f8648894b91e873756500221b89345f0077689a906405cb9191b052e47874a51600088a593a99c01e10260e188172d0644f94b91db1ed3e100223d05c0d700792fd427e505caf190cc52e454ed3b7e4008abc7ccd4001e5b9374380172a8637918f914e2ee86d0022d3d53fdc007a9617f4b805ca518d7283e45226d568c008c0c472ec801ef9a5c7d6c17280634020f91be23879d0023188cc64f007e46bc071e05c9b18c8e86e46dc2460a0008d86e596e00200212512bc17258630714791afd607cb0023bbe7173e00820cd0dd2705c9118baa86e46a22457080090a7e457e802117fd3ddf81723062ce21b91a120e62d0024af7306cf00870fffd0fc05c8718ac686e4672402cfc00955af70ffc0228f3c8088417208629521b919ce3527600262ad76abb008e0a5c98db05c7d189e25ae46750e1ecc009ca7a698f4024a002ecfd4171e0625c16b919db2536200285db2c1520097c49173f205c73188fe5ae4678c6a5d800a74bfc2c5002782a6c1334171b8622316b919ec3daf7002b9aeb152600a595ecbbf905c691881a62e467daeb30400b733141c2402bb0bc2210c1719061ea18b91a02c7547003089293de700ba12b6396b05c5f1873662e467482cbe400c8823472b00305aebaee181717be1b118b9199f775ab0033d38a3c2600c94b829c3405c5ef865262e465b278d6800d6c588b3800347b978237c1717be17818b919397e1d40037c022f7f600db70164abc05c5ef856e62e463f9f497c00e8a13aca180397ba6a18241717be103d8b9189caf8ba003d88dce7cd00f18308d86f05c5ef7df962e460e6a4f5c01055823a49003f9afa50eac1717bddef58b917d550d5b0045a3b44ad1010ce31d52b205c5ef715861e45dc020770012a1e12b4740474bfbb13ac1717bdab5987916b6b2f6e004623bb93fd010aee67ed3705c6a7642c5ce4594fc70c8012bd70c4bec0469475c222c171a9d755583915f0436220050735906c4012bad110c4305c6a7566255e4562a3bea8015b1bab223404fd7c05655c171a9d3cc583914fd0e8c90054a7400e1401345fcc4e4405c73147d35fe4525e41268016ddde6e0c405225a522048171cc50115539e38e38
def h3L:ℕ:=0x38e3829146daf4003442fe1c960035ac92e24d2651d088e652e4a3994513c00cc0cc4d2c400d7d961341c99460231294b928bd3b13e0031a96c2c7500363e2f19c5265130902152e4a26800a0800c0d611a20000da17850eb499438252054b9287d61a24002ea4cfed1d0036cbc4471b265090998351e49fd1274bc00bc38c660f800dc49cbc47099410260094792755f2746002fdd83400800375745724e264ff0953651e49c79ffdd400bae547df8400de74e3c0c8993e826349479268ba6bb0002f4a81c6100037e2809365264f5096c551e49fba76fd4009ca7a056ec00e0a62012bc993c02dc1a3c9fba76fd4009ca7a056ec00e0a62012bc993c02dc1914928b44badc00229b12983c003872d4e6c4264eb0cfeb44e4a3ef899c400805e9f3ca400e2f08b6b6899398382d1f792962a017a001d69f72925003908124628264e10f5ef7de4cc2aa0bdc006a101ca1d400e62d15cee0993704462df7935c1cfa8800177751fc2c0039f44bba19264d7136c17de4e5b74ccbc0050e0721afc00e9b7fbc3b0993485ada513918f65b903001f1352c0eb0065cc8f1a69064cd1974b63e46277d3eac007c700c33140199a23f582c1932065b658f91844fb174001f283ed456006712213aaa064c31966763e45fad67880007ce39ff21c019f31843178192f8657d61b91fec1fca7001f361c4271006926ade31b064b91958352e47df562260007d479e980801a844786dc8192d0654454b91f0d5a2e3001f754f08c8006b18419787064af1949f52e459d613f90007fb167a2b801ae9d8e58e4192a8646dd8f91e123b5e2002008d95dc5006d8f7060a6064a51914565e4767a50d3400813128736801bc35768538192806434d9791d297bf0700209dd033450070c01222e90649b1906165e472cb83abc0083fe92bc4401cac078f94c1925863fbd9791c3ab019800217478b4f80074e7ea0db20649118f7d65e4705543fc400881db8628001de17cdef801923063c2d9791c19de06e0022b9e9bdff007a941d682d0648718e9965e4707ca8e3c008e36fc4d5001f87b598448192086389d9791c254c2b5002489e03107008240530ccd0647d18db565e470b1788cc0096dcd61ab4021c690c1cd0191e06350d97914621d21c0027522ad500008bbc828f910647318cd187e4517f1e0a000a435e46cf80249f3f3a6f0191b86317e1f91c4884233002aef7e94cf009c00fb52620646918bed65e470b35f8f400b287294b6c028c4056b50c1919ce2ded9791bf95375a002dfd0c678100a90b528ac60646738b0965e46f163ec9400bddd7929b402be331d2f681919ce2a5d9791b918b352003114adabd600b6a5b7f0920646738a2565e46d751233c00cb6687d84002f9a9b9b62c1919ce26cd9791b28ba3bb0034cbb612d700c6f2d52733064673894165e46bcfaad6800dbc5765a2403416cfc3e8c1919ce233d9791abed460e00395249bcae00dac57c3b7b064673885d65e4697d2f0e800f2bb86ffac03992ea6cd541919ce0c2d8b919f6cfa8100409ccc25d500f3285d04ba0646737cb165e46634ece2801144197a034040667150a741919cdd8dd87918cb0c3fb0040870c48a300ef3ed5383706473b6f8d64e4618f37130011360c5e1d003f27d428bac191ceda2e193917fb2bc710049bfa2c72c010ba3c03c8206473b61bb60e45be403580014d56bddcd40471656cd54c191ced24f56f9156a9759b00583c74cc3f0110a632b76f0647d1263253e44fe87d44401a3e996d0bc0485515da8a8191f440d9d4f9e38e38
def h3M:ℕ:=0x38e38e382a8cd9d1e002f1a87495e00300c301a4d26d1308c5352e4a9290dfb000b8dd06002800c115125cb09b43823bd14b92a0af8e51002d421b522200307d888e9c26d09091e752e4a7403397400b0ebf782d000c2dc2825e49b410254f14b92999855cf002b1fffbe7e0030f019d26626cff0990052e4a5a0d2cb800a7c51b67dc00c4aa1f45f09b3e82751d4b9293cd9e870028ad3109ef003165cac37026cf50a22851e4a4607c848009d4b9d413400c68759f69c9b3c029ef947928fb615e60025e19f522b0031e0a345c926ceb0ae3251e4a39ed95e800915fff6e5400c886f4e2209b3982d6c547928deeec440022b4fb52f200326635ea8c26ce10be7a51e4a38bf5ea00083ddb3d2f800cabb45ff089b3703237d13928f681e65001f1dca6bfa0032fc8503b326cd70d55244e4a474e6adc00749a09ccd000cd41e7337c9b348391c9f79295bdf60d001b101785a80033ac278a8f26ccd0f7237de4c968b81a000633b8f9bbc00d0ea3045709b32043afdf79347149f160016711112280034b9546b9f26cc312d627de4dcb64d66c004fb1329cf000d52ec68a589b2f855a55fb93adf912b700113d4a81500035f8154ec726cb9190b251e461e70256c007498d11e4c0179e0f4c6a41b2d0663918f918197e6cd001d5a55957d005f9714b73d06caf1987263e45ebe3cc40007714326350018368030e541b2a8656298f9174dde668001e0fb4c8ca00624715c05606ca51951866e45bad381c800799fe57204018f9165b6141b280652999b91687e0970001ecff553b70065b975760206c9b1943466e459f71cff4007d4c08963c019f7f1ff55c1b25864f099b91e6f0f955001fd2d0e100006ae8429e5d06c911935065e479ce3c4200082164aed3401b713de41f01b23064b799791e78d3a07002157d073900071123dc22f06c871926c65e479fbceadc00893fb4cdac01d39cca1ffc1b208647e99791e860919200237618f6050079616d925c06c7d1918865e47a38c8280009353cc231801fa9d5b43341b1e0644599791e9791bc600267a7c27530084eb92ef0906c73190a465e47a434604c00a0b3722944022dce41827c1b1bde40c99791e5c52ce100294810075700901ab01f0b06c6f78fc065e4789e6823c00a9e9cb9f70025484ee02b01b1bde3d399791df2a5ff3002bc6b47048009a9265cd6f06c6f78edc65e476f5d5d0c00b4bfd533100281eca509401b1bde39a99791d8807210002eb9cc412600a6ea8fb5d306c6f78df865e4754966cf800c1a1df888402b7c8de1e7c1b1bde36199791d1c6bcfc003240e728f900b5a6c5992706c6f78d1465e47398f02f400d123c089c802f8827e82341b1bde32899791cafc8f2a0036877c211800c77cc036f706c6f78c3065e46dbefa89800f4ed4041dc03466f0b748c1b1bddbd158791c18537ec003c75ff490900dd62812f1f06c6f786b865e4492ef9fe00168e1851c6403a05251b6f01b1bdc3e22405be4bfef0013b29c43d700331fddc4adc1b1f3c3e214c911a4c36b800573264f31b00d623a41e3c06c7cf00069011a4c36b800573264f31b00d623a41e3c06c7cf0006532445d9ccca0016f3876661c03872585a6b01b1f3bf9da4045d9ccca0016f3876661c03872585a6b01b1f3bf9d94c910bdabda8006dc9632bf300eebc90d87206c7cede409010bdabda8006dc9632bf300eebc90d87206c7cede40532440d1fd27801fb3828222403f5491708a81b1f3b28054f90fdce1dc0008ca292d87f010dd5eaf39906c7cec03d53e78e38e38
def h3N:ℕ:=0x38e38e38e382bcb5935f002b3b8ab4ee002b3c23433a2750908dce52e4adce8ef2800aa9e62e54800adb758aa789d41023e8d4b92b1e550e5002a07d048e5002ba03b21cf274ff091b052e4ab2db03fc00a572b1997400af5253b2909d3e824ff14b92a7b505da0028a595d981002c0acbabb8274f50968e52e4a8b983a88009f863eb3cc00b10c8d57b89d3c0265c54b929e4d0564002710bec71e002c7ef1b3b4274eb09cb152e4a67cc47000098c986b7d800b2f955823c9d3982816d4b9295e075c5002545d29e8b002d023ccf56274e10a48151e4a486993ec00912a61b60000b52df30a409d3702a4dd47928eb191f200233feb29ee002d9b0fb332274d70ae9751e4a2eb32508008894d032ec00b7c8533f189d3482d3014792892170410020f91d0975002e51d76f85274cd0bbdd8f2892170410020f91d0975002e51d76f85274cd0bbdd4524a1c90e84c007ee9f507bc00baeef35bcc9d3203108d139285caa7ef001e683120c6002f315a7ba2274c30cdd67de4a14ecad2800740120aa2800bed1d914489d2f836555f792859bd1ff001b80dcfa5f003047032de0274b90e71f7de4a1c9926f400679e15964c00c3acccf4cc9d2d03dfa1f7930c25b1f70018292c286f0031c7830f60274af10cb57de4c970513a40059453ba2e400ca8c30200c9d2a849c2df7934a2bef520014559f0c8b0033a18d3b81274a5149727de4e10fef6a80048c7baa3d800d347e1266c9d2805e145139188ceac62001d6a45218d005dad1143080749b1980766e4621819e300078115d8470017ffc3a71d41d25865e559b920d68154b001ea1af7fed00631f35983f074911972367e4836e6ea60007dc56823800198d00f41101d23065ac59f920e1962f4002064b0db260069c36bae55074871963f67e483a2296e000860cfbf60401b79e2bec181d208657359f920f0959f10022d6b944950072c20ed3a00747d1955b67e483e768d500091af70787c01e1fc6c54601d1e0653a59f920c915ff000256759b3b2007c648ac78907477b947767e4824d6bd8c00999094bce402016de273a01d1dee50159f9205d6982c00277495d82400849fa7854f07477b939367e4809d024b000a26b3bf2680224e6ae911c1d1dee4c859f91ff0df0c00029d9513414008e336abb7607477b92af67e47ee90f2dc00accbd91b68024e611899c81d1dee48f59f91f836da51002cab0d645f0099756ee41407477b91cb67e47012545dc00e590d12ddc027d938097e41d1ded03796f91539c1217003e9282943e00a59a13032307477b313d911b28ff19d003e6ff24c7400a645adc87007477b313d53245369edc24010db91814e402b4c092a2e01d1dec975e4469ece1f0c010d2ef7af9c02b763734ac01d1dec975d4c91bdec66bd003e9e58d3a200b682c2f9e407477b4a365be44e60248d4015e3c86fddc02faf84c12f01d1debd12e444e60248d4015e3c86fddc02faf84c12f01d1debd12d4c91347a8dab005e62d05c6f00c9032d48fa07477aecf5901347a8dab005e62d05c6f00c9032d48fa07477aecf5532449efae40c01770379f60802e5880da5c01d218b660a4049efae40c01770379f60802e5880da5c01d218b66094c9122949c4900656a5c2bb800c2a3d472dc074862d16b90122949c4900656a5c2bb800c2a3d472dc074862d16b5324462f565f401d635ce58c003338752c9081d218af12a40462f565f401d635ce58c003338752c9081d218af1294c91161864ac007bae9805f600d851fa03e2074862bb97901161864ac007bae9805f600d851fa03e2074862bb97532445998137001f4884b9d140394890877041d218b0cd54f910bf4fab10081bf70e1b400d9d9313441074910b1175fe78e38e38
def h3O:ℕ:=0x38e38e38e38e38e38e0ae605258c009d5cb3f06c009f4b1b437c9f3c0246394b92b306b8330026f4e9ffdf00280f64e9f127ceb0931d52e4ab2a57ab4009a3204942c00a142dc90f89f398253714b92a66b6e4500261d53f4030028979b0a7127ce1096d352e4a8132651c00969ea02c2800a393c1c4749f3702641d4b929a57277d00252ac818fc002939b307b627cd709b8252e4a5230385400929a383aac00a65bf821249f3482793547928ef22eb000241a3c69ca0029fe070d6227ccd0a17551e4a26364e6c008e15ff7b1c00a9c088257c9f3202941d47928467b3060022e76d2403002aeec2997c27cc30a91551e49fe2380700088fc787eb000adee1262d09f2f82b6d147927af8367d00218bb512f7002c18450dd127cb90b2fd8f27af8367d00218bb512f7002c18450dd127cb90b2fd45249db0d05e800832f8a4ed000b31cd9fa049f2d02e445139277f61563001ffe686fee002d8fbbcebc27caf0c0317de49f7d0b288007c8776fc2800b9d3034e7c9f2a83224df79284dfb82d001e3478539e002f7666fb7427ca50d26b7de4a338bbb380074d0d7f1f400c265640bf09f28037859f79296362c46001c1eb97f5c0031e34a5c1227c9b0ec127de4a8479c33c006bc5fac42400cd6d062b949f2583f42df792adf7fa980019a919391d003509fe4aae27c91111fa8f2adf7fa980019a919391d003509fe4aae27c91111fa4524af50a4990006107ea5c5800dbea311d249f2304b11e3cd82cc887c0060d39ceaf400dcd8b9273c9f2304b11d149390c775260016a67904eb00398de62fda27c8714e1a54e4f33a9b3040053b85bf7b400f14b1519c49f2085eb960b92f1432bca00143275add7003e202def9e27c7ff992e87e48c261fab0008beb4798f001bed707d9081f1ffe62f19f922d2888810023dde66b2400731e244c6907c7ff984a67e48a6d58a74009347097cd001db170dff501f1ffe5f619f921b652c22002759880a3e007aa477981707c7ff874667e488b152760009bcc55a53c01fbb9c192dc1f1ffe5bd19f91fcc59947002da6e47da100834cf3f0b407c7ff63dd64e45f3eb7ae800c9fb27d9d0021e8945d5981f1ffd2e9a507a1f7871c00c99424199802208d81cef41f1ffd2e997c9167ec6a8e003f58d2f724008ce5bd36ba07c7ff0f2694167ec6a8e003f58d2f724008ce5bd36ba07c7ff0f265f24596e7295401044fd13034024ac41152b81f1ffc448250596e7295401044fd13034024ac41152b81f1ffc44817c915f2fb892004651b394db00990080d5be07c7ff05a29415f2fb892004651b394db00990080d5be07c7ff05a25f245590d872c013962e7bf48027f9f7177481f1ffbcd5a505590d872c013962e7bf48027f9f7177481f1ffbcd597c91506084b400549522c09f00a7812fef1807c7feea56941506084b400549522c09f00a7812fef1807c7feea565f2453503845401627a3d51a002bf9774df381f1ffba54a5053503845401627a3d51a002bf9774df381f1ffba5497c91473f20e2006063b7d82c00b92f3514c407c7fee01c931473f20e2006063b7d82c00b92f3514c407c7fee01c5f2450213f10c015f3e3088f402a6a851fa381f23db7e364c50213f10c015f3e3088f402a6a851fa381f23db7e357c913d67853c005c1def11f000b1ea9c674507c8f6ddf19313d67853c005c1def11f000b1ea9c674507c8f6ddf15f244b856d6ac01c60abfe36c02ebfa1adc441f23daed05a39131f2ccaa006d4adc030500c520d1fdb807c8f6cc0f69e449b0f2aa402035fc11d5003417bf329f01f23dad4d5a391215d5d90007b6a3bf50700c532dafca307c9b0b19b68e78e38e38
def h3P:ℕ:=0x38e38e38e38e38e38e38e38e38e0a96b5c89c00963647d194009817c7f3cca134824b1d4b929e40edd700256e9edf34002674db0da7284cd0942d52e4a5bc40718009536e555f8009bbdc03184a13202571d4b928fbf3d5e00252a9fb89d002777274e62284c30979c52e4a22b352bc00941546475000a036d12c48a12f8266cd4792891f8d400024ddb74f0b0028babfaffd284b909c2c51e4a2d0e2a4c0092cc6b848800a5f27bdb78a12d027c1147928dc8be4b002485984879002a55355fbc284af0a24351e4a43012d7c0091532360a400ad1fda78e4a12a8297e947929432db3f0024205f4185002c5909f095284a50aa3d51e4a60dddd68008f9e1b37bc00b635e16784a12802bc9d47929ce0ac6b0023aa333484002eeb6c96f02849b0b4d58f29ce0ac6b0023aa333484002eeb6c96f02849b0b4d54524a89235cf4008d9ddbe09000c1ea0c30c8a12582edc23ca89235cf4008d9ddbe09000c1ea0c30c8a12582edc11492a88dbf1d00231ed4ed040032443c9741284910c3298f2a88dbf1d00231ed4ed040032443c9741284910c3294524abf5161a0008b3dadb3f800d152629484a1230331063cabf5161a0008b3dadb3f800d152629484a1230331051492b78c69f300224177358d00367aada8b1284882d7648f2b78c69f300224177358d00367aada8b1284882d7644524af6bcd85c0083a7f384ec00dfddbd53a4a1220b96623caf6bcd85c0083a7f384ec00dfddbd53a4a1220b96611492c4bba4e6001f8188cc3b00398d89009f284882f5fc8f2c4bba4e6001f8188cc3b00398d89009f284882f5fc4524b3369358c00781ba735a800ecfe037ce0a1220c245a3cb3369358c00781ba735a800ecfe037ce0a1220c24591492d63f1a25001c78b0cfeb003d10339f5d2848831f9b8f2d63f1a25001c78b0cfeb003d10339f5d2848831f9b4524b84aa36f0006b55332c7800fc0baadbe8a1220cea1248e560a2530006b152b2d8000fd353fb050a1220cea114c92d1242a5e001d30c4ec2e00411220799a28488327f98f2d1242a5e001d30c4ec2e00411220799a28488327f94524b084a6400007ebd8dcf7c010d26ade71ca1220c5e4e3cb084a6400007ebd8dcf7c010d26ade71ca1220c5e4d1492bab7f8c700210a87caa60045b004398d28488313e48f2bab7f8c700210a87caa60045b004398d28488313e44524ac981b274008aceebdac801211eacbaf4a1220c3a8a3cac981b274008aceebdac801211eacbaf4a1220c3a8914917f2c717e003eb782bcfc0082e5a4885108488309f567e45eb3cd8f401077e49348c0220d80a955421220c1732585eb3cd8f401077e49348c0220d80a955421220c1731a89170714ae40049f9b30229008dfcb5afb3084882f10596170714ae40049f9b30229008dfcb5afb3084882f1056a245abd3a7b8013c3782a01c0251405e0b5821220ba7e2585abd3a7b8013c3782a01c0251405e0b5821220ba7e1a891666966a10053d047e599009b40a1e0c1084882e57a961666966a10053d047e599009b40a1e0c1084882e57a6a24580f5da50016afffa9e6c028b8b81a6c421220b7315a79157541de70054904eb97300953ab8709a08498ad75269e454aafda940167e7266828026fd25eba2c21262b482da7914ec4787b005f1c015c3200a35658669e08498aceb869e452a8c6b3c01943df2902802addd1c5c7c21262b2b5da7915568712c0059fe61170200b47e2a035808498aef226ae44e4b3bbcc02056fa0d55c02f9a311610c21262ab48da39e38e38e38
def h3Q:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e0ab870d508009a8d9e66f8009b3d5a726ca32d024b094b92af45afd20026e48d905a0027b4cf675f28caf0946d52e4ac311eec8009caa0231a800a2d8a54198a32a82598648ac311eec8009caa0231a800a2d8a54198a32a8259854c92b2a065e3002776633d9f0029d7eebb4c28ca5098a7922b2a065e3002776633d9f0029d7eebb4c28ca5098a75324ad39fea14009f230cb94000ac7ea234e4a328026d354792b7ae419e0028224bf62d002c94251b6028c9b09e6451e4aebf559cc00a2110b03bc00b8f7616da8a3258287fd4792bef34bba0028ef9b81a700302760341a28c910a638922bef34bba0028ef9b81a700302760341a28c910a6385324b0355291000a1cb76b72800c5f1a50808a3241ab08a48b0355291000a1cb76b72800c5f1a50808a3241ab0894c92c2a5f4670027cd1159ab0032c87301d028c906b2c3922c2a5f4670027cd1159ab0032c87301d028c906b2c35324b132c7b44009c7e09920000d0a5b5d254a3241ae81a48b132c7b44009c7e09920000d0a5b5d254a3241ae8194c92c74d70e400266963fa2c0035a14521e628c906c203922c74d70e400266963fa2c0035a14521e628c906c2035324b28d343780096a963cf6c00dcc894c398a3241b2b5248b28d343780096a963cf6c00dcc894c398a3241b2b514c92cd8c77810024e1776dcd0038de7d44c928c906d49b922cd8c77810024e1776dcd0038de7d44c928c906d49b5324b458a65c00090391aee0400eaa43b8b40a3241b7dfa48b458a65c00090391aee0400eaa43b8b40a3241b7df94c92d5c60c8700232faf8090003c94f84dd428c906ebaf922d5c60c8700232faf8090003c94f84dd428c906ebaf5324b6b27dc3c008913108f5800fa971d3238a3241be5aa48b6b27dc3c008913108f5800fa971d3238a3241be5a94c92e081631400214cb6b51b0040df89c36e28c90708f8912e081631400214cb6b51b0040df89c36e28c90708f85324b9c218e68008118a6a850010d1b99cfe4a3241c6ae644dff4d66c00080e79f94bc010df1add008a3241c6ae54c92d1cb412500244d086a720045d99d043128c9070286912d1cb412500244d086a720045d99d043128c90702865324b0cab004c009e324586cc012297eb66f4a3241bd36e44b0cab004c009e324586cc012297eb66f4a3241bd36d4c92da4d2c0d0023234250c7004bbb842e2928c9071fa491378671df800231440c6de004bfe3272dc28c9071fa45324b551717b80091ac677d64013c430b744ca3241c807a44dd036bbbc00916c88423c013d5ff0439ca3241c80794c92adc6d7ea002dc5ca4f200052abd2f3d628c906ec4d912adc6d7ea002dc5ca4f200052abd2f3d628c906ec4d5324ae01ffc680090e39ffba8012e53867cc0a3287c416644d1be55cbc0090b134ff88012f2fdcfe1ca3287c41654c92a77a16c900281c0fccfb004ec00946c728ca1efe129032654236d002810acf276004ef037f8d528ca1efe125324a2fb9323c00be7b4d13e80148c8d953aca3287b739240a2fb9323c00be7b4d13e80148c8d953aca3287b73914c916aebabb60056f4c87c9f009694911f2708ca1eda899b16aebabb60056f4c87c9f009694911f2708ca1eda896a2459c373c04016f1acf32ac0277766558bc23287b5eca6c59c373c04016f1acf32ac0277766558bc23287b5ec9a8918918726e005942c9306200777cd751cf08ca1ee7e69a15e26c3be00777b073408008ec033d0e408ca1eac4499143381b7c008ebfdcf05800a5da71d18c08ca1e8fc06c16a9cabfc00594b73760700a5e893ee7008ca1ee7e66c645e9b7de740172fc7a3ca801c1a1980e44232bc3422660566100fdc01c1a0fa51300219c931f92c232bc2adf25c4fb8358880219c7ff356c0271792186c8232bc23be1ac574342bc00173157e22ec02719b360998232bc34225ad9e38e38e38
def h3R:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e382dd80ec1b002a8c788a19002abe0ff3a92949b094bd922dd80ec1b002a8c788a19002abe0ff3a92949b094bd5324b79775f8000ab4eab0cb400b06480b950a5262a5f0648b79775f8000ab4eab0cb400b06480b950a5262a5f054c92de12ac6c002a9c2df900002d2d0d88dc29498a9b8c922de12ac6c002a9c2df900002d2d0d88dc29498a9b8c5324b77c247e800a988f7524800b944ec817ca5262a7e6e48b77c247e800a988f7524800b944ec817ca5262a7e6d4c92ddfce0bd002a259ea452002f870cf79e29498aa3f5922ddfce0bd002a259ea452002f870cf79e29498aa3f55324b78d76c7800a7992af1dc00c3403f4998a5262aa28648b78d76c7800a7992af1dc00c3403f4998a5262aa2854c92dea2b40e0029a3fa181f00322dffd66a29498aada8922dea2b40e0029a3fa181f00322dffd66a29498aada85324b7d17223400a579b8b46000ce8b332210a5262acc5248b7d17223400a579b8b46000ce8b332210a5262acc514c92e0213c36002915b2aca6003530a2ccfa29498ab8ef922e0213c36002915b2aca6003530a2ccfa29498ab8ef5324b84f5ebf800a32379556400db67d50ae8a5262afd2648b84f5ebf800a32379556400db67d50ae8a5262afd254c92e2a0423a0028784bdfe20038a18840e529498ac62e922e2a0423a0028784bdfe20038a18840e529498ac62e5324b9132eef800a08d52274800ea29f3df98a5262b36c648b9132eef800a08d52274800ea29f3df98a5262b36c54c92e649e3270027c9dc1c1d003c9862f0b429498ad5e5912e649e3270027c9dc1c1d003c9862f0b429498ad5e55324ba288f5ec009dac6090d000fb3d2e4f8ca5262b7b9244ba288f5ec009dac6090d000fb3d2e4f8ca5262b7b914c92eb595c950027074962b4004133dde09d29498ae8c6912eb595c950027074962b4004133dde09d29498ae8c65324bb9b11bec009a82a521c4010f2dca0184a5262bce6a44bb9b11bec009a82a521c4010f2dca0184a5262bce694c92e76a03ef002861a80dd200469a30c03329498af142912e76a03ef002861a80dd200469a30c03329498af1425324b7dc422f800aa0af23ec00126a2932240a5262bb69a44b7dc422f800aa0af23ec00126a2932240a5262bb6994c92cee37f7100271751f5c20043551dcb60294ab2ea6d912cee37f7100271751f5c20043551dcb60294ab2ea6d5324b8b67b658008d2deb233c011803c058a4a52acc36e644b8b67b658008d2deb233c011803c058a4a52acc36e54c92c3727e42002a3b2c65d10048dcc7500a294ab2e81c902c3727e42002a3b2c65d10048dcc7500a294ab2e81c5324ae39d883400b4e88cc948012ff5f62d7ca52acb820e40ae39d883400b4e88cc948012ff5f62d7ca52acb820d4c92cd5c49ee0028c748dc32004f6de86378294ab30417902cd5c49ee0028c748dc32004f6de86378294ab304175324abe8c61cc00c3359c553c014c99e25b40a52acb845e40abe8c61cc00c3359c553c014c99e25b40a52acb845d4c92bc13c4df002e21b6a52700574706bc4c294ab2f95e902bc13c4df002e21b6a52700574706bc4c294ab2f95e5324a5e7150a400ca18b3cb0c01474fecad58a52e434b5d4f9e38e38e38
def h3T:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e0c0e8c89b800a9de81848000adff272a7ca7283a6d5a48c0e8c89b800a9de81848000adff272a7ca7283a6d594c930294feea002a7ef6e5b0002ca1c5191629ca0e9e8d9230294feea002a7ef6e5b0002ca1c5191629ca0e9e8d5324c0697490c00aa1a5ff11c00b755be4ec8a7283a87e248c0697490c00aa1a5ff11c00b755be4ec8a7283a87e14c9300d93db7002a8eacd7f8002f1c59b46829ca0ea59b92300d93db7002a8eacd7f8002f1c59b46829ca0ea59b5324c00cad7a800aa5d01357400c1e1125ed4a7283aa5ee48c00cad7a800aa5d01357400c1e1125ed4a7283aa5ed4c92ffb0e788002aa0067b5f0031eb25383229ca0ead9f922ffb0e788002aa0067b5f0031eb25383229ca0ead9f5324bfd653df000aaa66621d400cddcbe30f8a7283ac82e48bfd653df000aaa66621d400cddcbe30f8a7283ac82d4c92ff2ca053002ab3cc97fd00351ededd5729ca0eb6c7922ff2ca053002ab3cc97fd00351ededd5729ca0eb6c75324bfcbfa30c00aaf9ced10000db94013888a7283aef7248bfcbfa30c00aaf9ced10000db94013888a7283aef714c92ff65b5e1002ac9dd374d0038ccc2079529ca0ec152912ff65b5e1002ac9dd374d0038ccc2079529ca0ec1525324bff4a3d7c00ab57d08df000eb6708beb4a7283b1cd244bff4a3d7c00ab57d08df000eb6708beb4a7283b1cd14c9300720098002ae45f63d6003d1021572829ca0ecd8691300720098002ae45f63d6003d1021572829ca0ecd865324c04f5fbfc00abdf99d7c800fdd26b2e68a7283b511e44c04f5fbfc00abdf99d7c800fdd26b2e68a7283b511d4c93023944d6002b110fee6b00420ca12d7e29ca0edb82913023944d6002b110fee6b00420ca12d7e29ca0edb825324c0d9c8f9400acc2334aac01137a0f8928a7283b8d0e44c0d9c8f9400acc2334aac01137a0f8928a7283b8d0d4c92fbd01ca70025ad13e91b003ea184875f29cb46eb98942fbd01ca70025ad13e91b003ea184875f29cb46eb985f24bf6df34dc0096246ae398010432d88204a72d1bd23e50bf6df34dc0096246ae398010432d88204a72d1bd23d7c92ffdae42d0025675050f30043ab40cfa229cb46fe3a932ffdae42d0025675050f30043ab40cfa229cb46fe3a5f24c09089140009520820668011a0d5aad40a72d1c22b24cc09089140009520820668011a0d5aad40a72d1c22b17c92fd0dc4cd0026b68f1e2b00499aa8743729cb47089b932fd0dc4cd0026b68f1e2b00499aa8743729cb47089b5f24bd682af1400a2fa4b34500133e92b9628a72d1c15924cbd682af1400a2fa4b34500133e92b9628a72d1c15917c92e901b51c0026adb6cb1b004840b4ce0a29cc310090932e901b51c0026adb6cb1b004840b4ce0a29cc3100905f278e38e38e38
def h3U:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e3832d90650e00299ea52551002a09b162b22a4a929e409532d90650e00299ea52551002a09b162b22a4a929e405f24caf59b8e000a74d1e317000aca871eddca92a4a83de54caf59b8e000a74d1e317000aca871eddca92a4a83dd7c932a3775fa002a0a382fd5002c5c4c48532a4a92a3d79532a3775fa002a0a382fd5002c5c4c48532a4a92a3d75f24ca2cab89000a90ed26b9400b6875dca54a92a4a9b8e54ca2cab89000a90ed26b9400b6875dca54a92a4a9b8d7c93274c070b002a8051c4a9002efc8467672a4a92aa1d953274c070b002a8051c4a9002efc8467672a4a92aa1d5f24c981d22e800aaff172d7800c1b941d2c0a92a4ab62e54c981d22e800aaff172d7800c1b941d2c0a92a4ab62d7c9324e108d9002b02a5600d0031f978ae452a4a92b13095324e108d9002b02a5600d0031f978ae452a4a92b1305f24c8f7cdf1000ad24b2de3800ce820bfd78a92a4ad44654c8f7cdf1000ad24b2de3800ce820bfd78a92a4ad4457c9323053814002b93867876003566498cfe2a4a92b93494323053814002b93867876003566498cfe2a4a92b9345f24c893d87e400af8a09a5f800dd3826af20a92a4af67650c893d87e400af8a09a5f800dd3826af20a92a4af6757c9321b592d1002c398c318d00395b738dca2a4a92c24594321b592d1002c398c318d00395b738dca2a4a92c2455f24c84e3743c00b266b8793c00ee4af75fa0a92a4b1cc250c84e3743c00b266b8793c00ee4af75fa0a92a4b1cc17c9320d800bc002d042a7693003df8c101fa2a4a92cc6294320d800bc002d042a7693003df8c101fa2a4a92cc625f24c5e2e7a38009eb13ec22000e186d91cfca92f6b478250c5e2e7a38009eb13ec22000e186d91cfca92f6b47817c9317b6cd4d0027d3790b30003a6de490ea2a4bdad7b068e4c600e62a800a002fc83a800f28bf6cd94a92f6b7765a79318708e160028353553ff003f05a4ce282a4bdae46069e4c641242a000a1c5c3625801066cb6725ca92f6bad39a79319bde64d0028b64dd517004469bfb87e2a4bdaf2ac9c319bde64d0028b64dd517004469bfb87e2a4bdaf2ac6a24c6a7b9db000a4150c18d4011de1fc4f5ca92f6bea0670c6a7b9db000a4150c18d4011de1fc4f5ca92f6bea05a8930ea84d1e0026acf3d9b20042dd56e1722a4cd0f6e99c30ea84d1e0026acf3d9b20042dd56e1722a4cd0f6e96a278e38e38e38
def h3V:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e0d6cc8dd1000a1520acb4800a308b0f89cab2c5a8de59f9358f39bbd0028a834feee0029e1907f5c2acb16a5e367e4d5b34a8dc00a3feef9bd000ac4b60d960ab2c5aa1c19f9354c0ad8400295b86c73f002c579fbf262acb16ab2267e4d4b35bc9000a6ee91329400b6c6d6577cab2c5ab7f59f9350f7875c002a20f1aacd002f23200ed62acb16b10267e4d3cf879cc00aa2de54b4000c2b899dd94ab2c5ad0d99f934da77a3c002afba412b20032555af31a2acb16b79d67e4d309b113000add117d98400d06e9cdbe8ab2c5aecc59f934ab68268002bf760b07a00360458f5782acb16bef067e4d2573efe800b218da660800e04cdc0df4ab2c5b0b71a3934814b5de002d21c944fc003a4c91fb302acb16c6f968e4cf8140480009f2c54d08000d324f49a4cab31bb2d29a3933d3c06010028215429a60036aa34454c2acc6ecfd168e4cf2263c9000a201106fe800e2befbb084ab31bb5245a3933becb9a60028e8c63337003adde58df02acc6ed98e68e4ceda3f05400a56fa77cf800f4e5187a8cab31bb7b31a3933afd52800029daf4afb1003fc7303e442acc6ee44f69e4ceaab6a7000a99da7232c010a371ddc18ab31bba86da79336a64958002657c03642003e12f9346d2acd70f03569e78e38e38e38
def h3W:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e10aee7d6c0005dc786b8d80073746114c8ad2e6bdb81b79425284d1d0017f279381b001d80df40af2b4b9af6186de507a5743d80061e79ba8700078b5668954ad2e6bd541b79418027d3f001908b15367001ee332eb742b4b9af4886de5045b9379400667db02ebc007e8c9d9fb0ad2e6bcf01b7940ad93eb5001a3eba2e1100206e0721f32b4b9af2f86de5011043158006b9d4015d4008512e01a48ad2e6bc8c1b793fdaa318e001b99f576ea00222839428b2b4b9af1686de4fdc49a6e000715e21acfc008c6697c03cad2e6bc281b793f079b02c001d2100023a00241a3973992b4b9aefd86de4fa78000980077ddc06b200094ad4fbe6cad2e6bbc41b793e3431b2a001edc0d73fe00264e7f77b82b4b9aee486de4f729dc1e0007f40c9ae4c009e15da4368ad2e6bb601b793d60ac02f0020d5658c690028d22bccd82b4b9aecb86de4f3db413fc0087b57cd4e000a8db46fa44ad2e6bafc1b793c8cc047b00231a13856b002bb5e6fa412b4b9aeb286de4f08b09070009176e6d0b800b5490285bcad2e6ba981b793b14f711a0020dec3cd40002904a8c0322b4d02e9986de4eac7aef000087b22d89a400a978dd5974ad340ba341b793a4eb158800230dabbe3b002bd095652b2b4d02e8086de4e7ae327fc0091109b914000b5795e60fcad340b9d01b7939885acb400259244abf8002f0a6c4e002b4d02e6786de4e493e54b4009bea82424000c360b4b150ad340b96c1b7938c1ac87f0028803618410032cb7021fe2b4d02e4e86de4e071280900096f0b1c7d400bd87e627fcad38439081b79e38e38e38e38
def h3X:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e11967b46600059d8f335b8006e0e586548af307bf2f1b7945ed2ea2a0016f16f0db0001c1f720a202bcc1efbf46de51600fc390005dcc5fd02c00730de9b730af307becb1b794513681240017fbb540a3001d704e921a2bcc1efa646de5129a11d0c00622f42a67800789a73a570af307be671b79443993f7b001924016e1b001ee72542622bcc1ef8d46de50f32597ac006713be2e58007ecaf1a48caf307be031b79435f8b698001a6f5418cb00208a4d10dc2bcc1ef7446de50bc9cb5b8006c8ff26dd40085bb6f33dcaf307bd9f1b7942854c63d001be3cdd1090022618a981d2bcc1ef5b46de508605f2e40072bf1710a8008d8e6f2130af307bd3b1b7941aab06b1001d890124ff00247678541a2bcc1ef4246de504f57b10c0079c2fc202800966ed45000af307bcd71b7940cffe1ee001f6864dc7c0026d517a5d62bcc1ef2946de5018a38bb40081c6189a1400a09280747caf307bc731b793ff50ea5600218debcbb900298c9231d32bcc1ef1046de4fe1d6cb74008afe6bd91400ac3df98a44af307bc0f1b793e771a89b001f46346a550026cd80e53c2bcd96ef746de4f842b044000810ac7d00400a03b03fa34af365bbab1b793daa323d2002150de33fd00296687f6962bcd96ede46de4f50eb35480089ca0edda800ab5c7c12d0af365bb471b793cdcf88320023a9a98226002c631cc1fa2bcd96ec546de4f1d96d45c0093e278322400b835cd9410af365bae31b793c0fb1d770026620468e9002fd980c2a02bcd96eac46de4eda58670c008eaa5e107800b20d5f7264af3ac3a7f1b79e38e38e38e38
def h3Y:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e1283bd0ce40056374572e000691948b580b1328c0a61b79499e72709001603eec4d2001adacf2a0c2c4ca301d06de524b79638c005a00ab4998006ddbf4da74b1328c0421b7948bd4d58c001702fa178e001c1b6f382e2c4ca300406de52132a66d4005e3373ff840073231baf60b1328bfde1b7947dbfa1fb00181e610d77001d7fb681fe2c4ca2feb06de51dacfab940062e08742c4007904080a7cb1328bf7a1b7946fa770e300195acb61f1001f0d8242eb2c4ca2fd206de51a268c13400681c722f3c007f989e7becb1328bf161b794618c2566001abde890440020cbfc65c22c4ca2fb906de5169f53150006e006ad5c8008700a499a4b1328beb21b794536da129001c4eb9a66a0022c3f8f22c2c4ca2fa006de5131747f580074aba94174008f6375071cb1328be4e1b794454bc437001e15f64c1c0025007592c02c4ca2f8706de50f8dcee7c007c453d88440098f25116f4b1328bdea1b79437241f8f00201e97227b00278f4833e72c4ca2f6e06de509654d9780073bc7ff35c008eb5426404b138abd861b7941ef6c595001dcd05a6a40024c5d3ebf42c4e2af5506de50615ed66c007ae6c634d80097c42a9c40b138abd221b79411b80365001fb68f946f002730c231712c4e2af3c06de502c5eaf5c008314e5a0dc00a21c089cbcb138abcbe1b79404746e0d0021e77daf320029f61570f42c4e2af2306de4ff74b0c38008c7da5bd3800ae02595768b138abc5a1b793f73068e100246f51f57a002d297aba8a2c4e2af0a06de4fb326071400871478919000a79caafe3cb13d43bf61b79e38e38e38e38
def h3Z:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e1376f5d3780052d96ee7b00064879371acb3349c21d1b794d676fdfa001527af1b120019af827e8e2ccd2707ac6de533cbf982400567b388dd000691178ee98b3349c1b91b794c7e82a2d00161c264fd0001ae1011bcc2ccd27061c6de53027f1dcc005a80be1148006e1804f5acb3349c1551b794b956bad900172b6d4c27001c340367f12ccd27048c6de52c834051c005ef9c37aac0073aef5bf20b3349c0f11b794aac29792001859da3dd1001dadf7c26d2ccd2702fc6de528ddde9f40063f9686f140079ee3f2824b3349c08d1b7949c2ba6b50019acb47a39001f557b1ded2ccd27016c6de52537c633c0069970d17740080f32b1ab0b3349c0291b7948d91cd4d001b2a78acfc002132ae59522ccd26ffdc6de52190f0268006fef8d06300088e1e3f774b3349bfc51b7947ef4ef07001cdb32194a00234fa69b582ccd26fe4c6de51de95533c007726e3867c0091e7849de8b3349bf611b794659a0b61001adb11db3a0020eba069f12ccebefcbc6de517b071c8c006e7cd0e3000087883b98dcb33afbefd1b79457e6ac49001c6fc920b80022e825ed562ccebefb2c6de51443548b4007537ce6034008ffd524824b33afbe991b7944a3368d1001e3afad0af002529371c082ccebef99c6de510d63b608007ce137d51000999e71c830b33afbe351b7943c7ddd7d0020478ad1860027bc8e585b2ccebef80c6de50d688d7a80085aa13ca3800a4a96a12c8b33afbdd11b7942afa6535001f03dc356200263ec6d26a2ccff0f67c6de78e38e38e38e38
def h30:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e147041536c004fb7d2486c00604dc26a6cb536ac3941b7951489338b00145ac241f200189aa218f72d4dab0d886de543406081c0053343a08400064a29eda6cb536ac3301b79505793dc60015453fbe590019be00ef8a2d4dab0bf86de53f7c190c400570f174cf000696ce46320b536ac2cc1b794f666f29e0016491c03d9001b00e99f752d4dab0a686de53bb739958005b5724966c006ebeea24b8b536ac2681b794e7523c8e00176a624d28001c686580852d4dab08d86de537f1bc9b000601e2ec8d80074aedca074b536ac2041b794d83b05020018adfb97c1001dfa9281e42d4dab07486de5342b9c544006579ec7f10007b57c95dd4b536ac1a01b794c9213446001a19eb1240001fbeeeaaf22d4dab05b86de53064d2aec006b85129f040082daf92a18b536ac13c1b794ba04b173001bb59f625c0021bebd90c62d4dab04286de52c9d5947c007260cfb95c008b61c95dc0b536ac0d81b794a078e4440019ae68061b001f539f32bd2d4f5302986de52658f968400699cf81dbc0080ea1a5194b53d4c0741b794924e6e95001b2b90691600212fcbf5122d4f5301086de522ce1f3b8006ff199fc700088d2e54e64b53d4c0101b79484220e6b001cdae69b8900234abf92b02d4f52ff786de51f42c82f00077216a6dac0091cdf0c124b53d4bfac1b79475f3b183001ec63507350025b0bfc56f2d4f52fde86de51bb6ef94c007f586052c4009c125a9d68b53d4bf481b794644e55b3001d7ac74f70002429c16ecd2d5090fc586de78e38e38e38e38
def h31:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e156fd99d60004ccbfa4530005c621d801cb738bc50b22395542c210800139b859855001799b58a942dce2f136488e5531856c9c0050250d150c00608556f8a4b738bc4a7223954496138100147c975cbb0018afde97102dce2f11d488e54f3291f440053d7aa95fc006517477690b738bc4432239534fdf5c7001575aff6210019e3bdd5262dce2f104488e54b4c46c100057f195a268006a28fae674b738bc3df223952563b51900168a95ba0e001b3a0074a62dce2f0eb488e547660d818005c8366db90006fcf01d2d8b738bc37b2239515c9b1750017bfda7b13001cb850377c2dce2f0d2488e5437ea68580061a14c82640076225ec9a4b738bc31722395062aed3c00191b13472c001e65984b052dce2f0b9488e53f96aa0a4006764079610007d41c17e18b738bc2b322394f689c80e001aa3205c8700204a5f25042dce2f0a0488e54115ba118005fc68bcbf000683ff8aadcb73f9c24f22132f12c9600068401330dc007436332c8cb73f9bcd7223a4fcfbd6600018963f88a8001ac4f03c512dcfe70874884c479fc17001ac4f73cef001dda0dcd592dcfe6f29488e93d6810e000065128f52ec006e128e3850b73f9c1eb2212f4b20b14006e12aae574007acae3d794b73f9bc73223a4ee442d650019fda5dbc1001c5003a9db2dcfe706e4884b5e122ce001c500b30b3001f989974e72dcfe6f10488e939b9e4700006b08ceac200074a05a42c0b73f9c1872212ba55ad500074a079c7700082335f4240b73f9bc0f223a4df881d81001b93574481001e0e00f94e2dcfe70554884a746ee0d001e0e09312a002190bf7a3a2dcfe6ef746ee9326fe30380071c932741800825b7effc4b73f9c12322124941d7fc00825b11b074008a96c9ea7cb73f9b8bd1bba4c2661a94001d603b52340021ab2ffe0f2dcfe703c48848b076b330021ab137f2c0023cd6fb6582dcfe6e22c6ee92ec27465400797aaf9734008b4ac3389cb73f9c0bf22120ef834bc008b4a4c43a8009426e8fdfcb73f9b8591bba4b0750fa0001c0eff840d002031206cbf2dd131023488479d27e1b00203106bf1900223fd22e962dd130e09c6eeb8e38e38e38e38
def h33:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e160a6d37380040f2cd2070004387aa9838b94744682227957b5a6e2200108067abfd00115ef4e5eb2e51d1194089e55aa388a64003e24cc1d4c003e24cc1d4cb94e6461e2279563a9d431000ff35d60a8000ff35d60a82e539917b089e557315add800418a4a88bc00418a4a88bcb94e645ba2279555e0e8020010aca6677d0010cb3daf132e5399162089e553bf125b00043c45e45a000451497e6a0b94e645561c39548178f4a0011383c1c1f0011c5269cf02e5399149070e5504cae4c0004608ecb11c00492eaaa65cb94e644f21c3953a4dc6b00011cf3f1a0d0012d926c5992e5399130070e55003268e80045a16b72240045a16b7224b953bc48e1c395394fa83f0011b1296ae30011dfb0c6e42e54ef117070e54f27eb938006385592a2c00780b160700b93acc42a1c3953489dffe0019a1e0a9d4001eefa6655b2e4eb30fe070e550c39b618005bd52bb8000063c64bc1a8b941ec3c6225426531cd80063c662662c006eeee614c4b941ebe4e1bba53b6fff6b001790f5496500199c5219112e507b0e508950207a20500199c580083001c7c1b728a2e507af8706ee94cf4e04900060d6c411c800694412a010b941ec3622253e9e8dac40069442b1a5800751ed84c00b941ebdea1bba52c36925e0018e440b146001b1080453e2e507b0cc0894f2ea0c49001b1086b8e4001e1f7ab9da2e507af6e06ee949264c49c006675f1c6c0006f6ec921b4b941ec2fe2253ad7045f4006f6ee3b2ec007c11d47de0b941ebd861cba51cfb5b80001a6254404d001cb3a2494b2e507b0b30704e3cdccb5001cb3a944b1001ff7cf326a2e507af55072e941adcde84006ccf930f38007c4626e49cb941ec29a1c1339649d88007c45c9f2b80083eb1f03b8b941eba341c7a4ff1a745d001c1339abf5002013ffd9a92e507b09a0704c6cda89e002013e78dda00220eed49232e507ae80871e93ddfe8e04007406cb62d80084a002a7e8b941ec2361c12fd07963000849f9d5d68008cd74fa8c4b941eb9d01bfae38e38e38e38e38
def h34:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e301eee6764001a980f3f4c001a980f3f4d4c7584baf1df9bf9cd39850006cb335d100006cb335d10531d612df477e6faf8eafbc001bc775272c001bc775272d4c7584b4b1df9bddfa06eb00071a165e9f00071a165e9f531d612c6477e6f402d8808001d0fd35c50001d0fd35c514c7584ae71df9bc2218d9900076f906de000076f906de0531d612ad477e6ed0de831c001e740aa7ec001e740aa7ed4c7584a831df9ba648b4610007cc66d6da0007cc66d6da531d61294477e6e617a5898001ff7695d10001ff7695d114c7584a1f1df9b8a6f788c0008317cad180008317cad18531d6127b477e6df2149e0800219dbf336800219dbf33694c75849bb1df9b6e9abc4a00089fd845b800089fd845b8531d61262477e6d82ad47f000236b76262c00236b76262d4c75849571df9b52c0b1bf0009188d0a920009188d0a92531d61249477e6e20afb31c0024f4f0bb0000255056f7654c75848f31debc52eef100025504ad3300025504ad3314c7583fc51bbab7a399383000963653431000997d0f8cb531d61230477ae36cbb14000997cdd281000997cdd281531d60fe4c6eeadb12f493000262c2bed4000277b9b07c94c758488f1deb5636b8e800277b8de1c000277b8de1c14c7583f611bbab7c6a82360009928e9a020009c622e9ea531e01217476ac7a98d1c000a298df559000a298df559531d60fcbc72eadb9fc44c80026edc5400800283cb830f54c780482b1dab5b09184000283caac44000283caac4414c7803efd1cbab7e7cbb600009c35d3eca0009f60c1656531ea11fe476ac8e4590a000a5be9c5d0000a5be9c5d0531e00fb2c72ead46d3c4740027b648c3480028fcf3d5194c7a847c71daaec2779e00028fcbd1da40028fcbd1da54c7a83bab1c7ab7b91ab15000a1964c2b9000a91a824e0531ea11e548db05a5f9aa000a91a6fe25000a91a6fe25531ea1036075aad2e3279000a8e079aef000a8e079aef531ea0ede471eed1164f1cc002a751339d8002d772793a14c758476322ee1a3493b80026cfcc5dbc0026cfcc5dbd4c820429a22ab976e8574002b8dbb8e5c002b8dbb8e5d4c7a83ecb1d2a7d4a0b10002b83e17a28002b83e17a294c7a83b471cfce38e38e38e38e38
def h38:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e3189954fec0018c833db800018c833db814c7584e589df9c5466729e00065438a6c200065438a6c2531d61389a77e71198a5cec0019dee843980019dee843994c7584df49df9c38638c4200069ca396bc00069ca396bc531d61370a77e70a97e1e08001b0c23bde0001b0c23bde14c7584d909df9c1c6051ce0006eaff1c150006eaff1c15531d61357a77e7039708a38001c52728720001c527287214c7584d2c9df9c005cc0f300073ff99b5f00073ff99b5f531d6133ea77e6fc961981c001db4bfb19c001db4bfb19d4c7584cc89df9be458d75000079c5b484e00079c5b484e531d61325a77e6f59513e00001f366620ac001f366620ad4c7584c649df9bc854926b0008010abaae0008010abaae531d6130ca77e6ee93f71cc0020db45ba000020db45ba014c7584c009df9bac4fefb300086f12ca2b00086f12ca2b531d612f3a77e6f878293680022a797eac00022a797eac14c7584b9c9ded00d5a0c80022921884640022921884654c758413c1bbabd3d979d50008d95ada630008e20f8505531d612daa77b3241412d0008e20aec0d0008e20aec0d531d6104286eeaf174895500023f7e8af5400248a3cf89d4c7584b389dec9134439000248a29d5d800248a29d5d94c75840d81bbabd7001d65000903a4712f000909373e59531e012c1a7bb1658d73700096637602a00096637602a531d6102986eeaf23ec00cc0024a5498de400252d372e894c7804ad49eec998d876400252d23b17c00252d23b17d4c78040741cbabda06b46600092f5989a4000931a5c862531ea12a8a7bb18703096000990a5271e000990a5271e531e01010872eaeb416c13c002558a2fe580025cec435514c7a84a709eec2e04b20c0025ce8a420c0025ce8a420d4c7a83d221c7ab9f0587d900097e75089d0009babe9375531ea128fa7aafd8fd6e00009baaf861b0009baaf861b531ea0f3c071eaf242bcc2c0026a13bd9a8002822d24e7d4c7a84a0ca3ad207af3c4002822c7bf98002822c7bf994c7a8421d1e6bbe79fbf80028155774f00028155774f14c7a83cbe1e3be38e38e38e38e38
def h39:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e32cb8ab85c001721370c74001721370c754c7584fcf9df9ca4ca5f430005e7c0fe2e0005e7c0fe2e531d613e7677e725adb960c001821a58ed4001821a58ed54c7584f6b9df9c889e755400062a5756b200062a5756b2531d613ce677e71ea2b64440019367115040019367115054c7584f079df9c6c772b050006724ad5d80006724ad5d8531d613b5677e71797a1bbc001a61dbe05c001a61dbe05d4c7584ea39df9c504ab4fa0006c036011b0006c036011b531d6139c677e7108c7b4f4001ba67afe98001ba67afe994c7584e3f9df9c341df668000714c9b4d4000714c9b4d4531d61383677e7098142828001d07448400001d074484014c7584ddb9df9c17f0ed53000770d134ef000770d134ef531d6136a677e70275f6d48001e87a1286c001e87a1286d4c7584d779df9bfbc397ad0007d536f26e0007d536f26e531d61351677e70c4bcff0400202b45aeac00202b45aead4c7584d139dee3d83cba4002017d43564002017d435654c75842b31bbac23147ce7000842faf126000842faf126531d61338677b8157a25100083df6b62300083df6b623531d610a046eeb053e65c540021f73807bc0021f73807bd4c7584caf9dedcd392b800021e27fa1c40021e27fa1c54c758424f1bbac2721cd080008640c968e0008640c968e531e0131f67bb6544ec7d0008b61cc19a0008b61cc19a531d6108746eeafe320922400239dfe2ecc0023da860ec54c7584c4b9eedd924131400226ba4b5c400226ba4b5c54c78041eb1bbac2b0dabd00008862650ee0008862650ee531ea130667bb68408b000008d9c1623d0008d9c1623d531e0106e472eaff36f0b4800244473090800246ed83a454c7804be79eede49823b80022f916f3bc0022f916f3bd4c7a84187233ac0ee493dc0009040510f90009040510f9531ea12ed67cb6b192e990008fe85db350008fe85db35531ea105548ceb8e38e38e38e38e38
def h4a:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e340e6cd97c0015a003c1940015a003c1954c75851469df9cf5733f4800058500b4d400058500b4d4531d61445277e739d1952b800168c63335000168c6333514c75850e29df9cd91e42100005c257c40f0005c257c40f531d6142c277e732bc4f0e000178b34964800178b3496494c758507e9df9cbcc90d5d0006048984b80006048984b8531d61413277e72ba833fcc00189e7a2ce400189e7a2ce54c758501a9df9ca0739fb900064c1f2f6700064c1f2f67531d613fa277e72492d13c80019c87e63d80019c87e63d94c7584fb69df9c8422db07000699b57744000699b57744531d613e1277e71d7d5fad4001b0bdfdf24001b0bdfdf254c7584f529df9c67ccf63e0006edfff64d0006edfff64d531d613c8277e71667dee90001c6ba0b644001c6ba0b6454c7584eee9df9c4b76d3ce000749cd407d000749cd407d531d613af277e7202d96a2c001deb03ad80001deb03ad814c7584e8a9def7b395ca4001dd962a668001dd962a6694c758442a1bbac728cad490007adfe3eb70007adfe3eb7531d61396277bd0afdb5e0007a972928b0007a972928b531d610fe06eeb191786db0001f8e7176e8001f8e7176e94c7584e269def0a456ad4001f7bae02dc001f7bae02dd4c75843c61bbac778316560007c9c1c1920007c9c1c192531e0137d27bbb46dcd2a000816e9fc73000816e9fc73531d610e506eeb1a559c6b40020019d84e80020019d84e94c7804dc29eef19ccbc64001feea396d4001feea396d54c78043621bbac7c56b17d0007e65b5c480007e65b5c48531ea136427bbb8556a5b000834bcfcc1000834bcfcc1531e010cc06eeb1b8af435000207846001c00207846001d4c7a84d5e9eef28d8443c002065138f08002065138f094c7a842fe233ac6005b1420008586cf4000008586cf400531ea134b27cbbc13c775000853781d77000853781d77531ea10b308ceb8e38e38e38e38e38
def h4b:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e338a7e730c001815498f84001815498f854c758512d9df9cd462b72c000629b12578000629b12578531d6143ee77e73188387a400193e4985f000193e4985f14c75850c99df9cb7e3e4150006770c170f0006770c170f531d61425e77e72a69b66fc001a80d758fc001a80d758fd4c75850659df9c9b64e0290006cb28ec780006cb28ec78531d6140ce77e7341ff37e8001bdfd38408001bdfd384094c75850019df0b9f63210001bcfcdf0d4001bcfcdf0d54c75845a11bbacc2425996000726cdc9f2000726cdc9f2531d613f3e77c2049e555000722acd1c9000722acd1c9531d6115bc6eeb2d0001174001d5f1f6618001d5f1f66194c7584f9d9df04844cbdc001d4e170518001d4e1705194c758453d1bbacc8244ec100073dff199300073dff1993531e013dae7bc03dd8554000786a01f8e000786a01f8e531d61142c6eeb2e78f04f4001dbf282ebc001dbf282ebd4c7804f399ef05b877210001dadf5e8ac001dadf5e8ad4c78044d91bbaccde221ba000755df445c000755df445c531ea13c1e7bc08aecbed00079f736b2400079f736b24531e01129c6eeb2fe8cc798001e22080bfc001e22080bfd4c7a84ed59eefe9daa394001f576c4f58001f576c4f594c78044751bbacb16908e60007bd7e68dc0007bd7e68dc531ea13a8e7cc0d559d6f0007b90357a20007b90357a2531ea1110c8ceb8e38e38e38e38e38
def h4c:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e340f7e62cc001b62aadf48001b62aadf494c75851149df1875f6ae4001b532bbfb4001b532bbfb54c75846b41c3ad1900ee670006bf15cfaf0006bf15cfaf531e01438a7cc538f05390007038771df0007038771df531d611a086eeb42ac4d454001bb235fab0001bb235fab14c78050b09f319e5412dc001ba2975044001ba29750454c78046501bbad1fab724f0006d2e578990006d2e57899531ea141fa7cc594798720007180d9c7c0007180d9c7c531e0118786eeb44574e1ec001c04174cc4001c04174cc54c7a8504c9f312bfcee84001d268f89d0001d268f89d14c78045ec1bbae38e38e38e38e38e38
def h4d:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e008ede879d21c6ebbf05d95da9a8578188011180b5900390218d272e4f4de74aec745d3649c658100044102a0800e407d7ad7e95c4c2ac580658e141acabb60010f009aac03901d2b3b735fdf5b838f876a5efb333d28004370234e00e406bca5355a74f4eb3453dc73bd357bae0010c807fc4039018b3a4f67509227eb9ee79dbd02c95050042d01c9500e4059b187aa063ff0ce6c4e0a39789ffb08010a0064e0039e38e38e38e38
def h4e:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e3803499d5d408fa3df64da00b809464a7c800c550339000e40cb37fa28246613be26e82f4425e3fcd0031400ce40039030f8382c09358f527cb30c1dae078c7100c4b0339000e40bc656940253756e10a403194dc1e73fc031180ce4003902d2f31470961893cbe4d0ca5cd8156f500c410339000e40ace4073025c049f2d9f433773278bbf8030f00ce4003902934b5a809793fad5c4f0d0c0d8193c100c370339000e409c8380ec25f887bd4c6034c50ef1e318030c80ce40039024fb08bc0981e59aa7d90d5189a1579800c2d0339000e408afc7fd826318b8af4b835e0aaf0afd0030a00ce4003902069ea2d09ada4753ca10dbca96d59b300c230339001e409e299d04225da0eef49c3c464e0553480307810d0007901ba48bf70a8ec4d5d7c60f66bd19877700c19035cd01e405c528f583869cee396f846a39892e32c030500a16807901348a2bb16287f9f1ad616525da56d9e00c1081ae701e78e38
def h4f:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e012835a3c40e87f8ed6bc4149bf079cdf80519011170039047eccda103a5334ce7a0053ce71d4e5b0145f0445c00e41170d84380e9bdeeab6041543e07f8a34051681117003904390658003a7425150bf056300c5e104014550445c00e41054bfee40e984c33aadc15cb76110b500514011170039056e0817602a2ed32856405a571b4ea2d0144b0659002e417da189dc08ac9ed1868817459f185b000511820b700f905c185a73022bc42a481105e100f902b901441082dc03e41290b2e2c0b57f53cdfd817133d163580050f016f300b903557b3440393442164b105aca17c726e014370445c00e40caf7eff40e554abcca141704f5508a00050c8111700390300d197003a05f3d8efc05e459bbbe5a0142d0445c00e40b50447d40ee9fa8a8958187e5dd8e31c050a011170039e38e00fe5e93ac0d10d922d75427f7e3cf4d540506e22e240f9030fe5fe004e0d45d9b430a714010bd890141b855bf01e40c079bb7815b8ef80457c2f54de2055d80506e156f80b902f3aa5960629e84efeff0dacf5edd8090141b855be02e78
def h4g:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38061f9ac8701fe12d937db030fb580ec5f01c730567b01e425237c2e404890db6a0e00cb735b4cd44071b8290400f9091439f8c0122af99ad790337d1e1cd9201c690a41003e4237976d34048b45512a100d044fdadb7407190290400f908a7338d00122b6de33930349b2233a1801c5f0a41003e421ba87a100489788827340d468df042e007168290400f906582e7e4010092f580de0344a8a31bee01c550c35005e4264491d84035d40489e6c0de19e6aab08071403b150179097aa513000d084f87719038537dfea9401c4b0f6a806e423a037384036c91bf30680e2d7190bca4071183a1b0179073a1c113012227a0f0a3037f03cd32d701c410a41004e41bd819ad80493661b647c0e446fe328d4070f02904013906af3d7ab012a204f2e1a03ab750432ba01c370a41004e419959e69804cd246180600f48868c63dc070c829040139061815ed1014266ca319c040bebcc1b1401c2d0a41004e41725208e4056e2eda03e011975bec6db8070a029040139e38e38e38e38
def h4h:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e380eca795da007bcee23b7b022be34e13fc0247d1323a14e439afc586401f4b2cb9aec08c578753070091e04bb144f90e0c913d7007e7b3b7b4902367ba131b90247312b4c12e436b1410fc01ff03e00c4008ed5e1aa21c091b849f404790d4b1dc180080ff5de030023ffa525fa0024691245110e433a36da800208f11272580911f47ea6b009190483343f90c860665f00837ad0496402491e0b5c630245f11d5e0ee43086312ac0213678f4a4809386cd1b6b409168467603790bbb7d3ad00866ffc5f530253e765f03502455116420ce42d4fdd75402216f03196c096c85b3e9080914044a9c2f90aead0b7c008aceb347bc02649ef406820244b10f060ae429ff799400238329e9c8809c5e2ba27200911842d7c2790a12e3b4b00926fc3fcad02830e1b2d5a02441107b008e4268ea4c6c0261c662e8c40a6d31d2fad4090f040fe81f9e38e38e38e38e38e38
def h4i:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e38e02c914de6001d1fcde15640614016667a80b2303f7a05390aeafad4f00746e72660b01880310185002c870fde812e42ac3bf46401d1444c868c062b795aa1b40b2083f7a04390a7633648007429e9e1f6018d9b0cd22f02c7d0fde80ee4392b0cb9801cad22f3050065e50cf96f00b1e03f7a03790e01464a40072759630f4019a9240100d02c730fde80ce436d90ba8c01c8f1bd61dc0676c14c22380b1b83f7a03390ebce0170006077862c5301a48a1f40bf02c69132a41ae4399b2220c0181e812e26406a222df9b300b1904ca906b90e0ea50fe0060a41e977e01ad4b94865302c5f132a41ae431e317a7801ca2658ee8006bd0532e1400b1683f7a02790c245fd80007352c7fe1201b691cce47302c550fde809e42f368951401d292d9576007002f7ddf440b1403f7a02390b74582d40076ad0efabf01cc666cb82c02c4b0fde808e42c610f59401e6a483bb18077288d76b080b1183f7a02390ab91d725007df41b53c101f23ded44c302c410fde807e42a66067d00214257b30a808477716c4b40b0f03f7a01f90b201726d00858b40cda60242d822710702c371157819e42c2a0fd98025f04b181900a11e20760a40b0c843a906390af21917f00b1f698cab002e30a1ded1b02c2d707a017e429e4d370c02b91f32cffc0b50feb778740b0cbc02245f90a341cea300bdd4d4edb9030ac56fc6fe02c32ef96316e427ba8ccfc03419cbb65f80d2d4810bf3c0b0cbbc8ac5b9069d0add900ec987d23b403772cec9e1b02c32eeada16e42536eddac03a8342339780e79f6f56bb40b0dc38dd457909092aa710105ef20c8cc03fb89a082a502c370dbf615e423103d80404a2f9b13ab811b93a1a2bfc0b0dc3517c579e38
def h4j:ℕ:=0x38e38e38e38e38e38e38e38e38e38e38e38e38e38e380b5c34ed1009b4b14f725012775b83fb40349b0988404e437509e80c011773ce332004ab857ddd680d2585a9dcc3913ef1b7d400456faed6ed013291af6fa403491167812fe44e157e8c801177607d31804d29ab49ef40d2305921cbb9131ac3ba500464af535d90136b85c930f034871618b2de44abcb29fc011aea4b1dc004e3446576940d20857a2cb39124292d8b00472ffba431013b019bfc310347d15b882be447537e440011ebf1af67404f57ad5b2180d1e056204ab911660139a00483fef24640140035dabe2034731557629e443d7773180123a4d22784050c57fca1fc0d1b854998a3910845fa4d0049b5f3b3f30146c4d215550346914f5127e4404588294012acef7fa68052d290510cc0d190530d49b90fa333f2e004bbb6f644a0150f9666f8a0345f14a2125e43cb77b7f0013516193b5405604b6c4a880d16851c9c9390eb5c3f18004f45d9cebc016107f5c66c034551440023e438ee10db001475db8bda005b1b2aa0e840d140503348b90dbef2aa300552a35eec9017b11b717b00344b13d8e21e436af3d1800168c5865a08063fd2b3b5500d1184e8cc8390d97fe8b70061936ceeea01abbe5a0d5703441134921fe4360347d1c01af4378d16c074641c81cf80d0f04b8707b909168815a007cf0bd83ee01f655db83f1034371276f1ee434ade12a8021974e1b9f808cca5d68d400d0d6c823c7790cdd188c4009198e3dc61025b778c566503435b19961de43238f495c027b73cba9400a2abd651a5c0d0d6c4a207390c0d5c7e30099ffde8cef02753c02fb0e0343c30b601ce42f06ecd1802a2123189d00a9db08df4100d0f0c10a47390b75b7d9a00b9e72252b902e2fed39a040343c2fce21be42c484767c02ec1d4a4b3c0b84b198ab080d1043d60c6f90ac763b3a00cfee8123ad032663b87cfb034410ee061be429f02a89403a67a7db9380de9a142e8b00d104399b8579e38
end aaa.aeP.gjC
end
section
section
namespace aaa.aeP
open gjC
theorem h4S:Row gyX 19:=
 h3B (xs₀:=h4k false gyX 19 61 h3P) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4T:Row gyX 20:=
 h3B (xs₀:=h4k false gyX 20 61 h3Q) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4U:Row gyX 21:=
 h3B (xs₀:=h4k false gyX 21 61 h3R) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4V:Row gyX 22:=
 h3B (xs₀:=h4k false gyX 22 61 h3T) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4W:Row gyX 23:=
 h3B (xs₀:=h4k false gyX 23 61 h3U) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4X:Row gyX 24:=
 h3B (xs₀:=h4k false gyX 24 61 h3V) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4Y:Row gyX 25:=
 h3B (xs₀:=h4k false gyX 25 61 h3W) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4Z:Row gyX 26:=
 h3B (xs₀:=h4k false gyX 26 61 h3X) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h40:Row gyX 27:=
 h3B (xs₀:=h4k false gyX 27 61 h3Y) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h43:Row gyX 28:=
 h3B (xs₀:=h4k false gyX 28 61 h3Z) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h44:Row gyX 29:=
 h3B (xs₀:=h4k false gyX 29 61 h30) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h48:Row gyX 32:=
 h3B (xs₀:=h4k false gyX 32 61 h34) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h49:Row gyX 33:=
 h3B (xs₀:=h4k false gyX 33 61 h38) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h5a:Row gyX 34:=
 h3B (xs₀:=h4k false gyX 34 61 h39) (by decide+kernel)
end aaa.aeP
end
end
section
section
namespace aaa.aeP
open gjC
theorem h5e:Row gyX 3:=
 h3B (xs₀:=h4k false gyX 3 61 h4d) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h5f:Row gyX 4:=
 h3B (xs₀:=h4k false gyX 4 61 h4e) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h5h:Row gyX 6:=
 h3B (xs₀:=h4k false gyX 6 61 h4g) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h5i:Row gyX 7:=
 h3B (xs₀:=h4k false gyX 7 61 h4h) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h5j:Row gyX 8:=
 h3B (xs₀:=h4k false gyX 8 61 h4i) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h5k:Row gyX 9:=
 h3B (xs₀:=h4k false gyX 9 61 h4j) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4J:Row gyX 10:=
 h3B (xs₀:=h4k false gyX 10 61 h3G) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4K:Row gyX 11:=
 h3B (xs₀:=h4k false gyX 11 61 h3H) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4L:Row gyX 12:=
 h3B (xs₀:=h4k false gyX 12 61 h3I) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4M:Row gyX 13:=
 h3B (xs₀:=h4k false gyX 13 61 h3J) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4N:Row gyX 14:=
 h3B (xs₀:=h4k false gyX 14 61 h3K) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4O:Row gyX 15:=
 h3B (xs₀:=h4k false gyX 15 61 h3L) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4P:Row gyX 16:=
 h3B (xs₀:=h4k false gyX 16 61 h3M) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4Q:Row gyX 17:=
 h3B (xs₀:=h4k false gyX 17 61 h3N) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4R:Row gyX 18:=
 h3B (xs₀:=h4k false gyX 18 61 h3O) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h5b:Row gyX 35:=
 h3B (xs₀:=h4k false gyX 35 61 h4a) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h5c:Row gyX 36:=
 h3B (xs₀:=h4k false gyX 36 61 h4b) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h5d:Row gyX 37:=
 h3B (xs₀:=h4k false gyX 37 61 h4c) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h46:Row gyX 30:=
 h3B (xs₀:=h4k false gyX 30 61 h31) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h47:Row gyX 31:=
 h3B (xs₀:=h4k false gyX 31 61 h33) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h5g:Row gyX 5:=
 h3B (xs₀:=h4k false gyX 5 61 h4f) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem h4I(g:ℕ)(h:3≤g)(q:g≤37):Row gyX g:=by
 interval_cases g
 · exact h5e
 · exact h5f
 · exact h5g
 · exact h5h
 · exact h5i
 · exact h5j
 · exact h5k
 · exact h4J
 · exact h4K
 · exact h4L
 · exact h4M
 · exact h4N
 · exact h4O
 · exact h4P
 · exact h4Q
 · exact h4R
 · exact h4S
 · exact h4T
 · exact h4U
 · exact h4V
 · exact h4W
 · exact h4X
 · exact h4Y
 · exact h4Z
 · exact h40
 · exact h43
 · exact h44
 · exact h46
 · exact h47
 · exact h48
 · exact h49
 · exact h5a
 · exact h5b
 · exact h5c
 · exact h5d
theorem gjC.single{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
  (p:gjC D H b u m see)(h:D.card=1)(wide:Bool):
  ∃A∈gyX,A.covers wide D H b u m see:=
 p.one h wide h4I
end aaa.aeP
end
end
section
section
namespace aaa.aeP
open gjC
theorem id9:Row gXT 3:=
 h3B (xs₀:=h4k true gXT 3 61 h4d) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem iea:Row gXT 4:=
 h3B (xs₀:=h4k true gXT 4 61 h4e) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem iec:Row gXT 6:=
 h3B (xs₀:=h4k true gXT 6 61 h4g) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem ied:Row gXT 7:=
 h3B (xs₀:=h4k true gXT 7 61 h4h) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem iee:Row gXT 8:=
 h3B (xs₀:=h4k true gXT 8 61 h4i) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem ief:Row gXT 9:=
 h3B (xs₀:=h4k true gXT 9 61 h4j) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idE:Row gXT 10:=
 h3B (xs₀:=h4k true gXT 10 61 h3G) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idF:Row gXT 11:=
 h3B (xs₀:=h4k true gXT 11 61 h3H) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idN:Row gXT 18:=
 h3B (xs₀:=h4k true gXT 18 61 h3O) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idO:Row gXT 19:=
 h3B (xs₀:=h4k true gXT 19 61 h3P) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idP:Row gXT 20:=
 h3B (xs₀:=h4k true gXT 20 61 h3Q) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idR:Row gXT 21:=
 h3B (xs₀:=h4k true gXT 21 61 h3R) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idS:Row gXT 22:=
 h3B (xs₀:=h4k true gXT 22 61 h3T) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idT:Row gXT 23:=
 h3B (xs₀:=h4k true gXT 23 61 h3U) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idU:Row gXT 24:=
 h3B (xs₀:=h4k true gXT 24 61 h3V) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idV:Row gXT 25:=
 h3B (xs₀:=h4k true gXT 25 61 h3W) (by decide+kernel)
end aaa.aeP
end
end
section
section
namespace aaa.aeP
open gjC
theorem idW:Row gXT 26:=
 h3B (xs₀:=h4k true gXT 26 61 h3X) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idY:Row gXT 27:=
 h3B (xs₀:=h4k true gXT 27 61 h3Y) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idZ:Row gXT 28:=
 h3B (xs₀:=h4k true gXT 28 61 h3Z) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem id0:Row gXT 29:=
 h3B (xs₀:=h4k true gXT 29 61 h30) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem id1:Row gXT 30:=
 h3B (xs₀:=h4k true gXT 30 61 h31) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem id2:Row gXT 31:=
 h3B (xs₀:=h4k true gXT 31 61 h33) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem id3:Row gXT 32:=
 h3B (xs₀:=h4k true gXT 32 61 h34) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem id4:Row gXT 33:=
 h3B (xs₀:=h4k true gXT 33 61 h38) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem id5:Row gXT 34:=
 h3B (xs₀:=h4k true gXT 34 61 h39) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem id6:Row gXT 35:=
 h3B (xs₀:=h4k true gXT 35 61 h4a) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem id7:Row gXT 36:=
 h3B (xs₀:=h4k true gXT 36 61 h4b) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idG:Row gXT 12:=
 h3B (xs₀:=h4k true gXT 12 61 h3I) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idH:Row gXT 13:=
 h3B (xs₀:=h4k true gXT 13 61 h3J) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idI:Row gXT 14:=
 h3B (xs₀:=h4k true gXT 14 61 h3K) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idJ:Row gXT 15:=
 h3B (xs₀:=h4k true gXT 15 61 h3L) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem id8:Row gXT 37:=
 h3B (xs₀:=h4k true gXT 37 61 h4c) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idK:Row gXT 16:=
 h3B (xs₀:=h4k true gXT 16 61 h3M) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idL:Row gXT 17:=
 h3B (xs₀:=h4k true gXT 17 61 h3N) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem ieb:Row gXT 5:=
 h3B (xs₀:=h4k true gXT 5 61 h4f) (by decide+kernel)
end aaa.aeP
end
section
namespace aaa.aeP
open gjC
theorem idD(g:ℕ)(h:3≤g)(q:g≤37):Row gXT g:=by
 interval_cases g
 · exact id9
 · exact iea
 · exact ieb
 · exact iec
 · exact ied
 · exact iee
 · exact ief
 · exact idE
 · exact idF
 · exact idG
 · exact idH
 · exact idI
 · exact idJ
 · exact idK
 · exact idL
 · exact idN
 · exact idO
 · exact idP
 · exact idR
 · exact idS
 · exact idT
 · exact idU
 · exact idV
 · exact idW
 · exact idY
 · exact idZ
 · exact id0
 · exact id1
 · exact id2
 · exact id3
 · exact id4
 · exact id5
 · exact id6
 · exact id7
 · exact id8
theorem gjC.hPL{α:Type*}{D H:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
  (p:gjC D H b u m see)(h:D.card=1)(wide:Bool):
  ∃A∈gXT,A.covers wide D H b u m see:=
 p.one h wide idD
end aaa.aeP
end
end
