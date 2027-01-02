import ProximityPrize.SubmissionLower.FixedShiftToll19
import ProximityPrize.SubmissionLower.BranchCodec20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 48000000
set_option maxRecDepth 56000
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq
namespace gXl
variable{h k c z d f n N m μ t:ℕ}
def raw(h k c z d f n:ℕ):=aSb h z (k+c) f (c*f+d) n
def dXF(h k c z d f n μ t:ℕ):Prop:=
 let b:=raw h k c z d f n
 0<h∧0<k∧0<c∧0<d∧0<f∧b+2+k*t≤μ ∧
  4*(b+1)*d^2≤t*k^2*f*(16*d+27*c*f)
instance:Decidable (dXF h k c z d f n μ t):=by unfold dXF;dsimp only;infer_instance
theorem dXF.sound(ha:dXF h k c z d f n μ t)(m:ℕ):
  gjH h k c z ((d:ℚ)/f) n m k μ t:=by
 obtain⟨hh,hk,hc,hd,hf,hμ,hs⟩:=ha
 have hb:=aSc hh (show 0<k+c by omega) hf (show 0<c*f+d by omega) z n
 rw[aRu hf,Nat.cast_add] at hb
 have hx:4*((raw h k c z d f n:ℚ)+1)*d^2≤t*(k:ℚ)^2*f*(16*d+27*c*f):=by exact_mod_cast hs
 have ht:4*(aaL h z (k+c) n/((c:ℚ)+d/f))*(d/(f:ℚ))^2≤t*(k:ℚ)^2*(16*(d/(f:ℚ))+27*c):=by
  apply le_trans (mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_left hb.2 (by norm_num:(0:ℚ)≤4)) (sq_nonneg _))
  have hf':=Nat.cast_pos (α:=ℚ) |>.mpr hf
  unfold raw at hx
  field_simp
  linarith only[hx]
 have hz:0<(d:ℚ)/f:=by positivity
 have hx':=bound (by positivity) (by positivity) hz (by positivity) (Nat.cast_nonneg _) n m ht
 refine⟨by positivity,hz,_,hx',?_⟩
 have hy:(raw h k c z d f n:ℚ)+2+k*t≤μ:=by exact_mod_cast hμ
 unfold raw at hy
 linarith only[hy,hb.2]
def charge(h k c z d f n μ t:ℕ):=dXF h k c z d f n μ t∨gjM h k c z d f n μ t
instance:Decidable (charge h k c z d f n μ t):=by unfold charge;infer_instance
theorem charge.sound(ha:charge h k c z d f n μ t)(m:ℕ):
  gjH h k c z ((d:ℚ)/f) n m k μ t:=by
 exact ha.elim (fun h=>h.sound m) (fun h=>h.sound m)
end gXl
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gUy
open gwU
def g6O(G:gUy)(V:giA)(p:gUx)(l:ℕ)
  (R:gwX)(j g B U:ℕ):Prop:=
 let n:=R.eval j g B U
 let a:=G.fee.eval j g B U-G.tax*(n+1)
 let k:=gjO p.v j g p.s B U
 let z:=gjO p.v j g p.s 144503 63003+(p.base+p.aIb*(n.toNat/giF))
 let h:=gjN p.v j g p.s
 0<n∧n.toNat/giF*giF=n.toNat∧0≤a ∧
  gXl.charge h k (gjO p.v j g p.s G.r G.w) z (720*n.toNat) p.f (144500/(G.r+V.b0)+1) a.toNat l
variable{G:gUy}{p:gUx}{l:ℕ}{R:gwX}{E V:giA}
 {j g B U:ℕ}{wide:Bool}{Q:gUa}
instance:Decidable (G.g6O V p l R j g B U):=by unfold g6O;dsimp only;infer_instance
theorem g6O.sound(h:G.g6O V p l R j g B U)(hs:33*p.v≤p.s):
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
def g6N(G:gUy)(E V:giA)(p:gUx)(l:ℕ)(R:gwX):Prop:=
 gwU.vertices E (fun j g=>gwU.vertices V (fun B U=>G.g6O V p l R j g B U))
instance:Decidable (G.g6N E V p l R):=by unfold g6N;infer_instance
theorem g6N.sound(h:G.g6N E V p l R)(he:E.has j g)(hv:V.has B U)
  (hs:33*p.v≤p.s):G.Node V p l j g B U (R.eval j g B U):=by
 obtain⟨h₁,h₂,h₃,h₄⟩:=h
 have aux {a b:ℕ} (hh:vertices V (fun B U=>G.g6O V p l R a b B U)):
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
def g69(G:gUy)(E V:giA)(p:gUx)(R S:gwX):Prop:=
 let k:=gjO p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=gjO p.v E.b1 E.u1 p.s 144503 63003
 let a:=max (144503*20*p.v) (63003*p.s)
 let q:=p.s*p.v
 0<p.v∧33*p.v≤p.s∧0<p.f∧0<p.rate∧0<p.base ∧
  gXK p.pivot p.base p.aIb (p.rate*y*a) k p.f q∧p.last≤p.slope ∧
  G.g6N E V p p.slope R∧G.g6N E V p p.last S
instance:Decidable (G.g69 E V p R S):=by unfold g69;dsimp only;infer_instance
theorem g69.sound(h:G.g69 E V p R S)(he:E.has j g)(hv':V.has B U)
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
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gXe
variable{G:gXe}{A:gjB}{H:gXd}{E V:giA}
 {p:gUx}{j g B U R W i:ℕ}{t:ℚ}{s:gwS}
def g7b(G:gXe)(A:gjB)(H:gXd)(V E:giA)
  (p:gUx)(i:ℕ):Prop:=
 p.gw2 E∧gXA E i∧(G.extra A).g69 E V p (gXn H E i) (gXm H E)
instance:Decidable (G.g7b A H V E p i):=by unfold g7b;infer_instance
def g6S(G:gXe)(A:gjB)(H:gXd)(V E:giA):gwS→Bool
 | .skip=>decide E.gT1
 | .pay a=>decide (G.g7b A H V E (gUx.aha E V a false) (a%8))
 | .fork u l r=>G.g6S A H V (E.giS u false) l && G.g6S A H V (E.giS u true) r
theorem g6S.sound(h:G.g6S A H V E s=true)
  (hp:Frugal19 j g t)(hv:V.has B U)(he:E.has j g)
  (hz:G.valid A V)(hr:A.r≤R)(hw:A.w≤W)(wide:Bool)
  (hh:Over H j g t)(ht:t≤((giF*gja j g:ℕ):ℚ)):
  ∃μ,μ+G.tax*(t-aaP j g)≤G.gXi j g+G.k*(giF:ℚ) ∧
   giE wide j g B U R W t μ:=by
 induction s generalizing E with
 | skip=>
  simp[g6S,hp.gT0 he] at h
 | pay a=>
  simp only[g6S,decide_eq_true_eq] at h
  have hT:=h.1.ticket he h.2.2.2.1 wide
  have hl:((gXn H E (a%8)).eval j g B U:ℚ)≤t:=by
   unfold gXn
   split
   · have ha:=hh.2.1
     unfold aaP gjc at ha
     unfold gwX.eval
     dsimp only
     push_cast at ha ⊢
     linarith only[ha]
   exact g6Y hp.low he h.2.1
  have hu:t≤((gXm H E).eval j g B U:ℚ):=by
   let w:=if E.u1≤31 then 19100 else if E.u1≤32 then 22900 else 24126
   have ht₀:t≤((giF*(200*j+1500*g+w):ℕ):ℚ):=by
    refine ht.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ ?_))
    have hx:=he.2.2.2
    unfold gja w
    split_ifs<;>omega
   have ht₁:=hh.2.2
   unfold aaP gjc at ht₁
   unfold gXm gwX.eval
   dsimp only
   have km:(min (H.hi:ℤ) (if E.u1≤31 then 19100 else if E.u1≤32 then 22900 else 24126))=((min H.hi w:ℕ):ℤ):=by
    unfold w;split_ifs<;>omega
   rw[km]
   change t≤((↑giF*((↑(min H.hi w:ℕ):ℤ)+200*j+1500*g+0*B+0*U):ℤ):ℚ)
   cases le_total H.hi w with
   | inl h=>rw[min_eq_left h];push_cast at ht₁ ⊢;linarith only[ht₁]
   | inr h=>rw[min_eq_right h];push_cast at ht₀ ⊢;linarith only[ht₀]
  obtain⟨μ,hμ,hp⟩:=h.2.2.sound he hv hz.1 hr hw hl hu (see:=false) (.inl hT)
  refine⟨μ,?_,hp.simple⟩
  unfold extra gwX.eval at hμ
  unfold aaP gXi gjc
  dsimp only at hμ
  push_cast at hμ ⊢
  linarith only[hμ]
 | fork u _ _ hl hr'=>
  simp only[g6S,Bool.and_eq_true] at h
  rcases he.giS u with hx|hx
  · exact hl h.1 hx
  exact hr' h.2 hx
section
variable{α:Type*}{j g B U R W c v:ℕ}{μ t e z:ℚ}{G:gXe}
  {V:giA}{F:gjB}{H:gXd}{K:Finset α}{b u:α→ℕ}{m:α→ℚ}
  {s:gwS}
theorem gXf.g6R(h:gXf H K b u m)
  (hk:∀i∈K,Frugal19 (b i) (u i) (m i)∧b i≤33∧25≤u i ∧
    m i≤((giF*gja (b i) (u i):ℕ):ℚ))
  (hv:V.has B U)(hz:G.valid F V)(hr:F.r≤R)(hw:F.w≤W)
  (hc:if H.u=0 then G.k=0 else G.g6S F H V (whole H) s=true)
  (wide:Bool):
  ∃η:α→ℚ,
   ((∑i∈K,η i)+G.tax*aaE K b u m ≤
    G.gXi (∑i∈K,b i) (∑i∈K,u i)+G.k*(giF:ℚ)) ∧
   (∀i∈K,giE wide (b i) (u i) B U R W (m i) (η i)):=by
 classical
 rcases h with ⟨rfl,h₀,_⟩|⟨i,rfl,hh,hi⟩
 · rw[if_pos h₀] at hc
   exact⟨fun _=>0,by simp[hc,aaE,gXi,aaP,gjc],by simp⟩
 rw[if_neg hh.ne'] at hc
 obtain⟨hp,hb,hu,hc'⟩:=hk i (mem_singleton_self _)
 have hj:=hp.ux
 have htop:=hp.extent.2.2.2
 have hmin:=hi.1
 have he:(whole H).has (b i) (u i):=by
  unfold whole gwT.band width giA.has
  dsimp only
  exact⟨by omega,hb,hmin,htop⟩
 obtain⟨μ,hμ,hm⟩:=g6S.sound hc hp hv he hz hr hw wide hi hc'
 refine⟨fun _=>μ,?_,?_⟩
 · simpa only[aaE,sum_singleton] using hμ
 simpa using hm
end
end gXe
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gXe
variable(G:gXe)(A:gjB)(H:gXd)(V E:giA)
variable{j g B U R W i:ℕ}{t e z:ℚ}{pay wide:Bool}
def g7a(a:ℕ)(wide:Bool):Prop:=
 let F:=(width H).aEe E V
 let p:=gUx.gXo E F a wide
 p.primary E wide∧(G.prime A F).g69 E F p (G.low A H E (a%8)) (G.high A H E (a%8))
instance (a:ℕ):Decidable (G.g7a A H V E a wide):=by unfold g7a;dsimp only;infer_instance
def g68(a:ℕ):Prop:=
 let F:=(width H).aEe E V
 gXA E ((a%8)%4)∧(G.low A H E (a%8)).ordered (G.high A H E (a%8)) E F ∧
  G.g7a A H V E a false∧(if (a >>> 3)%64=0 then G.g7a A H V E a true else True)
instance (a:ℕ):Decidable (G.g68 A H V E a):=by unfold g68;dsimp only;infer_instance
def g6Q(G:gXe)(A:gjB)(H:gXd)(V E:giA)(pay:Bool):gwS→Bool
 | .skip=> !decide (G.eligible A H V E)
 | .pay a=>pay && decide (G.g68 A H V E a)
 | .fork u l r=>G.g6Q A H V (E.giS u false) pay l && G.g6Q A H V (E.giS u true) pay r
variable{G A H V E}
theorem g68.take{a:ℕ}(h:G.g68 A H V E a)(wide:Bool):G.g7a A H V E a wide:=by
 obtain⟨_,_,hp,hq⟩:=h
 cases wide
 · exact hp
 split at hq
 · exact hq
 rename_i he
 unfold g7a at *
 dsimp only at *
 obtain⟨eq,hr⟩:=gUx.gXo.other (E:=E) (V:=(width H).aEe E V) he
 rw[eq]
 refine⟨?_,hp.2⟩
 rcases hp.1 with hf|other
 · have hu:=hf.1
   rw[hr] at hu
   cases hu
 exact .inr other
theorem g6Q.sound{s:gwS}(h:G.g6Q A H V E pay s=true)
  (hp:G.gXy A H j g B U t e z)(hv:V.has B U)(he:E.has j g)
  (hz:G.valid A V)(hr:A.r≤R)(hw:A.w≤W):
  pay=true∧ ∀wide,G.gXx A j g B U R W t e z wide:=by
 induction s generalizing E with
 | skip=>
  have h':=hp.eligible hv he
  simp[g6Q,h'] at h
 | pay a=>
  simp only[g6Q,Bool.and_eq_true,decide_eq_true_eq] at h
  have hV:=hp.aEe hv he
  have hx:0<((width H).aEe E V).b0:=hz.1.trans_le (le_max_left _ _)
  have hy:0<((width H).aEe E V).u0:=hz.2.1.trans_le (le_max_left _ _)
  refine⟨h.1,fun wide=> ?_⟩
  have hq:=h.2.take wide
  have hm:=hp.edge (i:=a%8) he h.2.1
  have hm':=h.2.2.1.sound he hV
  have ht:=hq.1.ticket he (hp.first.bho.upper hp.first.us hp.first.ux) hq.2.2.1
  obtain⟨μ,hμ,hpaid⟩:=hq.2.sound he hV hx hr hw (le_min hm.1 hm') (min_le_right ..)
    (see:=false) (.inl ht)
  refine⟨_,μ,hV,hx,hy,(hpaid.raise (min_le_left ..)).simple,?_⟩
  have hn:=le_min (show((G.bm1 A).eval j g B U:ℚ)+e-z≤t from by linarith only[hp.total]) hm.2
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))) hμ
 | fork u _ _ hl hr'=>
  simp only[g6Q,Bool.and_eq_true] at h
  rcases he.giS u with hx|hx
  · exact hl h.1 hx
  exact hr' h.2 hx
end gXe
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gXe
variable{α:Type*}{j g:ℕ}{t:ℚ}{G:gXe}
  {V E:giA}{A F:gjB}{H:gXd}{D K S:Finset α}
  {b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
  {wide pay:Bool}{s l r:gwS}
def g6T(G:gXe)(F:gjB)(H:gXd)(V E:giA)
  (pay:Bool)(s l r:gwS):Prop:=
 G.valid F V∧G.g6Q F H V E pay s=true ∧
  (pay=true→G.g6P F V gwW l=true ∧
   (if H.u=0 then G.k=0 else G.g6S F H V (whole H) r=true))
instance:Decidable (G.g6T F H V E pay s l r):=by unfold g6T;infer_instance
theorem g6T.sound(hv:G.g6T F H V E pay s l r)(hpool:G.g6W A F)
  (h:gi5 j g t D K S b u m see)(hf:A.covers wide D K b u m see)
  (hh:gXf H K b u m)(he:E.has j g)
  (hV:V.has (j+(∑i∈K,b i)+∑i∈S,b i) (g+(∑i∈K,u i)+∑i∈S,u i)):
  gjj wide j g t D K S b u m see:=by
 obtain⟨ξ,e,ha,hξ,hξ'⟩:=hf
 let B:=j+(∑i∈K,b i)+∑i∈S,b i
 let U:=g+(∑i∈K,u i)+∑i∈S,u i
 have hj:j≤B:=by unfold B;omega
 have hg:g≤U:=by unfold U;omega
 obtain⟨v,h₀,h₁,ad3,hpay⟩:=hpool.apply ha hV hv.1 h.hB h.hU hj hg
  (g-j+(∑i∈K,(u i-b i))+(∑i∈S,(u i-b i))+(∑i∈D,(u i-b i)))
 have hr:=hpool.1.trans ha.small
 have hw:=hpool.2.1.trans ha.few
 have hq:=g6V fun i hi=>(h.extra i hi).2
 have⟨hk,hk'⟩:=gXD fun i hi=>(h.second i hi).1
 have⟨hs,hs'⟩:=gXD fun i hi=>(h.extra i hi).1
 have hD:=h.hD
 obtain⟨hu,hleft,hright⟩:=hh.total
 have hd:j+(H.u+2)/3≤B:=by unfold B;omega
 have hw₁:g+H.u≤U:=by unfold U;omega
 have hp:G.gXy F H j g B U t v (aaE K b u m):=by
  refine⟨h.first,hd,hw₁,by unfold B U;omega,by unfold B U;omega,h₁,h₀,hleft,hright,?_⟩
  have hp:=hpay.trans h.mass
  rw[show B-j=(∑i∈K,b i)+(∑i∈S,b i) by unfold B;omega,
    show U-g=(∑i∈K,u i)+(∑i∈S,u i) by unfold U;omega,g6U] at hp
  unfold aaE
  linarith only[hp,hq]
 obtain⟨hy,bpa⟩:=g6Q.sound hv.2.1 hp hV he hv.1 hr hw
 obtain⟨W,hμ,hV',hz,hz',hhotGlide,hcharge⟩:=bpa wide
 obtain⟨ha₀,ha₁⟩:=hv.2.2 hy
 obtain⟨η,hη,hη'⟩:=hh.g6R h.second hV hv.1 hr hw ha₁ wide
 have hminor (i) (hi:i∈S):=g6P.sound ha₀ (h.extra i hi).1 hV
  (h.extra i hi).1.extent hv.1 hr hw wide
 refine⟨hμ,η,fun i=>G.gXi (b i) (u i),ξ,?_,hhotGlide,hη',hminor,hξ'⟩
 rw[g6X]
 have hh':=hξ.trans ad3
 have hη₀:=le_sub_iff_add_le.mpr hη
 refine le_trans (add_le_add (add_le_add (add_le_add le_rfl hη₀) le_rfl) hh') ?_
 exact balance (j:=j) (g:=g) (B:=∑i∈K,b i) (U:=∑i∈K,u i)
  (c:=∑i∈S,b i) (v:=∑i∈S,u i) hV' hz hz' hr hw hcharge
end gXe
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset gXe
namespace gXj
def msb(n i e:ℕ):=if (n >>> (e+i-1))=0 then e else e+i
def flt(n:ℕ):=
 let k:=(n-1)/65535
 let e:=msb k 1 (msb k 2 (msb k 4 (msb k 8 (msb k 16 (msb k 32 0)))))
 (gUx.ceil n (1 <<< e) <<< 6)+e
def fCz(p:gUx)(A:gjB)(E V:giA)
  (R:gwX)(i:ℕ)(m:ℕ):=
 let b:=if i%2=0 then E.b0 else E.b1
 let u:=if i/2%2=0 then E.u0 else E.u1
 let x:=if i/4%2=0 then V.b0 else V.b1
 let y:=if i/8%2=0 then V.u0 else V.u1
 let n:=(R.eval b u x y).toNat
 let d:=720*n
 let k:=gjO p.v b u p.s x y
 let c:=gjO p.v b u p.s A.r A.w
 let h:=gjN p.v b u p.s
 let z:=gjO p.v b u p.s 144503 63003+(p.base+p.aIb*(n/giF))
 let l:=144500/(A.r+V.b0)+1
 let B:=gjL h k c z d p.f l
 let P:=aR7 h z (k+c) l
 let a:=if B=0 then P else min P (gUx.ceil (P^2*(c*p.f+d)) (4*B*d))
 let co:=gUx.ceil (p.f*a) d
 if m=1 then co else
 let b:=gXl.raw h k c z d p.f l
 let ct:=gUx.ceil (4*(b+1)*d^2) (k^2*p.f*(16*d+27*c*p.f))
 if b+k*ct<B+k*co then ct else co
def restore(G:gXe)(A:gjB)(H:gXd)(E V:giA)
  (m i code c:ℕ)(wide:Bool):=
 let w:=(c >>> 8) <<< 44
 let p:=if code=0 then
   if wide then gUx.decode E V 5440 117 5821000000 354069 w
   else gUx.decode E V 7320 185 2370000000 354069 w
  else gUx.gXo E V ((code <<< 3)+(w <<< 9)) false
 let L:=if m=0 then G.low A H E i else if m=1 then gXe.flat E i else gXn H E i
 let M:=if m=0 then G.high A H E i else if m=1 then L else gXm H E
 let a:=fCz p A E V L (c%16) m
 let b:=if m=1 then a else fCz p A E V M ((c >>> 4)%16) m
 flt (max a b)+(flt b <<< 22)+w
def anG(G:gXe)(A:gjB)(H:gXd)
  (E V:giA)(m z:ℕ):=
 let code:=(z >>> 3)%64
 let W:=if m=0 then (width H).aEe E V else V
 let left:=restore G A H E W m (z%8) code ((z >>> 9)%16777216) false
 let right:=if code=0 then restore G A H E W m (z%8) code (z >>> 33) true else 0
 z%512+(left <<< 9)+(right <<< 69)
def parse(G:gXe)(A:gjB)(H:gXd)(V:giA)(m:ℕ):
  ℕ→ giA→ℕ→ gwS×ℕ
 | 0,_,_=>(.skip,0)
 | d+1,E,n=>
  let head:=n%4
  let adu:=n >>> 2
  if head=0 then (.skip,adu)
  else if head=3 then
   let z:=if (adu >>> 3)%64=0 then 57 else 33
   (.pay (anG G A H E V m (adu%(1 <<< z))),adu >>> z)
  else
   let w:=head==2
   let l:=parse G A H V m d (E.giS w false) adu
   let r:=parse G A H V m d (E.giS w true) l.2
   (.fork w l.1 r.1,r.2)
def grade(G:gXe)(A:gjB)(H:gXd)(W:gXk)(m n:ℕ):=
 let E:=if m=0 then W.E else if m=1 then gwW else whole H
 (parse G A H W.V m 20 E n).1
end gXj
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset gXe
namespace gXp
def heT(H:gXd)(L:g60)(Fx:gXk):gXp→Bool
 | .stop=>L.all fun p=>decide (Fx.irrelevant p.1 H)
 | .ticket Fy G F p l r=>
   decide (G.g6T F H Fy.V Fy.E (l != 0) (gXj.grade G F H Fy 0 p) (gXj.grade G F H Fy 1 l) (gXj.grade G F H Fy 2 r)) &&
   L.all fun x=>decide (Fx.irrelevant x.1 H ∨
    ((Fx.restrict x.1 H).adG Fy∧G.g6W x.1 F))
 | .fork n s t=>heT H L (Fx.left n) s && heT H L (Fx.right n) t
 | .divide n s t=>heT H (yes L n) Fx s && heT H (no L n) Fx t
universe v
variable{H:gXd}{L:g60}{Fx:gXk}{R:gXp}
theorem heT.sound(hc:heT H L Fx R=true):rules.{v} H L Fx:=by
 induction R generalizing L Fx with
 | stop=>
  intro α j g t D K S b u m see wide A k hk h hf hh hx
  simp only[heT,List.all_eq_true,decide_eq_true_eq] at hc
  exact(((gXk.real h hf hh).akE hx).1 (hc _ hk)).elim
 | ticket Fy G F p l r=>
  intro α j g t D K S b u m see wide A k hk h hf hh hx
  simp only[heT,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  have ha:=(gXk.real h hf hh).akE hx
  have hb:=(hc.2 _ hk).resolve_left ha.1
  have hs:=ha.2.up hb.1
  exact g6T.sound hc.1 hb.2 h hf hh hs.2 hs.1
 | fork n s t ih il=>
  simp only[heT,Bool.and_eq_true] at hc
  exact rules.fork n (ih hc.1) (il hc.2)
 | divide n s t ih il=>
  simp only[heT,Bool.and_eq_true] at hc
  exact rules.divide n (ih hc.1) (il hc.2)
end gXp
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP.gXp
open Finset aaq gXe
universe v
def assign:List gjB→ℕ→ g60
 | [],_=>[]
 | a::L,i=>(a,i)::assign L (i+1)
theorem assign.bk3{L:List gjB}{A:gjB}(h:A∈L)(i:ℕ):
  ∃j,(A,j)∈assign L i:=by
 induction L generalizing i with
 | nil=>simp at h
 | cons a L ih=>
  rcases List.mem_cons.mp h with rfl|hr
  · exact⟨i,List.mem_cons.mpr (.inl rfl)⟩
  obtain⟨j,hj⟩:=ih hr (i+1)
  exact⟨j,List.mem_cons.mpr (.inr hj)⟩
def pick(L:List gjB)(n:ℕ):=yes (assign L 0) n
def gb4(h:ℕ)(L:List gjB)(n:ℕ)(Fx:gXk):=
 rules.{v} (gXe.band h) (pick L n) Fx
variable{L:List gjB}{h m n k:ℕ}{Fx:gXk}{R:gXp}
theorem gb4.test(R:gXp)(hx:heT (gXe.band h) (pick L n) Fx R=true):
  gb4.{v} h L n Fx:=heT.sound hx
theorem gb4.fork(a:ℕ)(hl:gb4.{v} h L n (Fx.left a))(hr:gb4.{v} h L n (Fx.right a)):
  gb4.{v} h L n Fx:=rules.fork a hl hr
theorem gb4.join(a b:ℕ)(hl:gb4.{v} h L a Fx)(hr:gb4.{v} h L b Fx)
  (hc:a ||| b=n):gb4.{v} h L n Fx:=by
 intro α j g t D K S B u w s wide A idx hx
 obtain⟨hm,hx⟩:=List.mem_filter.mp hx
 change n.testBit idx=true at hx
 rw[←hc,Nat.testBit_or,Bool.or_eq_true] at hx
 exact hx.elim (fun hy=>hl (List.mem_filter.mpr ⟨hm,hy⟩))
  (fun hz=>hr (List.mem_filter.mpr ⟨hm,hz⟩))
variable{α:Type v}{j g:ℕ}{t:ℚ}{D K S:Finset α}{b u:α→ℕ}
 {w:α→ℚ}{s:α→Bool}{wide:Bool}
def complete(L:List gjB)(a d:ℕ):=
 (assign L 0).all fun p=>a.testBit p.2 && (d.testBit p.2 || p.1.asW)
theorem finish(h:gi5 j g t D K S b u w s)
  (hf:∃A∈L,A.covers wide D K b u w s)
  (hl:gb4.{v} 0 L m gXk.full)(hr:gb4.{v} 1 L n gXk.full)
  (ok:complete L n m=true):gjj wide j g t D K S b u w s:=by
 obtain⟨A,hi,hf⟩:=hf
 obtain⟨idx,hx⟩:=assign.bk3 hi 0
 have hs:=List.all_eq_true.mp ok _ hx
 change (n.testBit idx && (m.testBit idx || A.asW))=true at hs
 rw[Bool.and_eq_true,Bool.or_eq_true] at hs
 obtain⟨hn,hm⟩:=hs
 rcases gXe.dOq h with hh|hh
 · have hr:=gXk.real h hf hh
   have hl':m.testBit idx=true:=hm.resolve_right fun he=>
    (show ¬0<(gXe.band 0).u by decide) (hr.gate he)
   exact hl (List.mem_filter.mpr ⟨hx,hl'⟩) h hf hh hr.first
 exact hr (List.mem_filter.mpr ⟨hx,hn⟩) h hf hh (gXk.real h hf hh).first
end aaa.aeP.gXp
end
end
section
noncomputable section
namespace aaa.aaq.gT8
open aaa.aaq aaa.aeP aaa.aae
variable{a b c d e u v l i j w f n n' m L₀ s t z h k r B A κ κ' g γ ε p q σ σ' mode:ℕ}
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
def gUd{α:Type}(x:ℕ)(f:ℕ→α):α:=Nat.casesOn (Nat.add x 1) (f 0) f
def g7r(x:aQB):aQB:=(x.2,x.1)
def g7J(x y:aQB):aQB:=(x.1 +ₙ y.1,x.2 +ₙ y.2)
def g7Z(x y:aQB):aQB:=(x.1 *ₙ y.1 +ₙ x.2 *ₙ y.2,x.1 *ₙ y.2 +ₙ x.2 *ₙ y.1)
def g7R(n:ℕ)(f:ℕ→ aQB):aQB:=
 gUd n fun n=>
 if n=0 then (0,0) else
 let b:=((n -ₙ 1) *ₙ (n *ₙ 1)) /ₙ 2
 let c:=((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1))) /ₙ 6
 let d:=((n -ₙ 3) *ₙ ((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1)))) /ₙ 24
 let e:=((n -ₙ 4) *ₙ ((n -ₙ 3) *ₙ ((n -ₙ 2) *ₙ ((n -ₙ 1) *ₙ (n *ₙ 1))))) /ₙ 120
 g7J (g7Z (n +ₙ c +ₙ e,b +ₙ d) (f 0))
 (g7J (g7Z (b +ₙ 3 *ₙ d,2 *ₙ c +ₙ 4 *ₙ e) (f 1))
  (g7J (g7Z (c +ₙ 6 *ₙ e,3 *ₙ d) (f 2))
  (g7J (g7Z (d,4 *ₙ e) (f 3)) (g7Z (e,0) (f 4)))))
def g7D(n m r:ℕ):=(n +ₙ m -ₙ 1 -ₙ r) /ₙ m
def g7p(a b p q:ℕ):=
 if q<p then (b -ₙ a +ₙ (p -ₙ q) -ₙ 1) /ₙ (p -ₙ q) else 0
def g7F(a b p q n:ℕ):=
 if p<q then min n ((a +ₙ (q -ₙ p) -ₙ b) /ₙ (q -ₙ p))
 else if p=q∧a<b then 0 else n
def g7f(a w:ℕ):aQB:=
 (a *ₙ (24 *ₙ w ^ₙ 3 +ₙ 252 *ₙ w ^ₙ 2 +ₙ 792 *ₙ w),
 11 *ₙ w ^ₙ 4 +ₙ 94 *ₙ w ^ₙ 3 +ₙ 132 *ₙ w ^ₙ 2)
def g7i(a w b u n r:ℕ):aQB:=
 let i:=g7D n 6 r
 let x:=a -ₙ r *ₙ b
 let y:=w -ₙ r *ₙ u
 let v:=y %ₙ 6
 let g:=b *ₙ aQ5 v +ₙ u *ₙ aQ6 v
 (i *ₙ (x *ₙ aQ5 v +ₙ y *ₙ aQ6 v +ₙ aQ7 v +ₙ 3 *ₙ g),3 *ₙ i ^ₙ 2 *ₙ g)
def g7g(a w b u n:ℕ):=
 g7J (g7R n (fun i=>g7f (a -ₙ i *ₙ b) (w -ₙ i *ₙ u)))
 (aRt (g7i a w b u n) 6)
def g7c(x:ℕ):aQB:=(18 *ₙ x *ₙ (x +ₙ 2) ^ₙ 2 *ₙ (x +ₙ 4),0)
def g7e(x:ℕ):aQB:=(9 *ₙ x ^ₙ 2 *ₙ (x +ₙ 2) ^ₙ 2,18 *ₙ x *ₙ (x +ₙ 2) ^ₙ 2)
def g7d(x:ℕ):aQB:=(2 *ₙ x ^ₙ 4 +ₙ 72 *ₙ x,8 *ₙ x ^ₙ 3 +ₙ 12 *ₙ x ^ₙ 2)
def g7k(x p q n:ℕ):aQB:=(n *ₙ 54 *ₙ (x %ₙ 2),0)
def g7m(x p q n:ℕ):aQB:=
 let r:=27 *ₙ (x %ₙ 2)
 (r *ₙ n *ₙ (1 +ₙ 2 *ₙ x +ₙ 2 *ₙ (p *ₙ n +ₙ q)),r *ₙ n *ₙ 2 *ₙ (q *ₙ n +ₙ p))
def g7l(x p q n:ℕ):aQB:=
 let r:=32 *ₙ (x %ₙ 3)
 (n *ₙ (aQ0 (x %ₙ 6) +ₙ 3 *ₙ r *ₙ (q *ₙ n +ₙ p)),
 n *ₙ (54 +ₙ r *ₙ (x +ₙ 3 *ₙ (p *ₙ n +ₙ q))))
def g7h(f:ℕ→aQB)(g:ℕ→ℕ→ℕ→ℕ→aQB)(m a b p q n:ℕ): aQB:=
 let lo:=g7p a b p q
 let n0:=g7F a b p q n -ₙ lo
 if n0=0 then (0,0) else
 let x:=fun i=>a +ₙ (lo +ₙ i) *ₙ p -ₙ (b +ₙ (lo +ₙ i) *ₙ q)
 g7J (g7R n0 (fun i=>f (x i))) (aRt (fun i=>g (x i) p q (g7D n0 m i)) m)
def g7j(a w b u n:ℕ):aQB:=
 gUd a fun a=>gUd w fun w=>gUd b fun b=>gUd u fun u=>gUd n fun n=>
 g7J (g7J (g7g a w b u n)
 (g7h g7c g7k 2 w (a +ₙ 1) b u n))
 (g7J (g7r (g7h g7e g7m 2 w (2 *ₙ (a +ₙ 1)) (2 *ₙ b) u n))
  (g7h g7d g7l 6 w (3 *ₙ (a +ₙ 1)) (3 *ₙ b) u n))
def g7T(a w b u n:ℕ):=
 gUd a fun a=>gUd w fun w=>gUd b fun b=>gUd u fun u=>gUd n fun n=>
 g7j (a -ₙ b) (w -ₙ u) b u (min n (min (a /ₙ b) (w /ₙ u)))
def g7B(a w b u z:ℕ):aQB:=
 if b=0∨u=0 then headI a w b u z else g7T a w b u z
def g7t(a w b u r t z:ℕ):aQB:=
 g7J (g7B a w b u z)
 (g7T (a -ₙ z *ₙ b) (w -ₙ z *ₙ u) (b +ₙ r) (u +ₙ t) (a -ₙ z))
def gUn(a w b u r t z:ℕ):=
 let x:=gUd b fun b=>gUd u fun u=>gUd r fun r=>gUd t fun t=>g7t a w b u r t z
 (x.1 -ₙ x.2) /ₙ 864
def g7x(k x:ℕ):=6 *ₙ x ^ₙ 5 +ₙ 10 *ₙ k ^ₙ 2 *ₙ x ^ₙ 3
def g7v(k x:ℕ):=15 *ₙ k *ₙ x ^ₙ 4 +ₙ k ^ₙ 4 *ₙ x
def g7X(k x:ℕ):=x ^ₙ 4 +ₙ k ^ₙ 2 *ₙ x ^ₙ 2
def g7V(k x:ℕ):=2 *ₙ k *ₙ x ^ₙ 3
def g7L(z k n m:ℕ):=
 gUd z fun z=>gUd k fun k=>gUd n fun n=>gUd m fun m=>
 let x:=z +ₙ k
 let y:=x -ₙ (n -ₙ (n -ₙ (z /ₙ k +ₙ 1))) *ₙ k
 if m=4∧0<k then
 (g7x k x +ₙ g7v k y -ₙ (g7v k x +ₙ g7x k y)) /ₙ (30 *ₙ k)
 else if m=3∧0<k then
 (g7X k x +ₙ g7V k y -ₙ (g7V k x +ₙ g7X k y)) /ₙ (4 *ₙ k)
 else
 let g:=g7R (min n (z /ₙ k +ₙ 1)) (fun i=>((z -ₙ i *ₙ k) ^ₙ m,0))
 g.1 -ₙ g.2
def g7H(h:ℕ):=24 *ₙ 720 *ₙ h ^ₙ 2
def g7z(h z k n:ℕ):=g7L z k n 4 /ₙ g7H h
def g7P(h z k f q n:ℕ):=
 gUd h fun h=>gUd z fun z=>gUd k fun k=>gUd f fun f=>gUd q fun q=>gUd n fun n=>
 g7L z k n 4 *ₙ f /ₙ (g7H h *ₙ q)
def g7n(h z k f q n:ℕ):=
 gUd h fun h=>gUd z fun z=>gUd k fun k=>gUd f fun f=>gUd q fun q=>gUd n fun n=>
 g7L (z *ₙ (2 *ₙ f) -ₙ q) (k *ₙ (2 *ₙ f)) n 4 *ₙ f /ₙ (g7H h *ₙ (2 *ₙ f) ^ₙ 4 *ₙ q)
def g7N(h z k n:ℕ):=
 gUd h fun h=>gUd z fun z=>gUd k fun k=>gUd n fun n=>
 (z *ₙ g7L z k n 3 -ₙ g7L z k n 4) /ₙ (6 *ₙ 720 *ₙ k *ₙ h ^ₙ 2) +ₙ 1
theorem gUe{α:Type}(x:ℕ)(f:ℕ→α):gUd x f=f x:=rfl
theorem g7s:g7r=aQ4:=rfl
theorem g7K:g7J=aRe:=rfl
theorem g70:g7Z=aRs:=rfl
theorem g7S:g7R=aAd:=by unfold g7R;simp only[gUe,g7K,g70]<;>rfl
theorem g7E:g7D=aQ9:=rfl
theorem g7q:g7p=enter:=rfl
theorem g7G:g7F=leave:=rfl
open Finset
-- Separate the polynomial part from the periodic affine remainder.
theorem g61(c d:ℤ)(n:ℕ):
 (∑i∈range n,(c+2*(i:ℤ)*d))=n*(c+n*d-d):=by
 induction n with
 | zero=>simp
 | succ n ih=>
 rw[sum_range_succ,ih]
 push_cast
 ring
theorem g63{f g w:ℕ→aQB}(hm:0<m)
 (hg:aQA n (fun i=>amt (g i)))
 (hr:∀r:ℕ,r<m→ ∃c d:ℤ,
 amt (w r)=(aQ9 n m r:ℤ)*(c+aQ9 n m r*d-d) ∧
 ∀i:ℕ,r+m*i<n→amt (f (r+m*i))-amt (g (r+m*i))=c+2*i*d):
 amt (aRe (aAd n g) (aRt w m))= ∑i∈range n,amt (f i):=by
 rw[aQO,aQR hg,aQV,add_comm,←eq_sub_iff_add_eq,←sum_sub_distrib]
 rw[←aQX hm (fun i=>amt (f i)-amt (g i)) n]
 refine sum_congr rfl fun r hr'=> ?_
 obtain⟨c,d,hw,h⟩:=hr r (mem_range.mp hr')
 rw[hw,←g61]
 exact sum_congr rfl fun i hi=>(h i ((aRa hm).mp (mem_range.mp hi))).symm
theorem g62{x y m:ℕ}{t:ℤ}(h:(y:ℤ)=x+(m:ℤ)*t):y%m=x%m:=by
 rw[aRb (m:=m) h,←Int.natCast_emod,Int.toNat_natCast]
theorem g64(a w:ℕ):amt (g7f a w)=
 (a:ℤ)*(24*(w:ℤ)^3+252*w^2+792*w)-(11*w^4+94*w^3+132*w^2):=by
 change amt (a*(24*w^3+252*w^2+792*w),11*w^4+94*w^3+132*w^2)=_
 simp only[amt]
 push_cast
 rfl
theorem g65{x y:ℕ→ℕ}(a b w u:ℤ)
 (hx:∀i:ℕ,i<n→(x i:ℤ)=a+i*b)
 (hy:∀i:ℕ,i<n→(y i:ℤ)=w+i*u):
 aQA n (fun i=>amt (g7f (x i) (y i))):=by
 apply aQA.transfer (g:=fun i=>
 let v:=w+i*u
 (a+i*b)*(24*v^3+252*v^2+792*v)-(11*v^4+94*v^3+132*v^2))
 · intro i _
   dsimp only
   push_cast
   ring
 intro i hi
 dsimp only
 rw[g64,hx i hi,hy i hi]
theorem g66 (ha:∀i:ℕ,i<n→i*b≤a)(hw:∀i:ℕ,i<n→i*u≤w) :
 amt (g7g a w b u n) =
 amt (grouped n 6 (fun i=>aRn (a-i*b) (w-i*u))) := by
 let x:=fun i:ℕ=>a-i*b
 let y:=fun i:ℕ=>w-i*u
 have hx : ∀i:ℕ,i<n→(x i:ℤ)=(a:ℤ)+i*(-(b:ℤ)) := by
  intro i hi
  rw [show x i=a-i*b from rfl,Nat.cast_sub (ha _ hi)]
  push_cast
  ring
 have hy : ∀i:ℕ,i<n→(y i:ℤ)=(w:ℤ)+i*(-(u:ℤ)) := by
  intro i hi
  rw [show y i=w-i*u from rfl,Nat.cast_sub (hw _ hi)]
  push_cast
  ring
 change amt (g7J (g7R n (fun i=>g7f (x i) (y i))) (aRt (g7i a w b u n) 6)) =
  amt (grouped n 6 (fun i=>aRn (x i) (y i)))
 rw [g7K,g7S,aQ8 _ _ _ _ hx hy]
 apply g63 (by decide) (g65 _ _ _ _ hx hy)
 intro r _
 let v:=y r%6
 refine ⟨(x r:ℤ)*aQ5 v+(y r:ℤ)*aQ6 v+aQ7 v,
  -3*((b:ℤ)*aQ5 v+(u:ℤ)*aQ6 v),?_,?_⟩
 · change amt (aQ9 n 6 r*(x r*aQ5 v+y r*aQ6 v+aQ7 v+3*(b*aQ5 v+u*aQ6 v)),
    3*aQ9 n 6 r^2*(b*aQ5 v+u*aQ6 v))=_
   simp only [amt]
   push_cast
   ring
 intro i hi
 have hr:r<n:=by omega
 have he:(y (r+6*i):ℤ)=(y r:ℤ)+(↑(6:ℕ):ℤ)*(-((i:ℤ)*u)):=by
  rw [hy _ hi,hy _ hr]
  push_cast
  ring
 rw [aQS,g64,show y (r+6*i)%6=v from g62 he,
    hx _ hi,hy _ hi,hx _ hr,hy _ hr]
 push_cast
 ring
theorem g79{F f:ℕ→aQB}{g:ℕ→ℕ→ℕ→ℕ→aQB}
 (hm:0<m)(hF:Regular m F)
 (hp:∀(l:ℕ)(x:ℕ→ℕ)(z t:ℤ),(∀i:ℕ,i<l→(x i:ℤ)=z+i*t) →
 aQA l (fun i=>amt (f (x i))))
 (hr:∀x l:ℕ, ∃c d:ℤ,
 amt (g x p q l)=l*(c+l*d-d) ∧
 ∀i y:ℕ,(y:ℤ)=x+(m:ℤ)*i*((p:ℤ)-q)→amt (F y)-amt (f y)=c+2*i*d):
 amt (g7h f g m a b p q n)=amt (clipped F m a b p q n):=by
 let lo:=enter a b p q
 let len:=leave a b p q n-lo
 let x:=fun i:ℕ=>a+(lo+i)*p-(b+(lo+i)*q)
 let z:ℤ:=a+(lo:ℤ)*p-(b+(lo:ℤ)*q)
 have hx:∀i:ℕ,i<len→(x i:ℤ)=z+i*((p:ℤ)-q):=by
  intro i hi
  have h: b+(lo+i)*q≤a+(lo+i)*p:=
   ((aae.clip a b p q (lo+i) n).mp ⟨by omega,by unfold len at hi;omega⟩).2
  unfold x z
  rw[Nat.cast_sub h]
  push_cast
  ring
 simp only[g7h,g7q,g7G,g7K,g7S,g7E]
 change amt (if len=0 then (0,0) else
 aRe (aAd len (fun i=>f (x i))) (aRt (fun r=>g (x r) p q (aQ9 len m r)) m))
  =amt (grouped len m (fun i=>F (x i)))
 by_cases he:len=0
 · rw[if_pos he,grouped,if_pos he]
 rw[if_neg he,hF.group hm z _ hx]
 apply g63 hm (hp len x z _ hx)
 intro r _
 obtain⟨c,d,hw,h⟩:=hr (x r) (aQ9 len m r)
 refine⟨c,d,hw,fun i hi=>h i _ ?_⟩
 rw[hx _ hi,hx r (by omega)]
 push_cast
 ring
theorem g74(a b p q n:ℕ):
 amt (g7h g7c g7k 2 a b p q n)=amt (clipped aQC 2 a b p q n):=by
 apply g79 (by decide) aRh
 · intro l x z t hx
   apply aQA.transfer (g:=fun i=>
   let y:ℤ:=z+i*t
   18*y*(y+2)^2*(y+4))
   · intro i _
     dsimp only
     push_cast
     ring
   intro i hi
   change amt (18*x i*(x i+2)^2*(x i+4),0) =_
   simp only[amt]
   push_cast
   rw[hx i hi]
   ring
 intro x l
 refine⟨54*(x%2:ℕ),0,?_,?_⟩
 · change amt (l*54*(x%2),0)=_
   simp only[amt]
   push_cast
   ring
 intro i y hy
 have he:y%2=x%2:= g62 (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 change amt (aQC y)-amt (18*y*(y+2)^2*(y+4),0)=_
 rw[aQN,he]
 simp only[amt]
 push_cast
 ring
theorem g76(a b p q n:ℕ):
 amt (g7h g7e g7m 2 a b p q n)=amt (clipped aQE 2 a b p q n):=by
 apply g79 (by decide) aRk
 · intro l x z t hx
   apply aQA.transfer (g:=fun i=>
   let y:ℤ:=z+i*t
   9*y*(y-2)*(y+2)^2)
   · intro i _
     dsimp only
     push_cast
     ring
   intro i hi
   change amt (9*x i^2*(x i+2)^2,18*x i*(x i+2)^2)=_
   simp only[amt]
   push_cast
   rw[hx i hi]
   ring
 intro x l
 refine⟨27*(x%2:ℕ)*(1+2*(x:ℤ)),54*(x%2:ℕ)*((p:ℤ)-q),?_,?_⟩
 · change amt ((27*(x%2))*l*(1+2*x+2*(p*l+q)),(27*(x%2))*l*2*(q*l+p))=_
   simp only[amt]
   push_cast
   ring
 intro i y hy
 have he:y%2=x%2:= g62 (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 change amt (aQE y)-amt (9*y^2*(y+2)^2,18*y*(y+2)^2)=_
 rw[aQW,he]
 simp only[amt]
 push_cast
 rw[hy]
 ring
theorem g75(a b p q n:ℕ):
 amt (g7h g7d g7l 6 a b p q n)=amt (clipped aQD 6 a b p q n):=by
 apply g79 (by decide) aRj
 · intro l x z t hx
   apply aQA.transfer (g:=fun i=>
   let y:ℤ:=z+i*t
   2*y^4-8*y^3-12*y^2+72*y)
   · intro i _
     dsimp only
     push_cast
     ring
   intro i hi
   change amt (2*x i^4+72*x i,8*x i^3+12*x i^2)=_
   simp only[amt]
   push_cast
   rw[hx i hi]
   ring
 intro x l
 refine⟨(aQ0 (x%6):ℤ)-54-32*(x%3:ℕ)*x,-96*(x%3:ℕ)*((p:ℤ)-q),?_,?_⟩
 · change amt (l*(aQ0 (x%6)+3*(32*(x%3))*(q*l+p)),l*(54+(32*(x%3))*(x+3*(p*l+q))))=_
   simp only[amt]
   push_cast
   ring
 intro i y hy
 have he:y%6=x%6:= g62 (t:=(i:ℤ)*(p-q:ℤ)) (by rw[hy];ring)
 have hd:y%3=x%3:= g62 (t:=2*(i:ℤ)*(p-q:ℤ)) (by rw[hy];push_cast;ring)
 change amt (aQD y)-amt (2*y^4+72*y,8*y^3+12*y^2)=_
 rw[aQT,he,hd,←aRf]
 simp only[amt]
 push_cast
 rw[hy]
 ring
theorem g78(ha:∀i:ℕ,i<n→i*b≤a)(hw:∀i:ℕ,i<n→i*u≤w):
 amt (g7j a w b u n)=amt (running a w b u n):=by
 simp only[g7j,gUe,g7K,g7s,running,aQO,aQL,
  g66 ha hw,g74,g76,g75]<;>rfl
theorem g7U(a w b u n:ℕ):amt (g7T a w b u n)=amt (aRp a w b u n):=by
 simp only[g7T,gUe,aRp]
 refine g78 ?_ ?_
 · intro i hi
   have he:(i+1)*b≤a:=
   (Nat.mul_le_mul_right b (lt_min_iff.mp (lt_min_iff.mp hi).2).1).trans (Nat.div_mul_le_self ..)
   rw[Nat.succ_mul] at he
   change i*b≤a-b
   omega
 · intro i hi
   have he:(i+1)*u≤w:=
   (Nat.mul_le_mul_right u (lt_min_iff.mp (lt_min_iff.mp hi).2).2).trans (Nat.div_mul_le_self ..)
   rw[Nat.succ_mul] at he
   change i*u≤w-u
   omega
theorem g7C(a w b u z:ℕ):amt (g7B a w b u z)=amt (headI a w b u z):=by
 unfold g7B
 split
 · rfl
 next h=>
 have hb:0<b:=by omega
 have hu:0<u:=by omega
 rw[g7U,aRq hb hu,aRR hb hu,mul_sum]
 exact sum_congr rfl (fun _ _=>(aQ2 ..).symm)
theorem g7u(a w b u r t z:ℕ):
 amt (g7t a w b u r t z)=amt (aRH a w b u r t z):=by
 simp only[g7t,g7K,aRH,aQO,g7C,g7U]<;>rfl
theorem gUo:gUn=aRY:=by
 funext a w b u r t z
 simp only[gUn,aRY,gUe]
 apply congrArg (fun x:ℕ=>x/864)
 change (g7t a w b u r t z).1-(g7t a w b u r t z).2=(aRH a w b u r t z).1-(aRH a w b u r t z).2
 have he:=g7u a w b u r t z
 simp only[amt] at he
 omega
theorem g7y:g7x=aRK:=rfl
theorem g7w:g7v=aRJ:=rfl
theorem g7Y:g7X=aSo:=rfl
theorem g7W:g7V=aSn:=rfl
theorem g7M:g7L=aR3:=by unfold g7L;simp only[gUe,g7w,g7y,g7S,g7W,g7Y]<;>rfl
theorem g7I:g7H=aRW:=rfl
theorem g7A:g7z=aRN:=by unfold g7z;simp only[g7I,g7M]<;>rfl
theorem g7Q:g7P=aSb:=by unfold g7P;simp only[gUe,g7I,g7M]<;>rfl
theorem g7o:g7n=aRy:=by unfold g7n;simp only[gUe,g7I,g7M]<;>rfl
theorem g7O:g7N=aR7:=by unfold g7N;simp only[gUe,g7M]<;>rfl
end aaa.aaq.gT8
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset gXp gXe gUy gwU
open aaq.gT8
namespace gUu
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq
def aBV(n u:ℕ):ℕ:=(Nat.shiftRight n (8 *ₙ u)) %ₙ 256
def pass(n a w x:ℕ):=(List.range 38).all fun u=>
 let b:=aBV n u
 (b =ₙ 255) || ((1 ≤ₙ u) && (1 ≤ₙ b) && (gUn a w b u 0 0 0 ≤ₙ x))
def amB(n b u:ℕ):=((u ≤ₙ 37) && (aBV n u ≤ₙ 254) && (aBV n u ≤ₙ b))
theorem amB.sound{n a w x b u:ℕ}(hs:pass n a w x=true)
  (h:amB n b u=true):dLX a w b u 0 0 0≤x:=by
 simp only[amB,Bool.and_eq_true,Nat.ble_eq] at h
 have hu:u∈List.range 38:=List.mem_range.mpr (by omega)
 have he:=List.all_eq_true.mp hs u hu
 simp only[Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,gUo] at he
 obtain⟨⟨hh,hb⟩,hh'⟩:=he.resolve_left (by omega)
 have hc:dLX a w (aBV n u) u 0 0 0≤x:=by
  simpa only[dLX,gjo,Nat.zero_min] using hh'
 rw[gj4 (show 0<b by omega) hh]
 rw[gj4 hb hh] at hc
 exact(gw3 _ _ _ _ _ _ h.2 le_rfl).trans hc
def ajC:ℕ:=0x1010101010101010101010101010606062222222232324242424242424242424b4b4bffffff
def aA8:ℕ:=0x121a262a3a3a4242474d5053575a5d5f626467696b6d6f71737476787a7b7d7f81ffffffffff
theorem ajC.pass:pass ajC 7619 3284 243501402260326=true:=by decide+kernel
theorem aA8.pass:pass aA8 540 235 187475410=true:=by decide+kernel
def gT1(E:giA):=
 (1 ≤ₙ E.b0) && (1 ≤ₙ E.u0) &&
  ((3 *ₙ E.b1 +ₙ 1 ≤ₙ E.u0) || amB aA8 E.b0 E.u0)
theorem gT1.sound{E:giA}(h:gT1 E=true):E.gT1:=by
 simp only[gT1,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at h
 exact⟨h.1.1,h.1.2,h.2.imp_right (amB.sound aA8.pass)⟩
def gw2(p:gUx)(E:giA):Prop:=
 p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
  (p.f=118023^2∨(E.b1≤251∧p.f=7766500000∧0<E.b0∧0<E.u0 ∧
   amB ajC E.b0 E.u0=true))
instance (p:gUx) (E:giA):Decidable (gw2 p E):=by unfold gw2;infer_instance
theorem gw2.sound{p:gUx}{E:giA}(h:gw2 p E):p.gw2 E:=by
 obtain⟨h₁,h₂,h₃,h⟩:=h
 refine⟨h₁,h₂,h₃,h.imp_right ?_⟩
 rintro ⟨a,b,c,d,h⟩
 exact⟨a,b,c,d,decide_eq_true (amB.sound ajC.pass h)⟩
def g8a(A:gjB)(V:giA):ℤ:=
 ((gjs:ℤ)-gUn 144500 63000 (V.b0+A.r) (V.u0+A.w) 0 0 0)/giF
def head(G:gXe)(A:gjB)(V:giA):gUy:=
 ⟨⟨g8a A V-A.C-G.k+G.tax*G.point A,G.s+(G.tax:ℤ)*200,G.t+(G.tax:ℤ)*1500,
  (G.tax:ℤ)*G.gT4-G.s,(G.tax:ℤ)*G.gT5-G.t⟩,G.tax,A.r,A.w⟩
theorem g8a.eq(A:gjB)(V:giA):g8a A V=gXe.gXg A V:=by
 simp only[g8a,gXe.gXg,dLX,gjo,Nat.zero_min,gUo]
theorem head.eq(G:gXe)(A:gjB)(V:giA):head G A V=G.prime A V:=by
 simp only[head,gXe.prime,g8a.eq]
end gUu
end aaa.aeP
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset gXp gXe gUy gwU
open aaq.gT8
namespace gUu
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq
def m(v j g s b u:ℕ):=
 v *ₙ (20 *ₙ v *ₙ (6 *ₙ g *ₙ b +ₙ 6 *ₙ u *ₙ j) +ₙ 12 *ₙ g *ₙ u *ₙ s -ₙ 220 *ₙ g *ₙ u *ₙ v)
def h(v j g s:ℕ):=
 (120 *ₙ j *ₙ v +ₙ 18 *ₙ g *ₙ s -ₙ 220 *ₙ g *ₙ v) *ₙ v ^ₙ 2
def p4(z k n:ℕ):=
 let x:=z +ₙ k
 let y:=x -ₙ (n -ₙ (n -ₙ (z /ₙ k +ₙ 1))) *ₙ k
 (g7x k x +ₙ g7v k y -ₙ (g7v k x +ₙ g7x k y)) /ₙ (30 *ₙ k)
def p3(z k n:ℕ):=
 let x:=z +ₙ k
 let y:=x -ₙ (n -ₙ (n -ₙ (z /ₙ k +ₙ 1))) *ₙ k
 (g7X k x +ₙ g7V k y -ₙ (g7V k x +ₙ g7X k y)) /ₙ (4 *ₙ k)
def raw(h z k f q n:ℕ):=p4 z k n *ₙ f /ₙ (17280 *ₙ h ^ₙ 2 *ₙ q)
def center(h z k f q n:ℕ):=
 p4 (z *ₙ (2 *ₙ f) -ₙ q) (k *ₙ (2 *ₙ f)) n *ₙ f /ₙ (17280 *ₙ h ^ₙ 2 *ₙ (2 *ₙ f) ^ₙ 4 *ₙ q)
def gUJ(h z k n:ℕ):=
 (z *ₙ p3 z k n -ₙ p4 z k n) /ₙ (4320 *ₙ k *ₙ h ^ₙ 2) +ₙ 1
def count(R:gwX)(j g B U:ℕ):=
 (R.offset.toNat +ₙ R.b.toNat *ₙ j +ₙ R.u.toNat *ₙ g +ₙ R.x.toNat *ₙ B +ₙ R.y.toNat *ₙ U) -ₙ
 ((-R.offset).toNat +ₙ (-R.b).toNat *ₙ j +ₙ (-R.u).toNat *ₙ g +ₙ (-R.x).toNat *ₙ B +ₙ (-R.y).toNat *ₙ U)
def base(h k c z d f n:ℕ):=
 center h z (k +ₙ c) f (c *ₙ f +ₙ d) n
def bGl(h k c z d f n μ t:ℕ):=
 let b:=base h k c z d f n
 let p:=gUJ h z (k +ₙ c) n
 let l:=d *ₙ t /ₙ f
 (1 ≤ₙ h) && (1 ≤ₙ k) && (1 ≤ₙ d) && (1 ≤ₙ f) &&
 (b +ₙ 2 +ₙ k *ₙ t ≤ₙ μ) &&
 ((p ≤ₙ l) || (p ^ₙ 2 *ₙ (c *ₙ f +ₙ d) ≤ₙ 4 *ₙ b *ₙ l *ₙ d))
def dXF(h k c z d f n μ t:ℕ):=
 let b:=raw h z (k +ₙ c) f (c *ₙ f +ₙ d) n
 (1 ≤ₙ h) && (1 ≤ₙ k) && (1 ≤ₙ c) && (1 ≤ₙ d) && (1 ≤ₙ f) &&
 (b +ₙ 2 +ₙ k *ₙ t ≤ₙ μ) &&
 (4 *ₙ (b +ₙ 1) *ₙ d ^ₙ 2 ≤ₙ t *ₙ k ^ₙ 2 *ₙ f *ₙ (16 *ₙ d +ₙ 27 *ₙ c *ₙ f))
variable{f k h' q c d n μ t:ℕ}
theorem g73(hk:0<k)(z n:ℕ):p4 z k n=aR3 z k n 4:=by
 unfold aR3
 rw[if_pos ⟨rfl,hk⟩]
 rfl
theorem g72(hk:0<k)(z n:ℕ):p3 z k n=aR3 z k n 3:=by
 unfold aR3
 rw[if_neg (show ¬(3=(4:ℕ)∧0<k) by omega),if_pos ⟨rfl,hk⟩]
 rfl
theorem aBP(hk:0<k)(h z f q n:ℕ):raw h z k f q n=aSb h z k f q n:=by
 unfold raw
 rw[g73 hk]
 rfl
theorem gUK(hk:0<k)(h z n:ℕ):gUJ h z k n=aR7 h z k n:=by
 unfold gUJ
 rw[g72 hk,g73 hk]
 rfl
theorem gUH(hk:0<k)(hf:0<f)(h z q n:ℕ):
  center h z k f q n=aRy h z k f q n:=by
 unfold center
 rw[g73 (show 0<k *ₙ (2 *ₙ f) from Nat.mul_pos hk (Nat.mul_pos (by decide) hf))]
 rfl
theorem bGl.sound{h z:ℕ}(hc:bGl h k c z d f n μ t=true):
  gjM h k c z d f n μ t:=by
 simp only[bGl,base,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at hc
 obtain⟨⟨⟨⟨⟨hh,hk⟩,hd⟩,hf⟩,hh'⟩,hp⟩:=hc
 have hk':0<k +ₙ c:=Nat.add_pos_left hk _
 rw[gUH hk' hf] at hh'
 rw[gUH hk' hf,gUK hk'] at hp
 exact⟨hh,hk,hd,hf,hh',hp⟩
theorem dXF.sound{h z:ℕ}(hc:dXF h k c z d f n μ t=true):
  gXl.dXF h k c z d f n μ t:=by
 simp only[dXF,Bool.and_eq_true,Nat.ble_eq] at hc
 obtain⟨⟨⟨⟨⟨⟨hh,hk⟩,hcc⟩,hd⟩,hf⟩,hh'⟩,hp⟩:=hc
 rw[aBP (show 0<k +ₙ c from Nat.add_pos_left hk _)] at hh' hp
 exact⟨hh,hk,hcc,hd,hf,hh',hp⟩
theorem count.eq(R:gwX)(j g B U:ℕ):
  count R j g B U=(R.offset+R.b*j+R.u*g+R.x*B+R.y*U).toNat:=by
 have split (p q:ℕ):p -ₙ q=((p:ℤ)-q).toNat:=by change p-q=_;omega
 have eq (a:ℤ):(a.toNat:ℤ)=a+(-a).toNat:=by omega
 unfold count
 rw[split]
 congr 1
 change ((↑(R.offset.toNat+R.b.toNat*j+R.u.toNat*g+R.x.toNat*B+R.y.toNat*U)):ℤ) -
  ((↑((-R.offset).toNat+(-R.b).toNat*j+(-R.u).toNat*g +
  (-R.x).toNat*B+(-R.y).toNat*U)):ℤ)=_
 push_cast
 rw[eq R.offset,eq R.b,eq R.u,eq R.x,eq R.y]
 ring
theorem count.eval(R:gwX)(j g B U:ℕ):
  (R.eval j g B U).toNat=giF*count R j g B U:=by
 rw[gwX.eval,count.eq]
 generalize R.offset+R.b*j+R.u*g+R.x*B+R.y*U=x
 unfold giF
 omega
end gUu
end aaa.aeP
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset gXp gXe gUy gwU
open aaq.gT8
namespace gUu
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq
def aav(G:gUy)(V:giA)(p:gUx)(l:ℕ)(R:gwX)
  (j g B U:ℕ):Bool:=
 let n:=count R j g B U
 let a:=giF *ₙ count G.fee j g B U -ₙ G.tax *ₙ (n *ₙ giF +ₙ 1)
 let k:=m p.v j g p.s B U
 let z:=m p.v j g p.s 144503 63003 +ₙ (p.base +ₙ p.aIb *ₙ (n))
 let h:=h p.v j g p.s
 let c:=m p.v j g p.s G.r G.w
 let d:=720000000000000 *ₙ n
 let N:=144500 /ₙ (G.r +ₙ V.b0) +ₙ 1
 (1 ≤ₙ n) && (1 ≤ₙ a) &&
 (dXF h k c z d p.f N a l || bGl h k c z d p.f N a l)
def coin(G:gXe)(A:gjB)(p:gUx)(V:giA)(L:gwX)
  (j g:ℕ):Bool:=
 let n:=count L j g V.b0 V.u0
 let k:=m p.v j g p.s V.b0 V.u0
 let c:=m p.v j g p.s A.r A.w
 let y:=m p.v j g p.s 144503 63003
 let h:=h p.v j g p.s
 let a:=gjc G.s G.t j g
 let x:=m p.v j g p.s V.b1 V.u1
 let z:=y +ₙ (p.base +ₙ p.aIb *ₙ (n))
 (1 ≤ₙ n) &&
 (x *ₙ p.slope ≤ₙ a +ₙ k *ₙ p.slope) &&
 bGl h k c z (720000000000000 *ₙ n) p.f (144500 /ₙ (A.r +ₙ V.b0) +ₙ 1)
 (a +ₙ k *ₙ p.slope -ₙ x *ₙ p.slope) p.slope
def aay(a b:ℕ)(f:ℕ→Bool):Bool:=f a && ((a =ₙ b) || f b)
def fuK(E:giA)(f:ℕ→ℕ→Bool):Bool:=
 aay E.b0 E.b1 fun j=>aay E.u0 E.u1 fun g=>f j g
def face(G:gUy)(E V:giA)(p:gUx)(l:ℕ)(R:gwX):=
 fuK E fun j g=>fuK V (aav G V p l R j g)
variable{G:gUy}{V E:giA}{p:gUx}{l j g B U:ℕ}
 {R:gwX}{F:gXe}{A:gjB}
theorem aDU{n:ℕ}{z:ℤ}(h:z.toNat=giF*n)(hn:1≤n):
  0<z∧z.toNat/giF*giF=z.toNat ∧
  z.toNat/giF=n∧720*z.toNat=720000000000000*n ∧
  z=((n*giF:ℕ):ℤ):=by
 unfold giF at *
 omega
theorem aav.sound(hc:aav G V p l R j g B U=true):
  G.g6O V p l R j g B U:=by
 simp only[aav,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at hc
 obtain⟨⟨hn,ha⟩,hd⟩:=hc
 obtain⟨hp,hr,hz,hy,hh⟩:=aDU (count.eval R j g B U) hn
 let x:=G.fee.eval j g B U
 let y:=G.tax*(count R j g B U*giF+1)
 have hf:x.toNat=giF*count G.fee j g B U:=count.eval ..
 have haa:1≤giF*count G.fee j g B U-y:=ha
 have hq:(G.tax:ℤ)*(R.eval j g B U+1)=y:=by
  dsimp only[y];rw[hh];push_cast;rfl
 have hnn:0≤x-y:=by omega
 have hi:(x-y).toNat=giF*count G.fee j g B U-y:=by omega
 refine⟨hp,hr,by rw[hq];exact hnn,?_⟩
 unfold gXl.charge
 rw[hz,hy,hq,hi]
 exact hd.imp dXF.sound bGl.sound
theorem coin.sound(hc:coin F A p V R j g=true):
  F.coin A p V R j g:=by
 simp only[coin,Bool.and_eq_true,Nat.ble_eq] at hc
 obtain⟨⟨hn,ha⟩,hd⟩:=hc
 obtain⟨hp,hr,hz,hy,_⟩:=aDU (count.eval R j g V.b0 V.u0) hn
 refine⟨hp,hr,ha,?_⟩
 rw[hz,hy]
 exact bGl.sound hd
theorem aay.sound{a b:ℕ}{f:ℕ→Bool}(h:aay a b f=true):
  f a=true∧f b=true:=by
 simp only[aay,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at h
 exact⟨h.1,h.2.elim (fun e=>e ▸ h.1) id⟩
theorem fuK.sound{f:ℕ→ℕ→Bool}{P:ℕ→ℕ→ Prop}
  (hf:∀x y,f x y=true→ P x y)(h:fuK E f=true):vertices E P:=by
 obtain⟨a,b⟩:=aay.sound h
 obtain⟨a,b'⟩:=aay.sound a
 obtain⟨c,d⟩:=aay.sound b
 exact⟨hf _ _ a,hf _ _ b',hf _ _ c,hf _ _ d⟩
theorem face.sound(h:face G E V p l R=true):G.g6N E V p l R:=by
 apply fuK.sound _ h
 exact fun x y=>fuK.sound (fun _ _=>aav.sound)
end gUu
end aaa.aeP
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset gXp gXe gUy gwU
open aaq.gT8
namespace gUu
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq
variable{G:gXe}{A:gjB}{H:gXd}{E V:giA}{p:gUx}
 {L M:gwX}{B:gUy}{a i:ℕ}{wide pay:Bool}
def bmB(E V:giA)(p:gUx):Bool:=
 let k:=m p.v E.b1 E.u1 p.s V.b1 V.u1
 let y:=m p.v E.b1 E.u1 p.s 144503 63003
 let x:=max (144503*20*p.v) (63003*p.s)
 (1 ≤ₙ p.v) && (33 *ₙ p.v ≤ₙ p.s) && (1 ≤ₙ p.f) && (1 ≤ₙ p.rate) && (1 ≤ₙ p.base) &&
 decide (gXK p.pivot p.base p.aIb (p.rate*y*x) k p.f (p.s*p.v))
def loop(B:gUy)(E V:giA)(p:gUx)(L M:gwX):Bool:=
 bmB E V p && (p.last ≤ₙ p.slope) &&
 face B E V p p.slope L && face B E V p p.last M
theorem loop.sound(hc:loop B E V p L M=true):B.g69 E V p L M:=by
 simp only[loop,bmB,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at hc
 obtain⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩:=hc
 exact⟨a,b,c,d,e,f,g,face.sound h,face.sound i⟩
def low(G:gXe)(A:gjB)(V E:giA)(p:gUx)(i:ℕ):=
 bmB E V p && decide (gw2 p E) && decide (gXA E i) &&
 fuK E (coin G A p V (gXe.flat E i))
theorem low.sound(hc:low G A V E p i=true):G.small A V E p i:=by
 simp only[low,bmB,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at hc
 obtain⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩:=hc
 exact⟨a,b,c,d,e,f,gw2.sound g,h,fuK.sound (fun _ _=>coin.sound) i⟩
def upper(G:gXe)(A:gjB)(H:gXd)(V E:giA)
  (p:gUx)(i:ℕ):=
 decide (gw2 p E) && decide (gXA E i) &&
  loop (G.extra A) E V p (gXn H E i) (gXm H E)
theorem upper.sound(hc:upper G A H V E p i=true):G.g7b A H V E p i:=by
 simp only[upper,Bool.and_eq_true,decide_eq_true_eq] at hc
 exact⟨gw2.sound hc.1.1,hc.1.2,loop.sound hc.2⟩
def main(G:gXe)(A:gjB)(H:gXd)(V E:giA)(a:ℕ)(wide:Bool):=
 let F:=(width H).aEe E V
 let p:=gUx.gXo E F a wide
 decide (p.primary E wide) &&
  loop (head G A F) E F p (G.low A H E (a%8)) (G.high A H E (a%8))
theorem main.sound(hc:main G A H V E a wide=true):G.g7a A H V E a wide:=by
 simp only[main,head.eq,Bool.and_eq_true,decide_eq_true_eq] at hc
 exact⟨hc.1,loop.sound hc.2⟩
def both(G:gXe)(A:gjB)(H:gXd)(V E:giA)(a:ℕ):=
 let F:=(width H).aEe E V
 decide (gXA E ((a%8)%4)) &&
  decide ((G.low A H E (a%8)).ordered (G.high A H E (a%8)) E F) &&
  main G A H V E a false && (if (a >>> 3)%64=0 then main G A H V E a true else true)
theorem both.sound(hc:both G A H V E a=true):G.g68 A H V E a:=by
 simp only[both,Bool.and_eq_true,decide_eq_true_eq] at hc
 obtain⟨⟨⟨h,h'⟩,hl⟩,hr⟩:=hc
 refine⟨h,h',main.sound hl,?_⟩
 split
 · rename_i h
   exact main.sound (by simpa only[if_pos h] using hr)
 · trivial
end gUu
end aaa.aeP
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset gXp gXe gUy gwU
open aaq.gT8
namespace gUu
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq
def round(a b:ℕ):=(a +ₙ b -ₙ 1) /ₙ b
def top(a b:ℕ):=bif a ≤ₙ b then b else a
def aLs(a b:ℕ):=bif a ≤ₙ b then a else b
def msb(n i e:ℕ):=bif Nat.shiftRight n (e +ₙ i -ₙ 1) =ₙ 0 then e else e +ₙ i
def flt(n:ℕ):=
 let k:=(n -ₙ 1) /ₙ 65535
 let e:=msb k 1 (msb k 2 (msb k 4 (msb k 8 (msb k 16 (msb k 32 0)))))
 Nat.shiftLeft (round n (Nat.shiftLeft 1 e)) 6 +ₙ e
def basis(p:gUx)(A:gjB)(E V:giA)(R:gwX)(i:ℕ)(mode:ℕ):=
 let j:=bif i %ₙ 2 =ₙ 0 then E.b0 else E.b1
 let g:=bif i /ₙ 2 %ₙ 2 =ₙ 0 then E.u0 else E.u1
 let x:=bif i /ₙ 4 %ₙ 2 =ₙ 0 then V.b0 else V.b1
 let y:=bif i /ₙ 8 %ₙ 2 =ₙ 0 then V.u0 else V.u1
 let n:=count R j g x y
 let d:=720000000000000 *ₙ n
 let k:=m p.v j g p.s x y
 let c:=m p.v j g p.s A.r A.w
 let h:=h p.v j g p.s
 let z:=m p.v j g p.s 144503 63003 +ₙ (p.base +ₙ p.aIb *ₙ n)
 let l:=144500 /ₙ (A.r +ₙ V.b0) +ₙ 1
 let B:=base h k c z d p.f l
 let P:=gUJ h z (k +ₙ c) l
 let a:=bif B =ₙ 0 then P else aLs P (round (P ^ₙ 2 *ₙ (c *ₙ p.f +ₙ d)) (4 *ₙ B *ₙ d))
 let co:=round (p.f *ₙ a) d
 bif mode =ₙ 1 then co else
 let b:=raw h z (k +ₙ c) p.f (c *ₙ p.f +ₙ d) l
 let ct:=round (4 *ₙ (b +ₙ 1) *ₙ d ^ₙ 2) (k ^ₙ 2 *ₙ p.f *ₙ (16 *ₙ d +ₙ 27 *ₙ c *ₙ p.f))
 bif B +ₙ k *ₙ co ≤ₙ b +ₙ k *ₙ ct then co else ct
def restore(G:gXe)(A:gjB)(H:gXd)(E V:giA)
  (m i code c:ℕ)(wide:Bool):=
 let w:=Nat.shiftLeft (Nat.shiftRight c 8) 44
 let p:=bif code =ₙ 0 then
   bif wide then gUx.decode E V 5440 117 5821000000 354069 w
   else gUx.decode E V 7320 185 2370000000 354069 w
  else gUx.gXo E V (Nat.shiftLeft code 3 +ₙ Nat.shiftLeft w 9) false
 let L:=bif m =ₙ 0 then G.low A H E i else bif m =ₙ 1 then gXe.flat E i else gXn H E i
 let M:=bif m =ₙ 0 then G.high A H E i else bif m =ₙ 1 then L else gXm H E
 let a:=basis p A E V L (c %ₙ 16) m
 let b:=bif m =ₙ 1 then a else basis p A E V M (Nat.shiftRight c 4 %ₙ 16) m
 flt (top a b) +ₙ Nat.shiftLeft (flt b) 22 +ₙ w
def g8e(G:gXe)(A:gjB)(H:gXd)
  (E V:giA)(m z:ℕ):=
 let code:=Nat.shiftRight z 3 %ₙ 64
 let W:=bif m =ₙ 0 then (width H).aEe E V else V
 let left:=restore G A H E W m (z %ₙ 8) code (Nat.shiftRight z 9 %ₙ 16777216) false
 let right:=bif code =ₙ 0 then restore G A H E W m (z %ₙ 8) code (Nat.shiftRight z 33) true else 0
 z %ₙ 512 +ₙ Nat.shiftLeft left 9 +ₙ Nat.shiftLeft right 69
def g8d:ℕ:=0x600e806600000010074031000000080382199000000401d10cc000000200c00030000001007403600000018038058d000000c01c0397800000200e0066000000300794b44000000803a6109000000c01d00dd800000600f08e8c00000300784696000000803aa2c8000000c01d008a800000600ea852000000300794a94000001803a22cc00000040196125800000200e8844400000100754290000001803aa19a000000c01c11c6000000600e8863000000100740b1c0000008034644b00000040192025800000600e0823c00000100744b340000008035420a000000401a9105000000600e887280000030074434000000080326008000000c01c00d0000000600e0168400000300680c1c0000018038028d00000040190106000000600d1182c000001006c8910000001803e8108000000c01d4265000000600f20424000003007c061a000001803aa109000000c01d0165800000600c88938000003007c0a9a000001803c451b000000c01e028e800000600e00234000003006c041c000000803a00c8000000c01d00a6800000200d8803800000100744742000001803a038d000000401c01c6800000200e0063400000300740a9a00000080380108000000401b1004000000200e0155400000100708b1a00000180364108000000c01b2064000000200d90320000003006c4358000000803a03a7000000401a1146000000200d0e03c000001006d47140000008034208e000000c01a1147800000600e9046000000300740240000001803807b7000000c01e02a7800000600d8132c000003006808140000018038058b000000c01e028f800000200e0162c000003007482400000018038052b000000c01a0305800000600d20020000003006c8a16000000803805b1000000c01b20c4000000600e8144c00000100780ad2000000803e052b000000401f029d800000600d80430000001007c0a7e000000803c0137000000c01b2088000000200f0051c000003006c0a460000008036058f000000c01b02c7800000600ea042000000300740f4e000000803827a3000000401b0166800000200e01b3c000003006c432000000080382194000000401c01d2800000600e0144c0000010070037a00000080360797000000401a3205000000200c9982c00000100694c140000008036268e000000401a1006800000200d88330000001006c01140000008032600f000000c01d3084800000600ea9668000003007543300000018036278b000000c01d42c5000000600e286800000010075431000000080382189000000c01d13cd800000600e09e2c000003007442900000018038038b000000c01c03c5800000200d80a2c00000100754744000001803a25a6000000c01d11c7000000600e89a3800000300704994000001803825aa000000c01d01c7800000200eaae8c0000030074475c000000803a238e000000c01d11cf000000200d8912c0000010074172e000000803a05ae000000401c1367000000600e0869000000300704b1c000000803a2196000000401c3547800000200e9aa3c0000010070459c00000180362b93000000c01c11d5800000200cb402c0000010064a096000000803824ca000000c01b51d5800000200d1c02c000001006d5116000000803622ca000000401c51c5800000200ca8820000001006c43500000008036a2ca000000401a5144000000200e89648000003006c0338000000803a05a6000000401a1505800000600e0863000000300704218000000803a21b8000000c01d00de000000200e8069000000100744318000000803a07a7000000c01b10a6000000200d09038000001006c411a0000008034208c00000040193307000000200d09a3c0000010064401600000180360190000000401c228b800000200e0149c0000010070039a000000803805cf000000401c00e7800000200d8171c000001006c0b6e000000803845a7000000401b2084000000200e10420000001006c8b2e000000803821a9000000401a6605800000600e80a3c00000300740f560000018034068f00000040193206000000200e0123c0000010068083a000000803a07ab000000c01c00ea000000200e016ac0000030074461c000001803a23a2000000c01d1087000000600e886700000030070499c0000008034284f00000040193427800000200c8013800000300704d1e000001803e056b000000c01d02d6800000600e116a400000300788a4e0000018032200c000000c01e228c800000600e9144400000300708a2e00000080340409000000c01a0206800000600e11444000003007c026e000001803805d5000000c01f229c800000200e00674000001007002160000008038459f000000c01e009b800000200e1143c00000100788a4e000001803c25a2000000c01f0086000000600d8892c00000300744334000001803c21aa000000c01f1284800000600f28d240000030078021c000001803e054f000000c01c22c8800000600d81b3c00000300740722000001803a07bf000000c01e00a6800000600f005240000030075571600000080382797000000401d5088800000200e08ef4000001007146120000008033220a000000c01d1287000000600f2964800000300744378000001803c230e000000c01e55c9800000600ea8e4000000100744510000000803aa392000000c01a1507800000600e81cbc000003006c099e000001803c0569000000c01b2267800000600d816fc00000100708b2e000000803a4527000000c01e00b4800000200e116640000030074072a0000018038019d000000401d01ca800000200e116f400000100654496000000803a23d7000000401c1186800000200e09c2c0000010074477e000000803822c8000000401c10c7000000200d8a82c000001006845160000018036468b000000c01a2010000000200d8083c000001006004180000008038028b000000c01e02a5800000600d0882c0000010070019600000080380193000000c01c22c9800000200f0148c000001007c0266000001803e013b000000c01e009d800000200f0143c00000100780a42000001803c453b000000401e009f800000200f8050c00000100780266000000803e0543000000401e229d800000200f005bc00000100704752000000803a030b000000401c03d5800000200e01f4c00000100704616000000803a030d000000401c11d6800000200e08eac00000100704772000001803c6509000000c0191125000000600f29424000003007513260000018038ab93000000c01e5595800000600e8865800000300740b34000001803e074b000000c01d0092000000600f9152c000003007c4e96000001803e030b000000c01f0087800000600e81cac00000300780e96000001803c274b000000c01d5445800000600e2aa2c0000010064409600000080322a4b000000401d55c9800000600e8ad2c00000100741196000000803aab8b000000401d55cd800000200ea8ea800000100754350000000803a288b000000c0195505800000600ea8c2c00000300704340000001803a218a000000401d02cf000000200e8165800000100744b2c000000803a00ce000000c01d10d6000000200f08c3c00000100784756000000803a0397000000401d12d5000000600e80e5c00000100740196000000803a238a000000401d11cf800000600e28b2c00000100686416000000803a628e000000401b3105800000600e0ab2c000003006c4116000001803620c8000000c01b11cd800000600d0aa2c00000100700d160000008038048b000000401c01ea800000200e01b2c0000010070411200000180360597000000401c228d800000200e11754000001007003a60000008034620d000000c01d2290800000600e01674000003007403360000018038070f000000c01d02a7000000600e8169800000100704d1c0000008030260c00000040197104000000600e8068000000300740b4a000001803c013d000000c01c02d3800000600f0952800000300784756000001803c8509000000c01b1365800000600e08324000001007402100000008032640a00000040197005000000200e00b3c00000100684d1c0000018038018c000000401c2064000000200f0149400000300788a72000001803c0130000000401e02a3800000200f1150c000001006c0992000000803a012f000000c01d00d2000000600e2042000000100700e1e000000803801a5000000c01c50c8000000200e01e5c00000100684c160000008032e00b000000c01c11c4800000200e28e2400000300704312000001803a038b000000401d15d1800000600e89a2800000100744f26000001803a23a6000000401c0267000000600d88630000001006c4c96000000803a038f000000c01c5045000000200e0ca2c000003007042100000008038a68a000000401b5045000000200e1a23c00000100694010000000803a24ca000000401d10d0000000200e89b2c00000100744f46000000803a039f000000401c01c7800000200c8202c00000100740a52000000803605b5000000401c008f800000200d180300000030074011c000001803a210a000000401c0547800000200c08930000001006084940000008032e608000000c01a1046000000600d0883c00000300748350000001803c452f000000c01f22b4800000600f015ac000003006c891a000001803c450d000000c01f00a0800000600f80514000003007c0a7a000001803a0517000000c01c02d7800000600e116bc0000030074437000000180380118000000c01f2287800000600d080300000030070032a00000180380591000000c01c1144000000200d2892c0000030064401c0000008038a10900000040192105000000600e806700000030074477c000001803aa2ca000000401d51c8000000600e88c540000030074477e000000803a4525000000c01c22cb800000200d9133c000001007402320000008038011d00000040186425800000600e8042c000003006845160000008034208a000000c01b2244800000600e11a2c000003007c8ad6000001803806cb00000040195004000000600e004a0000003007802660000018036448f000000401a2004000000200f914ec00000100780a86000000803e4543000000401e009d800000200f014b400000100780a5200000180380527000000401e0285800000200e8042c00000100704212000000803823af000000401c00d6800000600e01c2c00000100684c14000001803c6108000000c01a1025000000600e8822000000300704212000001803e8109000000c01a5125000000600fa84a4000003006c4328000001803e0109000000c01f0085800000600c8892c000003007c8a92000001803e470b000000c01e22a4800000600e00e4c00000300740f2e000000803c2b0b000000401d1345000000200e8ac2c00000300780616000001803a25ae000000c01d12e3000000200e896280000030074074e000001803a234f000000401d0067800000200d8ca2c000001006c61160000008032780b000000401c1047800000200e2822c00000300684d16000000803620c8000000401b2245000000600d01238000003006c491c0000008032200f000000401a220a800000200e0175400000100708ba2000000803845d3000000401c228c800000200e11724000001006c019600000080362489000000401a1104800000200d98a2400000100680012000001803a0529000000c01c00ce000000200e0166400000300740326000001803822cc000000c01d5285000000600e8053000000300700348000001803c0135000000401e008c800000600e00324000001006c081c000000803a22c900000040191207000000200c898380000010068c01e00000180360513000000401a0046000000600ea962800000300744a9400000080382389000000401a0025800000600e81328000001007545940000008032024a000000401c0067000000200e08338000001006d45160000008036a28a000000401d13d3800000600e09c3c0000010068cc14000000803a011f000000401c0289800000200d816540000010070099e0000008034040f000000401a0107800000200d189380000010070011e0000018038288f000000401c1347800000600d91238000003007c0a6a0000018038450f000000401c02e2800000600f00688000003006c0814000001803a030f000000c01b1007000000200e28a2400000300794744000001803ca30a000000c01d11cb000000600e81444000001007001120000008038008d000000401b2246000000200d1103400000100708b3a000001803a07af000000c01c0265000000200cba82c000003007c0ada000000803804cb000000401c2245800000600e1048000000300708a3600000180380523000000c01d2289800000600f115ac0000010078024e00000180380120000000c01e00a1800000200f0050c000001006c8b26000000803c0533000000401d0187800000200e89eac00000100744752000000803a230f000000401c01d6800000200e0042400000100684410000001803c25aa000000c01d00d6000000600e9042400000300784a12000001803a848a000000c01d55c9800000600e8022800000300700d140000018036028b000000c01d0367800000200e8ae6c000001007942100000018038288b00000040192125800000200e8aeac00000300740b5c0000018036068e000000c01d01d7800000600e80e7c0000030068449c0000008038a2cb000000401a1127000000200e2aa2c000001006960160000008038019400000040191306000000200d0983800000100708b5e000000803a052b000000401c22d6800000200e116ec000001006c0b7a0000008034660b000000401b3244800000200d9123c0000010074091c0000008032824a000000401b1205000000600f004a0000003007802800000018036018c000000c01b0066000000200e1162c0000010074025a000001803aa188000000c01b00c4000000200ca80280000030074419400000080382a8f000000401d0267000000200e892380000030070551e0000018036228f000000c0191106000000600d09828000003007c8a62000000803c0121000000c01f1084800000600f0842800000300780a92000001803c054d000000401d5284800000200ea822000000300755596000001803aa392000000c01c02cb800000600e09b3c000001006c51160000008034a20b000000401a1345000000600e0122c00000300708916000001803806cf000000c01c03cb800000200d0183c00000300700b26000001803804cb000000c01e22b4800000600f004fc00000300780a76000000803e4533000000401e2299800000200f015bc000001006c0d1600000080382397000000c01d2385800000600f80434000003007c8a82000001803ea109000000c01f5284800000200c8802000000300795616000000803aa19200000040193025800000200e88b2000000300704514000001803a259e000000c01d10cf000000600e8963800000100755596000000803a208b00000040196525800000200e0222c000001006845140000008032620c00000040193007000000200c1883000000300700a2e000000803801a9000000401c5164800000600e08b2400000300740b1400000180382309000000c01d13d1800000600da82200000010068c01000000080364190000000401a0007800000600d80238000001006cc414000001803a0515000000401e228c800000600f814e40000030070091a0000018036260a000000c01c00c8800000600d8883800000300740116000001803626cf000000401b1367800000200ea8e440000030070061a000000803822cc00000040197c05800000200c19830000003007089120000018036048f000000c01a1205000000200e0064000000100708912000001803e0537000000c01c028d800000600f014fc00000300788a86000001803c0147000000401d0385800000200e88e44000003007d4612000001803e8529000000c01d42c9000000600e006b000000300704322000001803a0592000000c01b0044800000600f88c2c00000300700f2600000080362a4b000000c01e1186800000200e8ae2c00000100755616000000803a2308000000401a1025800000600f0042c000003006c4414000001803a234b000000c01d12cb000000200e893380000010074431c000001803a02cf000000c01c0267000000200cba12c0000030070011e000001803822cb000000c01d11c7800000600e08b3c000001006444960000008038288f000000401c1845800000200d0c02c00000100788a120000008034a40a000000401c00c8800000200d0803c0000010064d4160000008032660c000000401d228f800000200e9145c00000100700b52000000803844cd000000401c02de800000200e116e400000100708b560000008036648b000000401b1045800000600e804740000030070019a0000008036000e000000c01b0064000000200c0803000000300754190000001803a0188000000c01d13c5800000200e88e9c000001006d49140000008032600b000000401c0045000000200d8883c00000300700350000001803c0541000000c01c00cc000000600f88c2400000300788a1e0000018036000e000000c01b0146800000600e08e5c000003007043280000008036408c000000c01e0094800000200e914340000010069c016000001803e016b000000401c0285800000600d81a3c00000300780a7200000180344008000000401d2287800000200f804ac00000300780ade000000803a2109000000c01c0084800000600e28220000003006d4914000001803ca10a000000c01f5585800000600e80e4c00000300704f26000000803aa0ca000000401d5184800000200caa92c00000300740a1c000000803a23af000000c01d11d1800000600d88228000003006c55160000008032704b000000c01c0086800000200d1a82c00000100700b5e00000080380525000000401c2265800000200d98a2c0000010068c412000001803802cd000000c01c11c5800000200da9a2800000100744210000000803800cc000000401b3044000000200c81038000003006c081c0000018038450d000000c01e0298800000600f014f4000003007401900000018036240a000000c0191107000000200e8022c00000300740b3c000000803aa109000000c01d5065000000600e88e5000000100748a3a000000803644cd000000401d11c8000000600f815bc00000300780ada000001803e013f000000c01f029f800000200f014dc000003007d0a120000018040450b000000c01d1365800000600d8802800000100745726000000803cab0b000000401d5265000000200e88e5c00000300744618000000803a2a8f000000401a1c05800000200d8122c000001007043220000008032e20b000000c01c028f800000600f0049c00000300744330000001803a22ca00000040193127000000600e016a400000300700a2a0000018034220a000000c01c01ca800000600e81638000003006c8918000001803c4525000000c01d228c800000600e0143c0000010070072a0000008036200a000000c01d1387800000200d3a82c000001006c00160000008032620b000000c01a0046000000600f814ec00000100704d96000000803622cd000000c01e5084800000600e89eac00000300705616000001803a20ce000000c01c1066000000200e18a3c000003007041160000008034624b000000c01d0185800000200e0164c0000010070019a0000008034680f000000401c02cb800000200e814bc00000100708b1200000080384595000000401b02cb800000200d91324000001006c4112000000803aa0c8000000c01d12d1000000200c30928000003007c0a8a000001803e0108000000c01a0107000000200d1082800000300704f2e0000018036228e000000401d028b800000600f00c3c00000100700192000001803a0128000000c01f02a3800000200e81c3c0000010070021a0000008036048a000000c01a1125800000600d0802800000300700516000001803a268b000000c01b1146800000200e883280000030074474e0000018038270b000000401d3147800000200e18a38000001007555160000008034b80b00000040195125000000200e08e4c000001007001160000008034000b000000401c028c800000200e0146c0000010060449c0000008036058d000000c01a0006000000600c800380000030064041c0000008038a08a000000c01b1347800000200e006540000030074472400000180384110000000c01d00c8000000600e10460000003007c0286000000803c012f000000401c1167800000600e2122800000300754514000001803a21a8000000c01b0245800000600e8933800000300745516000001803a210c000000401c5445800000200e0144400000100700d1e0000008034000a000000401d0296800000200e01734000001006840120000008038048a000000c01c02d2800000200e006200000010064441e000000803805a1000000401c22d0800000600e814840000030078021a00000180382394000000401c0244800000200e8042400000100700b3a000001803e0129000000c01e0291800000600f114cc000003006c011a000001803aa08a000000401c51c8800000600f11c2c00000300755616000001803a20cc000000c01d11d7800000600e88eac00000300704d1c000001803826cb000000401c0166800000200c98838000001006ccd16000001803a01a8000000c01e0287000000600e914940000030074459c0000008032c80b000000c01f0298800000200d0002000000100740a1e000000803820c800000040193125800000200ea8420000003007443240000018038230d000000401a1407800000200d9132c0000010074023a000000803805a7000000c0190006000000600e016b400000300740b2c000000803aa190000000c01d2287800000600f014d400000300748a1a000000803a2190000000c01f0095800000600f914ec000003007c028e000001803c0537000000401e0095800000200e08330000003007543240000018036068b000000c01d11c5800000200caa12c0000010064d49600000080346208000000401c0287800000200c980280000010068c41c000001803c0545000000401c0146800000200e9145400000300744212000000803a02cf000000c01c2284800000600f8150400000300740a5e000001803a258a000000c01d12d5000000600d81224000003007002180000008038a48a000000401c1184800000600e88e6c00000100645096000001803a2308000000401b1545800000200f1142c0000010070451a00000180384108000000401d5045000000600e9147400000100700b1a000001803a2194000000c01c2289800000600e9148c00000300780a660000008036a088000000401d1165000000200e8023c00000300704190000001803a259a000000c01d1187800000200d3882c00000300704726000000803a238f000000c01e1187800000200e8142c00000100708b520000008036028f000000c01c00c4000000600ea8c24000001007c8a56000001803c2109000000c01a1004000000200d0a92c00000100744190000001803a2b0b000000401d11cd800000200e9144400000300700a160000008036268f000000401b0045800000600e08620000001007145140000008032424a000000c01d5265000000600ea864000000300700d1e0000008038a088000000401d11d1800000600e0aa2c00000100740a22000000803822cb000000401d0092800000600e08b340000010065841400000180380194000000c01f0287800000200e09e4c00000300700d160000018038208a000000401b0047800000200e016b4000001006c019a0000018034040e000000c01a0004000000600f814cc000003007c8a66000001803e270b000000c01c5145800000600e00a3c0000010074411c000001803a051b000000401a1006000000200e1144c00000300740328000001803a052d000000c01a0007000000200e08b2400000300748a360000008032e24a000000c01b1146000000200e88e2c0000010064d01600000080384515000000401d028d800000200e8148c000003007c025a000001803c0543000000c01f0286800000600e9042000000300704320000000803a20ce000000401b1047000000600e8049400000100754514000001803a010d000000401c0246800000600f81c2c00000300754b24000000803a22ce000000401e1185800000200d3202c0000010074024200000080384511000000c01e0097800000200f0149c000003007c0a16000001803aa108000000401c0147800000600e29a2800000300744a140000008036068f000000c01d0066000000200f1148c00000300700320000000803aa48a000000c01c1185800000600e88e7c000003006c411c0000008034240a000000c01d028c800000600e8147c000003006c4d1c0000008034c20a000000c01c02ca800000600f004ac0000030078021800000180382391000000c01e2084000000600e89e4c000001006c4496000000803a228e000000c01a1007000000200e9144c00000100708a1a0000008038268b000000401d1245000000600e88c3400000100700a3e00000080380589000000c01d1047000000200d8882c00000100744e16000000803a2acb000000c01d0084800000200e0164400000300740a4600000080384591000000401b0044800000600e88e5c0000030078025a000001803c030d000000401a5005000000200e8148400000100700a2e00000180382395000000c01b2046000000600e814ac00000300704518000001803a22cf000000401d0286800000200e1132400000100788a4200000080382391000000401b0267800000200e1164c0000030070099a0000008036200b000000c01b2245000000600f9150c00000300780a8e000000803a23ab00000040191427800000600e0142400000300740e1e0000008038268a000000c01c0064000000600e80c3400000100685096000000803a0519000000c01a1125000000200e88228000001006c4d16000001803c4521000000c01f02a1800000200e88e4c00000300744310000001803e452f000000c01e2291800000600f004200000030074451e00000080342008000000401a1107800000200e00320000003007c0a560000008032c84b00000040197405800000200e8145400000300780a4a00000180384088000000c01b1345800000600f01c3c000001007446120000018036208c000000401c5145800000200d8a02c00000300740e1600000080382289000000401d0093800000200c8003800000300780212000001803a228a00000040191006000000600e8149c0000030074491c000000803a230b000000401a1005800000200e014740000010068401c000001803e012f000000401b0047000000200d88a2800000100700b4a0000018036048d000000401a5405800000200e102200000010070459a0000008032200e000000c01c1046000000200e08e5400000100748a160000008034600a000000401c2285800000600e003300000010068041c000001803e052d000000c01e0290800000600d9122c0000030074099c0000008036228f00000040190006000000200e0923800000100700a12000001803ca50a000000c01c1345800000600ea9228000003007149140000008032c24a000000401b2246800000600f9142400000100780a560000008038208c000000c01c2285800000600e882280000030070491c0000008036028d000000401b2245800000600e80430000003006c45160000008034e80b000000401b1245000000200f014bc000003007946120000008032684b000000401d0284800000600e00420000003007441900000008034200a000000401a3005800000200e9148c0000010068441a000000803a228a000000401a1106000000600e88b2c00000100788a56000001803a050f00000040191127000000200d0a02c00000300744b24000000803a4521000000401b0244800000200d089280000010068041a0000008036220e000000401c1146000000600f0149c000003007446120000008036208c000000401c02ca800000600f014340000030068441c000001803c050f000000401c0264800000200d38828000003006c4d14000000803a4509000000401a0007000000600e88a38000003006c49140000008034224b000000c01c1147800000200d01034000003007c0a12000001803c070b000000c01d11c9800000600f814a400000300794210000001803e450b000000401b2244800000200e013340000010064c4140000008036048f000000c01e1285000000600f0142c00000100748a360000008034680b000000c01d0285800000200d0003000000100748a320000008038208e000000c01c0047000000200c8892800000300700a1a000001803a2190000000401d028f800000200e002380000030070411c000001803a0525000000c01f2294800000600e814740000010070551600000080384509000000401c028a800000200e002300000010064041c000001803a24ca000000c01c1147000000200c088300000010070011000000080364088000000401d1545800000200e8149400000300704d140000008034220b000000401a0006800000600f1142c000001006c451c0000008038208b00000040193125000000200d80220000001007045100000008036228c000000c01d1185800000600f114240000010068081c000000803a0527000000401b1105000000200d89a28000001006c4114000001803a048e000000401b0247000000600f114a4000001006c011a000001803a450b00000040197105000000200d88a240000010074459e000000803a051d000000401b1144000000200d81334000003007c0a5e00000180362088000000401c0286800000600e88a2c00000300744e16000001803c2309000000c01f2295800000600e8842000000300748a120000008034a20a000000c01d1245000000200c8883000000300788a56000001803c230b000000401d1165800000600e002300000010074451e0000008034620b000000c01c1044000000600d90220000003007045160000018036048e000000c01e0284800000200d88a2c00000300740a12000001803a050d000000401c1045000000200d088280000010070451400000180380088000000c01e1385800000600f08420000001006c4110000001803c052d000000c01d0084000000600e0122800000300780a5200000080382088000000c01b0046000000200d802300000010070091c0000008034620a000000c01e0297800000600f014ac000001006c451a0000008038228e000000c01b0044000000200e0a22c0000010064441c0000018036048a000000401c1245000000600e092280000010070451e0000018038048e000000401b0246800000200d08838000001007445160000008038228bc01d45c01f4701e00e01600f0101b0074030078000d803801803c0004c01e01c0200101e00e80600f9000300780f007c080f803801803c0000c01d02c01e2201e00e99600f9100b0078c3007c8001803c01803e0405c01e01c0200202e00f28600fa9007007557007d1007803c21803e0004c01e11c01f1102a00f2aa0102a80f00744b007c480d803a03803c0207c01d15c01e1501e00e88e00f8801b007443007c4c0d803a23803e2206c01d13c01f1203600e09600f0901b00740b00780805803821803c2000c01c03c01e0301e00e80e00f0181f007417007c100f803c8f80408c03c01e02c0200201600f20600fa000700790b007d0803803c2380400001c01e11c01f0301e00f00600f81007007917007d1007803a01803e0403c01e00c01f2201e00e80600f9100f00780900808807803c0780400003c01d03c01f2201e00f0860101000300784f007c8c07803c21803e4000c01e44c0204401e00f2ae00fa280f00795700815c07803c03803e0203c01e11c01f0101e00f09600f81007007443007c0005803c23803e2401c01e11c01f1000e00f08e00f8000f007913007d1007803a21803e2003c01d00c01f0003e00f00e00f8081700784b007c480d803c23803e0205c01e55401f1501e00f08a00f8880f007443007c0009803c2380402207c01d03c01f0201e00f08600f8000b00794b00814803803a07803c0603c01c03c01e0303e00f2960102900b00790b00810805803ca5803e8401c01e51c0204200e00f08e00f81007007801007c000f803c04803e0407c01e00c0200002e00f09e0101180f0078030080080b803a23803e0203c01e10c0200000e00f0860100000300784700804c07803c0380400205c01e13c01f0201e00f08601001007007807007c0c07803a01803e0006c01d44c01f4401e00ea8600fa8003007843007c4009803a21803e2004c01d54c01f5401a00f08a0100880f007543007d4005803a03803e0607c01d15c01f1503e00f3160103100700784f00808807803a01803c0007c01d00c01e0000600e90600f9000300740f007c8c07803ca3803ea401c01e40c0204000e00e80600f8000300754b007d0805803c01803e0403c01d02c01f0201e00f01200f9100f00780300800009803c4580400403c01e20c0200000e00f09601001007007403007c0009803a25803e0406c01e15c01f1501a00eaaa00faa80f00700b00780805803ca580408402c01d02c01f2201e00f1160101100b007843007c0803803c0180400401c01e51c01f5000e00f0160101100b007943007d0001803c21803e2000c01e11c0200201e00ea2e00fa200f00740f00780c0f803a03803e0203401e55401f5501e00e88e00f8881d007855007c5407803a23803e0207c01e02c01f2203e00f2860102900700748b007c8807803a01803e0002c01d23c01f2301e00f01e00f9100f007557007d1407803ca3803ea201c01d15c01f1501e00f0060100000300794b00810803803c4480404403c01d02c01f2201200e8aa00f8a80f00794300810803803c4780404603c01e51c0205100e00f08e0100180f00784b007c4805803a8b803e8a03c01d02c01e0203600f20600fa0003007801007c0007803c47803e4603c01e50c0204000600e89600f8900b00794700814803803c07803e4603c01e00c01f0002e00e89600f8100b007417007c140f803c4180404001c01e00c0200001e00ea1600fa100b00790300810001803c2780400403c01e03c0200301e00f01e00f8100f007847007c4c07803c47803e4403c01e50c0205000600f29600fa1009007845007c4407803c0180404000c01e00c01f0001e00f01e0101180f00794700814003803a07803e0607c01d11c01f1301e00e80600f8000f007843007c0001803c2780402603c01e00c01f0001600f00600f80007007803007c0009803cab8040aa03c01f22c0202201e00f01e0100100f00754b007d4805803c8580408401c01e02c01f0203600e80e00f8081f00740f007c0c07803ca1803ea000c01e03c01f0301e00f00600f90003007803007c000f803c85803e8402c01e22401f2201e00f09600f8100b00780f00808807803a27803e0603c01e02c01f2201600f1060101000300748b007c8805803c45803e4402c01d02c01f0201600f09e0100180f00780b00808806803a22803e2203c01e02c0200200e00f09e00f8180f007803007c0001803c2380402203c01e02c01f0202e00e81600f8101b00788f00808807803c05803e4403c01e02c0200202e00f00601000007007883007c8001803c0180400007c01e52c01f5201600f01600f9100700788b007c8803803c05803e0402c01e55c01f5501e00eaae00faa80f00780b0080880f803c27803e2603c01e02c0202200e00f01600f8100700744f007c4c07803c0580400403c01e11c01f1101e00f11600f9100f007447007c4407803c4580404401c01e02c01f0203e00f01600f8100f00780b0080080f803c4580404403
def counter:ℕ:=0x401b1204a00d810a50064006280324009401b020ca00c81065006c006280340031401a001ca00c810450064c41280342210c01b2210e00c88947006488c0803666084015222c200c00165006088d180306650c0192228200b91165006488b38036441140190204a00c98025006c884280324421401a0104a00c990250068c412803244184018332c200b999630068884280304459c0190030a00d000a50064005280344009401a2214e00d81025005c88a18032445940152228200d010a5005c009280340020401b0208a00c199430068004380360009401a1108a00c88947006c881080322248401a3004a00d19843006088b0803424094017222c200d19025006440128030000840190010e00d199210064003280320059c0182228200d91045006c401280320011c019002ca00c9112300644490802e4448401a0210e00b08923006400a3802c0048c0181124200c80021006c0012803200094019220ce00d11061006400a38032445140182230200c911470068882280324409c01a000ce00d1106700684493802e2248c01b1104a00d110870064889080324411401a000c200c999230058889180340008c01a0008e00d9982100548890802e000a40151124200c88825006c441280342009401a0010e00d910250068083280324449401b0204a00d91027006888208030445140153324200d010470064889280320049c0163324600c999210068883080324410c0182224200b9982300640092802e2208c0191124a00d000670068441180340009c01a1105200b00121006088b08034001040182224a00b8882b005ccc908032224940182228200d01025006044938030224a401a0008e00d110230060cc9080306608401a0004200d11065005844958034440940180024a00b11121006044958034220940182224200b88921006888208034000940173324200c089210058cc908034441140192204200b8892b0068cc108030220840161124200d088290060cc908030220a401a2204200d11025006844108032660840191104200c888290068441280346608
def steps(m n:ℕ):=bif m =ₙ 0 then (bif n %ₙ 2048 ≤ₙ 251 then 27 else 19) else 16
def g77(m n:ℕ):=
 bif m =ₙ 0 then
  let i:=n %ₙ 2048
  let x:=(Nat.shiftRight g8d (57 *ₙ i)) %ₙ 144115188075855872
  let y:=x +ₙ Nat.shiftLeft (Nat.shiftRight n 11 %ₙ 256) 23
  bif i ≤ₙ 251 then y +ₙ Nat.shiftLeft (Nat.shiftRight n 19 %ₙ 256) 47 else y
 else
  let x:=(Nat.shiftRight counter (33 *ₙ (n %ₙ 256))) %ₙ 8589934592
  x +ₙ Nat.shiftLeft (Nat.shiftRight n 8 %ₙ 256) 23
def parse(G:gXe)(A:gjB)(H:gXd)(V:giA)(m:ℕ):
  ℕ→ giA→ℕ→ gwS×ℕ
 | 0,_,_=>(.skip,0)
 | d+1,E,n=>
  gUd n fun n=>
  let tag:=n %ₙ 4
  let adu:=Nat.shiftRight n 2
  bif tag =ₙ 0 then (.skip,adu)
  else bif tag =ₙ 3 then
   let z:=steps m adu
   (.pay (g8e G A H E V m (g77 m adu)),Nat.shiftRight adu z)
  else
   let w:=tag =ₙ 2
   let l:=parse G A H V m d (E.giS w false) adu
   let r:=parse G A H V m d (E.giS w true) l.2
   (.fork w l.1 r.1,r.2)
def grade(G:gXe)(A:gjB)(H:gXd)(W:gXk)(m n:ℕ):=
 let E:=if m=0 then W.E else if m=1 then gwW else whole H
 (parse G A H W.V m 20 E n).1
variable{G:gXe}{A:gjB}{H:gXd}{E V:giA}{p:gUx}
 {s l r:gwS}{a i:ℕ}{wide pay:Bool}
def g71(G:gXe)(A:gjB)(H:gXd)(V E:giA)
  (pay:Bool):gwS→Bool
 | .skip=> !decide (G.eligible A H V E)
 | .pay a=>pay && gUd a (both G A H V E)
 | .fork u l r=>g71 G A H V (E.giS u false) pay l && g71 G A H V (E.giS u true) pay r
theorem g71.sound(h:g71 G A H V E pay s=true):
  G.g6Q A H V E pay s=true:=by
 induction s generalizing E with
 | skip=>exact h
 | pay a=>
  simp only[g71,g6Q,gUe,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
  exact⟨h.1,both.sound h.2⟩
 | fork u l r il ir=>
  simp only[g71,g6Q,Bool.and_eq_true] at h ⊢
  exact⟨il h.1,ir h.2⟩
def g8b(G:gXe)(A:gjB)(V E:giA):gwS→Bool
 | .skip=>gT1 E
 | .pay a=>gUd a fun a=>low G A V E (gUx.aha E V a false) (a%8)
 | .fork u l r=>g8b G A V (E.giS u false) l && g8b G A V (E.giS u true) r
theorem g8b.sound(h:g8b G A V E s=true):G.g6P A V E s=true:=by
 induction s generalizing E with
 | skip=>exact decide_eq_true (gT1.sound h)
 | pay a=>exact decide_eq_true (low.sound h)
 | fork u l r il ir=>
  simp only[g8b,g6P,Bool.and_eq_true] at h ⊢
  exact⟨il h.1,ir h.2⟩
def g8c(G:gXe)(A:gjB)(H:gXd)(V E:giA):gwS→Bool
 | .skip=>gT1 E
 | .pay a=>gUd a fun a=>upper G A H V E (gUx.aha E V a false) (a%8)
 | .fork u l r=>g8c G A H V (E.giS u false) l && g8c G A H V (E.giS u true) r
theorem g8c.sound(h:g8c G A H V E s=true):G.g6S A H V E s=true:=by
 induction s generalizing E with
 | skip=>exact decide_eq_true (gT1.sound h)
 | pay a=>exact decide_eq_true (upper.sound h)
 | fork u l r il ir=>
  simp only[g8c,g6S,Bool.and_eq_true] at h ⊢
  exact⟨il h.1,ir h.2⟩
def afH (G : gXe) (F : gjB) (H : gXd) (V E : giA)
    (pay : Bool) (s l r : gwS) :=
  decide (G.valid F V) && g71 G F H V E pay s &&
    (if pay then g8b G F V gwW l &&
       (if H.u=0 then decide (G.k=0) else g8c G F H V (whole H) r) else true)
theorem afH.sound (h : afH G A H V E pay s l r = true) : G.g6T A H V E pay s l r := by
  simp only [afH,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,g71.sound h.1.2,?_⟩
  intro hp
  have hc := h.2
  rw [if_pos hp, Bool.and_eq_true] at hc
  refine ⟨g8b.sound hc.1,?_⟩
  split
  · rename_i hx
    simpa only [if_pos hx,decide_eq_true_eq] using hc.2
  · rename_i hx
    exact g8c.sound (by simpa only [if_neg hx] using hc.2)
/- Decode once. The resulting Glide19 must pass the full low check. -/
def peel : ℕ → ℕ → gwS × ℕ
 | 0, _ => (.skip,0)
 | d+1, n =>
   gUd n fun n =>
   let tag := n %ₙ 4
   let adu := Nat.shiftRight n 2
   bif tag =ₙ 0 then (.skip,adu)
   else bif tag =ₙ 3 then
     (.pay (g77 1 adu),Nat.shiftRight adu 16)
   else
     let l := peel d adu
     let r := peel d l.2
     (.fork (tag =ₙ 2) l.1 r.1,r.2)
def buck (E V : giA) (z : ℕ) : gUx :=
 let code := Nat.shiftRight z 3 %ₙ 64
 let i := Nat.shiftRight z 17
 let v := 2 *ₙ E.u1 -ₙ 5
 let d := Nat.shiftRight 6001399688063690529 (8 *ₙ ((code -ₙ 1) %ₙ 8)) %ₙ 256
 let s := top (40 *ₙ (E.b1 -ₙ 1)) (v *ₙ d)
 let f := bif code ≤ₙ 8 then 7766500000 else 13929428529
 let p := Nat.shiftLeft (Nat.shiftRight i 6 %ₙ 512) (i %ₙ 64)
 let q := s *ₙ v *ₙ 6 *ₙ f *ₙ f
 let h := 2 *ₙ p *ₙ q
 let a := 118023 *ₙ m v E.b1 E.u1 s 144503 63003 *ₙ top (2890060 *ₙ v) (63003 *ₙ s)
 let k := m v E.b1 E.u1 s V.b1 V.u1
 let t := i ≤ₙ 32767
 let c := bif t then 4320 else 8640
 let j := bif t then 3 else 1
 ⟨s,v,f,118023,0,0,p,round (p *ₙ p *ₙ q +ₙ a *ₙ (c +ₙ j *ₙ k *ₙ f)) h,
  round (a *ₙ c *ₙ giF) h⟩
def baseTicket (A : gjB) (E V : giA) (z : ℕ) :=
 let p := buck E V z
 let l := basis p A E V (gXe.flat E (z %ₙ 8)) (Nat.shiftRight z 9 %ₙ 16) 1
 let t := gUx.value (flt l)
 {p with slope := t, last := t}
def thin (G : gXe) (A : gjB) (V E : giA) : gwS → Bool
 | .skip => gT1 E
 | .pay z => gUd z fun z => gUu.low G A V E (baseTicket A E V z) (z %ₙ 8)
 | .fork u l r => thin G A V (E.giS u false) l && thin G A V (E.giS u true) r
theorem thin.sound {j g B U R W : ℕ} {t : ℚ} (h : thin G A V E s = true)
    (hp : Frugal19 j g t) (hv : V.has B U) (he : E.has j g)
    (hz : G.valid A V) (hr : A.r ≤ R) (hw : A.w ≤ W) (wide : Bool) :
    giE wide j g B U R W t (G.gXi j g) := by
  induction s generalizing E with
  | skip =>
    exact (hp.gT0 he (gT1.sound h)).elim
  | pay a =>
    simp only [thin,gUe] at h
    exact (low.sound h).sound hp he hv hz.1 hr hw wide
  | fork u _ _ hl hr' =>
    simp only [thin,Bool.and_eq_true] at h
    rcases he.giS u with hx|hx
    · exact hl h.1 hx
    exact hr' h.2 hx
def windows (Fx : gXk) (H : gXd) (A : gjB) :=
 let x := aLs Fx.V.b1 (335 -ₙ A.r)
 let y := aLs Fx.V.u1 (145 -ₙ A.w)
 let i := (H.u +ₙ 2) /ₙ 3
 let b := aLs Fx.E.b1 (x -ₙ i)
 let u := aLs Fx.E.u1 (y -ₙ H.u)
 let B := top Fx.V.b0 (Fx.E.b0 +ₙ i)
 let U := top Fx.V.u0 (Fx.E.u0 +ₙ H.u)
 let z := x -ₙ Fx.E.b0
 let Fy := aLs y (aLs (u +ₙ 3 *ₙ z) (b +ₙ z +ₙ 81))
 (⟨⟨B,U,x,Fy⟩,⟨Fx.E.b0,Fx.E.u0,b,u⟩⟩ : gXk)
def off (Fx : gXk) (H : gXd) (A : gjB) :=
 let W := windows Fx H A
 (A.asW && (H.u =ₙ 0)) ||
 (W.V.b1 +ₙ 1 ≤ₙ W.V.b0) || (W.V.u1 +ₙ 1 ≤ₙ W.V.u0) ||
 (W.E.b1 +ₙ 1 ≤ₙ W.E.b0) || (W.E.u1 +ₙ 1 ≤ₙ W.E.u0) ||
 (35 *ₙ W.E.b1 +ₙ 118 *ₙ W.E.u1 +ₙ 1 ≤ₙ 4939) ||
 (3 *ₙ W.E.b1 +ₙ 1 ≤ₙ W.E.u0) || (W.E.b1 +ₙ 82 ≤ₙ W.E.u0)
def inside (W Fy : gXk) :=
 (Fy.V.b0 ≤ₙ W.V.b0) && (W.V.b1 ≤ₙ Fy.V.b1) && (Fy.V.u0 ≤ₙ W.V.u0) && (W.V.u1 ≤ₙ Fy.V.u1) &&
 (Fy.E.b0 ≤ₙ W.E.b0) && (W.E.b1 ≤ₙ Fy.E.b1) && (Fy.E.u0 ≤ₙ W.E.u0) && (W.E.u1 ≤ₙ Fy.E.u1)
def ayn (G : gXe) (A F : gjB) :=
 let a := G.point A
 let b := G.point F
 let p := a.toNat +ₙ (-b).toNat
 let q := b.toNat +ₙ (-a).toNat
 let d := p -ₙ q
 let x := A.C.toNat +ₙ (-F.C).toNat
 let y := F.C.toNat +ₙ (-A.C).toNat
 let T := x +ₙ A.tax *ₙ A.E
 (F.r ≤ₙ A.r) && (F.w ≤ₙ A.w) && (q ≤ₙ p) && (x ≤ₙ y +ₙ G.tax *ₙ d) &&
 (T ≤ₙ y +ₙ G.tax *ₙ (d +ₙ A.E)) && (T ≤ₙ y +ₙ G.tax *ₙ F.E)
def allowed (Fx Fy : gXk) (H : gXd) (G : gXe) (F A : gjB) :=
 off Fx H A || (inside (windows Fx H A) Fy && ayn G A F)
variable {Fx Fy : gXk} {H : gXd} {A F : gjB} {G : gXe}
private theorem kb7 (x y : ℕ) : aLs x y = min x y := by
  unfold aLs
  cases h : Nat.ble x y
  · have hy : y < x := lt_of_not_ge (fun hx => Bool.false_ne_true (h.symm.trans (Nat.ble_eq.mpr hx)))
    exact (min_eq_right hy.le).symm
  · exact (min_eq_left (Nat.ble_eq.mp h)).symm
private theorem top_eq (x y : ℕ) : top x y = max x y := by
  unfold top
  cases h : Nat.ble x y
  · have hy : y < x := lt_of_not_ge (fun hx => Bool.false_ne_true (h.symm.trans (Nat.ble_eq.mpr hx)))
    exact (max_eq_left hy.le).symm
  · exact (max_eq_right (Nat.ble_eq.mp h)).symm
theorem windows_eq (Fx : gXk) (H : gXd) (A : gjB) :
    windows Fx H A = Fx.restrict A H := by
  simp only [windows, kb7,top_eq]
  rfl
theorem off.sound (h : off Fx H A = true) : Fx.irrelevant A H := by
  simp only [off,windows_eq,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  simp only [or_assoc] at h
  exact h
theorem inside.sound (h : inside Fx Fy = true) : Fx.adG Fy := by
  simp only [inside,Bool.and_eq_true,Nat.ble_eq] at h
  simp only [and_assoc] at h
  exact h
theorem ayn.sound (h : ayn G A F = true) : G.g6W A F := by
  simp only [ayn,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hr,hw⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩ := h
  let a := G.point A
  let b := G.point F
  let d := a.toNat + (-b).toNat - (b.toNat + (-a).toNat)
  let x := A.C.toNat + (-F.C).toNat
  let y := F.C.toNat + (-A.C).toNat
  change b.toNat + (-a).toNat ≤ a.toNat + (-b).toNat at h₀
  have hd : G.point A - G.point F = (d:ℤ) := by change a - b = _; unfold d;omega
  have hc : A.C + y = F.C + x := by unfold x y; omega
  have hx : (x:ℤ) ≤ y + (G.tax:ℤ)*d := by exact_mod_cast (show x ≤ y + G.tax*d from h₁)
  have hy : (x:ℤ) + (A.tax:ℤ)*A.E ≤ y + (G.tax:ℤ)*(d+(A.E:ℤ)) := by
    exact_mod_cast (show x + A.tax*A.E ≤ y + G.tax*(d+A.E) from h₂)
  have hz : (x:ℤ) + (A.tax:ℤ)*A.E ≤ y + (G.tax:ℤ)*F.E := by
    exact_mod_cast (show x + A.tax*A.E ≤ y + G.tax*F.E from h₃)
  unfold gXe.g6W
  dsimp only
  rw [hd]
  exact ⟨hr,hw,by omega,by omega,by omega,by omega⟩
theorem allowed.sound (h : allowed Fx Fy H G F A = true) :
    Fx.irrelevant A H ∨ ((Fx.restrict A H).adG Fy ∧ G.g6W A F) := by
  simp only [allowed,windows_eq,Bool.or_eq_true,Bool.and_eq_true] at h
  exact h.imp off.sound (fun hx => ⟨inside.sound hx.1,ayn.sound hx.2⟩)
def tile20 (G : gXe) (F : gjB) (H : gXd) (V E : giA)
    (pay : Bool) (s l r : gwS) :=
  decide (G.valid F V) && g71 G F H V E pay s &&
    (if pay then thin G F V gwW l &&
       (if H.u=0 then decide (G.k=0) else g8c G F H V (whole H) r) else true)
theorem tile20.sound (h : tile20 G A H V E pay s l r = true) : G.valid A V ∧ G.g6Q A H V E pay s = true ∧
    (pay=true → thin G A V gwW l = true ∧
      (if H.u=0 then G.k=0 else G.g6S A H V (whole H) r = true)) := by
  simp only [tile20,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,g71.sound h.1.2,?_⟩
  intro hp
  have hc := h.2
  rw [if_pos hp, Bool.and_eq_true] at hc
  refine ⟨hc.1,?_⟩
  split
  · rename_i hx
    simpa only [if_pos hx,decide_eq_true_eq] using hc.2
  · rename_i hx
    exact g8c.sound (by simpa only [if_neg hx] using hc.2)
end gUu
namespace gXe
variable {α : Type*} {j g : ℕ} {t : ℚ} {G : gXe}
    {V E : giA} {A F : gjB} {H : gXd} {D K S : Finset α}
    {b u : α → ℕ} {m : α → ℚ} {see : α → Bool}
    {wide pay : Bool} {s l r : gwS}
theorem g6T.fast20 (hv : gUu.tile20 G F H V E pay s l r = true) (hpool : G.g6W A F)
    (h : gi5 j g t D K S b u m see) (hf : A.covers wide D K b u m see)
    (hh : gXf H K b u m) (he : E.has j g)
    (hV : V.has (j+(∑i∈K,b i)+∑i∈S,b i) (g+(∑i∈K,u i)+∑i∈S,u i)) :
    gjj wide j g t D K S b u m see := by
  have hv := gUu.tile20.sound hv
  obtain ⟨ξ,e,ha,hξ,hξ'⟩ := hf
  let B := j+(∑i∈K,b i)+∑i∈S,b i
  let U := g+(∑i∈K,u i)+∑i∈S,u i
  have hj : j≤B := by unfold B;omega
  have hg : g≤U := by unfold U;omega
  obtain ⟨v,h₀,h₁,ad3,hpay⟩ := hpool.apply ha hV hv.1 h.hB h.hU hj hg
    (g-j+(∑i∈K, (u i-b i))+(∑i∈S, (u i-b i))+(∑i∈D, (u i-b i)))
  have hr := hpool.1.trans ha.small
  have hw := hpool.2.1.trans ha.few
  have hq := g6V fun i hi => (h.extra i hi).2
  have ⟨hk,hk'⟩ := gXD fun i hi => (h.second i hi).1
  have ⟨hs,hs'⟩ := gXD fun i hi => (h.extra i hi).1
  have hD := h.hD
  obtain ⟨hu,hleft,hright⟩ := hh.total
  have hd : j+(H.u+2)/3 ≤ B := by unfold B;omega
  have hw₁ : g+H.u ≤ U := by unfold U;omega
  have hp : G.gXy F H j g B U t v (aaE K b u m) := by
    refine ⟨h.first,hd,hw₁,by unfold B U;omega,by unfold B U;omega,h₁,h₀,hleft,hright,?_⟩
    have hp := hpay.trans h.mass
    rw [show B-j = (∑i∈K,b i)+(∑i∈S,b i) by unfold B;omega,
        show U-g = (∑i∈K,u i)+(∑i∈S,u i) by unfold U;omega,g6U] at hp
    unfold aaE
    linarith only [hp,hq]
  obtain ⟨hy,bpa⟩ := g6Q.sound hv.2.1 hp hV he hv.1 hr hw
  obtain ⟨W,hμ,hV',hz,hz',hhotGlide,hcharge⟩ := bpa wide
  obtain ⟨ha₀,ha₁⟩ := hv.2.2 hy
  obtain ⟨η,hη,hη'⟩ := hh.g6R h.second hV hv.1 hr hw ha₁ wide
  have hminor (i) (hi : i∈S) := gUu.thin.sound ha₀ (h.extra i hi).1 hV
    (h.extra i hi).1.extent hv.1 hr hw wide
  refine ⟨hμ,η,fun i => G.gXi (b i) (u i),ξ,?_,hhotGlide,hη',hminor,hξ'⟩
  rw [g6X]
  have hh' := hξ.trans ad3
  have hη₀ := le_sub_iff_add_le.mpr hη
  refine le_trans (add_le_add (add_le_add (add_le_add le_rfl hη₀) le_rfl) hh') ?_
  exact balance (j:=j) (g:=g) (B:=∑ i∈K,b i) (U:=∑ i∈K,u i)
    (c:=∑i∈S,b i) (v:=∑i∈S,u i) hV' hz hz' hr hw hcharge
end gXe
end aaa.aeP
end
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset gXe
namespace gXp
def g67 (H : gXd) (L : g60) (Fx : gXk) : gXp → Bool
  | .stop => L.all fun p => gUu.off Fx H p.1
  | .ticket Fy G F p l r =>
      gUu.tile20 G F H Fy.V Fy.E (l != 0) (gUu.grade G F H Fy 0 p) (gUu.peel 20 l).1 (gUu.grade G F H Fy 2 r) &&
      L.all fun x => gUu.allowed Fx Fy H G F x.1
  | .fork n s t => g67 H L (Fx.left n) s && g67 H L (Fx.right n) t
  | .divide n s t => g67 H (yes L n) Fx s && g67 H (no L n) Fx t
universe v
variable {H : gXd} {L : g60} {Fx : gXk} {R : gXp}
theorem g67.sound (hc : g67 H L Fx R = true) : rules.{v} H L Fx := by
  induction R generalizing L Fx with
  | stop =>
    intro α j g t D K S b u m see wide A k hk h hf hh hx
    simp only [g67,List.all_eq_true,decide_eq_true_eq] at hc
    exact (((gXk.real h hf hh).akE hx).1 (gUu.off.sound (hc _ hk))).elim
  | ticket Fy G F p l r =>
    intro α j g t D K S b u m see wide A k hk h hf hh hx
    simp only [g67,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
    have ha := (gXk.real h hf hh).akE hx
    have hb := (gUu.allowed.sound (hc.2 _ hk)).resolve_left ha.1
    have hs := ha.2.up hb.1
    exact g6T.fast20 hc.1 hb.2 h hf hh hs.2 hs.1
  | fork n s t ih il =>
    simp only [g67,Bool.and_eq_true] at hc
    exact rules.fork n (ih hc.1) (il hc.2)
  | divide n s t ih il =>
    simp only [g67,Bool.and_eq_true] at hc
    exact rules.divide n (ih hc.1) (il hc.2)
theorem gb4.c7a{h n:ℕ}{L:List gjB}(R:gXp)
  (hx:g67 (gXe.band h) (pick L n) Fx R=true):
  gb4.{v} h L n Fx:=g67.sound hx
end gXp
end aaa.aeP
end
namespace aaa.aeP.gXp
def p(n a l r:ℕ):gXp:=
 .ticket ⟨⟨Nat.mod (n) 512,Nat.mod (Nat.shiftRight n 9) 256,Nat.mod (Nat.shiftRight n 17) 512,Nat.mod (Nat.shiftRight n 26) 256⟩,⟨13,3,Nat.mod (Nat.shiftRight n 34) 512,Nat.mod (Nat.shiftRight n 43) 256⟩⟩
  ⟨Nat.mod (Nat.shiftRight n 51) 268435456,Nat.mod (Nat.shiftRight n 79) 536870912,((Nat.mod (Nat.shiftRight n 108) 8589934592:ℕ):ℤ)-268435456,Nat.mod (Nat.shiftRight n 141) 65536,Nat.mod (Nat.shiftRight n 157) 4⟩
  ⟨Nat.mod (Nat.shiftRight n 159) 256,Nat.mod (Nat.shiftRight n 167) 128,((Nat.mod (Nat.shiftRight n 174) 262144:ℕ):ℤ)-70000,((Nat.mod (Nat.shiftRight n 192) 262144:ℕ):ℤ)-100000,((Nat.mod (Nat.shiftRight n 210) 1048576:ℕ):ℤ)-1000000,Nat.mod (Nat.shiftRight n 230) 262144,0,Nat.mod (Nat.shiftRight n 248) 536870912,false⟩ a l r
def deck:ℕ:=0xe81c78000000000000000000000000000000000000e03000000000000000000001f801c000000000000000000000000000000000003e00acc000000000000000000000000000db8400000000000000000000000000000000000000000060444400000100070000000000000000000000000000000008000c0000000000000000000000000000000c2040006000000000000000000000000000000010f9fd5cf000000000000000000000000000001fbfffeaff8000000000000000000000000000000000c000e0000000000000000000000000000114000005400c00000000000000000000000000000000000000400000000000000000000000000000000c00000000000000000000000000000000000000600010000000000000000000000000000000000002a0000000000000000000000000000000880000000000000000000000000000000000000000002000000000000000000000000000000000000000015700000000000000000000000000000000000000000200000000000000000000000008888000000000000000000000000000000000000000187c1aae000000c00000000040400400000000000000000000000000000000000000000080000000002300038000000000000000000000000000000010600fe0000000000000000000100040000e0000f3007f0000000084000000021800f0003f8001f8200000000000042000000ddef807e001fc000fc1000000000000210000006ef7e03fc00ffc007fffc0ffd80000037e00000046783fc1ffe01ff80000000000000004000000000003800ff800ffc0000c000000000000000000000080020000000000000000000000000000000000000000000100000000000000000000000000000000000000080000400000000000000000000000000000000060000200000000000000000000000000000000000000020000000000000000000000000000000000000010800000000000000000000000000000000000010000000000000000000000000000000000000008400000000000000000000000000000000000000c0000000000020000000008f000000000000000000000000000000000000000000000000000000007c000000000000000000000000000000e0000000000000000042800000010c00f8001f8001fc1000000000000002e000004000000000000000000000000000000000000000003080040000204000000000000000000000000000000000000000007d477c0000000000000000000000000000000033ea80e0000000000000000000000ab0057f8000000000000000000000000000d8000000000000000000000000000000000000000006ac1dffe00000000000000000000000000000000000000000000003000000000000000000000000000000000018fd5c78000000000000000000000000000000000780000000000000000000000002e80f80000000000000000020300000003ee60800000000000000000000000000000000000000200080000000000000000000000000000000000400300000000000000000000000000000000000000000000000000203e000009600000000020200200000000000000000000000000214000006ef7c07f000fe000fe080000000000010a00000377bf03fe007fe007fffe0ffec0000060000000640000000000000000000000000000000000000000000000300007000000000000000000000000000000000000000001fff5002000000000000000000020d001ec00000000000000000000000000000000000000000000001f570e000000000000000000000001c0000800000000000000000000000000000180080000000000000000000000000000000004f7ff000000000000000000000000000000000000000000000000000a0038000000000000000000000020008c0000005001c0000000000000000000000000000001fbfd5ff0000000000000000000000000045cc79fdfeaff800000000000000000010400200001020000000000000000000000000017dff800000000000000000000000000000000000000000000003fbfd5ff00000000000000000001dfffffbbb8000000000000000000000000000000000000000fdfffffffff80000000000000000003757fffff800000000000000000000000000000000000000000000018080000000000000000000000000000000007a801000000000000000000000000000000700000000000000000000000000000000000000060f00000000000000000000000000000000008fffffffffffe00000000000000000005d01e0000000000000000000000000000000000000000000000000000c07f68000000007c0000000000000000000000000000000000000000000000000000007c0000000000000004000000000001000f8001c00000000000000000000000000000000000000000001f5702000000000000000000000006017ff3e7f7fabfe00000000000000000000000000000002060002000000000000000000000000000000180000150030000000000000000000006affffff0000000000000000000000000000000000000001e3f1fab8f000000000000000000000000000000f1f8fffc7fe00000000000000000000000044450000000000000000000000000000000000000007dffff57fe000000000000000000000000000000000000000300000000000000000000000000000000000200180000000000000002c00000000000000000000000000000000000000000000000000000000000020000000403fffff60000000000000000000000000000000000000000001a007c00000000000000000000000000000000000000000000000000000e00000000000000000000000000000006021100000000000000000000000000011114000005000c0000000000000000000000000888bf7ffffffffe000000000000000000000000000000008000800000000000000000000000000000000003c003c000000000000000000003ffffffee00000000000000000000000000000000000000000000f55cf80000000000000000000000000000000000541070000000000000000000c00200000000000000000000000000000000000000000000000000141d1c00000000000000000000000000000000002a003000000000000000000000001ffa00000000000000000000000000000000000000000ffffff57fe000000000000000000000000000180001ef0fff000000000c00000000000003ffff3ffff08380000000000000000000000000000000000037c7ffe000000000000000000000000000000001fa07fe00000000000000000000000000000182060003000000000000000000000000000000030f8fd5c7800000000000000000000000000000fffffeaffc0000000000000000000000000000000000217f7000000000000000000074bfe04eee00000000000000000000000000000000000000000007fd5ff8000000000000000000000000000000000040f47000000000000000000000000000004081800040000000000000000000003fc1fe0000000000000000000000000000000000000000000b1f9f540700000000000000000000000f807ffc78fcfaa038000000000000000000007fffffffffffffd505c000000000000000000003741fc000418000000000000000000000000000000000000000037c03fc0000000000000000000000000001ffffe41fe000012c04000000024400400000000000000000000000000000000000420c001800008000000000000000000000000002106000c00004000030c000d0000004800000033083400600002000018600068000001bf00000023be1ffcffffefffff3cfffc000000000000000000020000000000000000000000000000000000000000000008001020600010000000000000000000000dd47fb0000000000000000000000000000000000000000000c7e7d541c000000000000000000000006003ff1e3f3eaa0e000000000000000000001babfffffffffff55170000000000000000001f82000000000000000000000000000000000000038ffc000100000000000000000000000000000000000000000000001400600000000000000000000000000bb00000000000000000000000000000000000000000001feaffc00000000000000000000000000000000000a8018000000000000000000000000000000c0e0007000000000000000000000000000000030f8fd5cf800000000000000000db0800400002040000000000000000000000000027bff9fdc00c101000000000000000000000000000002011ff1e7f7ffffffc0000000000000005b4100080000408000000000000000000000000005f7fe3fa001020200000000000000000000000000000c02ffe7cfefffffff8000000000000000000000100000ffffffabfe00000000000000000000000000000000000aa00e00000000000000000000000204444000001000700000000000000000000000000000708180008000000000000000000000000000000063f3fabbe00000000000000000000000000000010f8355c000000003fe000000467c7ff9ffffdfffff7dfffe00000000000000000000000000000000000000f00000008e800000000003f0001c0000000000000000000008000000000000000f000780000000000000000000000000003dffffffffffffffa8010000000000000000000000000000000000008003800000000000000000001e003f5000000000000000000000000000000000000000000000002a0000000000000000000000800000000000000000010000000000000000000800300001000004100000000000000000000000400180000800002080003c0bf018000000ff730400000000000000000000000000000000000021c0078003fc003ff7c7ffe0000000000000000000000000078000fc000000000000000000000000000000001113efffea004000000000000000000000000000000000002a001000000000000000000000000000000000000000600000000000000000006e83f0000830000000007f20000000007c0000000000000000000000000000000000000000000000000000000000f51878000000000000000000000000000000000015007000000000000000036000000000000000000000000000000000000000800000000000000000000000000000000000000000000000bb000000200040000000000000000000000000000479fdfeaffc0000000000000000000000000000000003d573c00000000000000000000001607fff3e7ffeabbe000000000000000000000000000000000000a000000000000000000000000000000000000005000c000000000000000368000000000100000000000000000000000000000000080003800010000000000000000000000000be0ff0057f800000000000000000000000000005f2fe01000000000000000000000000000000007fffd3f0000830000000000000000000000000000001607fff3e7ffffffffc00000000000000000000000000000000000000e0000000000000000000000000001fffffeaff8000000000000000000000000000000c3e3f573c00000000000000000000000000000027ffeabfe00000000000000000000000301fff9f3fff55ff00000000000000000000000580fffcf9fffaaef8000000000000000000000000000000001000080000000000000000000000000000000040600020000000000000000000000000000bb8f3fbffffffe00000000000000001f8e004000010400000000000000000000000000038ffdffd1041010000000000000000000000000000000000000008c00078000000008000000000000000f0007fc000300000000000000000000000000000000019fffaaef80000000000000001082001800078000fc00000000000000000000000000000001111fffffffffffc0000000000000000000000000000000002a00fe00000000000000000000000000008202000100000000000000000000000000000000101c000e000002000000000000000000000000000000000000000000000000000000bfffff7770000000000000000000000000000000000000000618180008000000000000000001690000000001000000000000000000000000000000000000000021f1fab8f0000000000000000001bfff4fe00020c000000000000000000000000000000580fffcf9fffffffff0000000000000000000000000000fffffffffff800000000000000036800000000080000000000000000000000000000bfffcfe00020c000000000000000000000000000000180fffcf9fffffffff00000000000000000000000000000000203ff0000000000000000000000000000001effffabff000000000000000000000000000000000002a007000000000000000000000000000000000015003f0004000000000000000000000000000000000080000003100000000001c007fe007ff800060000000000000000000000000000000000007fcfffc0000003fe00000246787fc1fff01ffe000180000000001ff0000013bbf3ffdffffffffffffffff0000000000000004220600100000000000000003c000000000000021103000800000000000000001fdf00c000001fc8000000000000000000000000
def d(i:ℕ)(l r:gXp):gXp:=
 .divide (Nat.mod (Nat.shiftRight deck (Nat.mul 157 i)) 182687704666362864775460604089535377456991567872) l r
end aaa.aeP.gXp
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open dFC
def kWU(a w m:ℕ):=
 let n:=max m (a+2*w)
 decide (dF1 a w n≤n*aiJ a w-aFQ a w)
theorem kWV:kWU=hot:=by
 funext a w m
 simp only[kWU,hot,dF2]
def kWY(b u a w m e δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b) &&
 kWU (a-b) (w-u) m &&
 aaq.check (fun j=>decide (dF1 a w (m-e*j) ≤
  δ+dF1 (a-b) (w-u) (m-(e+1)*j))) (b+u+1)
theorem kWZ:kWY=aTF:=by
 funext b u a w m e δ
 simp only[kWY,aTF,kWV,dF2]
end aaa.Biv
namespace aaa.adI.bF4
def kWX(b u n i:ℕ)(x:Biv.Step):Bool:=
 decide (x.step*(x.high+178276-132167)+x.high≤x.depth*178276 ∧
  bGG b u n x.total x.width x.depth) &&
  Biv.aTA 132167 i b u x.total x.width x.depth x.step x.abe &&
  Biv.aTA 132167 x.high b u x.total x.width x.depth x.step x.abe &&
  Biv.kWY b u x.total x.width x.depth x.step x.abe
def kWS(b u n:ℕ):ℕ→ List Biv.Step→Bool
 | i,[]=>decide ((b+u)*178276< i)
 | i,x::xs=>kWX b u n i x && kWS b u n (x.high+1) xs
theorem kWT(b u n i:ℕ)(xs:List Biv.Step):
  kWS b u n i xs=aTI b u n i xs:=by
 induction xs generalizing i with
 | nil=>rfl
 | cons a as ih=>simp only[kWS,kWX,aTI,kWW,Biv.kWZ,ih]
def kWN(b u q:ℕ)(s:List Biv.Step):Bool:=
 decide (Quote (118040^2) b u 334 145 (1000000000000*q+1)) &&
 kWS b u (1000000000000*q+1) (132167*b) s
theorem kWO:kWN=cert:=by
 funext b u q xs
 simp only[kWN,cert,kWT]
end aaa.adI.bF4
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bo9.dLO
open aaq aeP adI gT8
def emptyAt(b u:ℕ):Prop:=3*b<u∨gUn 540 235 b u 0 0 0≤187475410
def kWL(b u:ℕ):ℕ:=if gUn 7619 3284 b u 0 0 0≤243501402260326 then 7766500000 else 13929428529
def kWP(b u n s ε:ℕ):Prop:=
 let A:=gUn 144500 63000 b u 0 0 0
 33*ajQ u≤ s∧40*(b-1)≤ s∧A≤gjs ∧
  gxa b u b u (dNi*n) s (ajQ u) (kWL b u) 118023 (gjs-A) ε
variable{b u n s ε i j:ℕ}
instance:Decidable (emptyAt b u):=by unfold emptyAt;infer_instance
instance:Decidable (kWP b u n s ε):=by unfold kWP;dsimp only;infer_instance
theorem kWM:kWL=dGz:=by
 funext b u
 simp only[kWL,dGz,gwZ,gUo,dLX,gjo,Nat.zero_min,decide_eq_true_eq]
 rfl
theorem kWQ:kWP=dLV:=by
 funext b u n s ε
 simp only[kWP,dLV,dNh,gUo,dLX,gjo,Nat.zero_min,kWM]
def kWK(b u:ℕ):Entry→Bool
 | .absent=>decide (emptyAt b u)
 | .small=>decide (dL1 b u (dLT b u))
 | .natural n s ε=>decide (n≤dLT b u∧kWP b u n s ε)
 | .direct xs=>bF4.kWN b u (dLT b u) xs
 | .clipped head xs=>bF4.dLU b u (dLT b u) head xs
 | .separate=>decide (dLQ b u)
theorem kWK.valid{x:Entry}(h:kWK b u x=true):Entry.check b u x=true:=by
 cases x<;>simp only[kWK,Entry.check,decide_eq_true_eq,bF4.kWO,
  kWQ,emptyAt,gUo,dLX,gjo,Nat.zero_min] at *<;>exact h
def kWR(u:ℕ):ℕ→ℕ→ List Entry→Bool
 | i,j,[]=>decide (j≤ i)
 | i,j,x::xs=>kWK i u x && kWR u (i+1) j xs
theorem kWR.valid{xs:List Entry}(h:kWR u i j xs=true):dLS u i j xs=true:=by
 induction xs generalizing i with
 | nil=>exact h
 | cons x xs ih=>
  rw[kWR,Bool.and_eq_true] at h
  rw[dLS,Bool.and_eq_true]
  exact⟨kWK.valid h.1,ih h.2⟩
theorem dNe{xs:List Entry}(h:kWR u i j xs):Interval u i j:=
 verify (kWR.valid h)
end aaa.bo9.dLO
end
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bo9.dLO
theorem dMM:Interval 26 1 131:=
 dNe (xs:=[.absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .natural 58331 1816 16648551513,
  .natural 57303 1798 16595464332,
  .natural 56315 1772 16551481744,
  .natural 55365 1745 16513118203,
  .natural 54450 1727 16473333436,
  .natural 53571 1709 16437853401,
  .natural 52725 1684 16411905885,
  .natural 51911 1657 16392407761,
  .natural 51127 1640 16368764345,
  .natural 50373 1622 16350025938,
  .natural 49648 1603 16336340349,
  .natural 48949 1586 16324390165,
  .natural 48276 1560 16326207895,
  .natural 47630 1551 16313236785,
  .natural 47016 1551 16293755244,
  .natural 46435 1551 16278208562,
  .natural 45884 1551 16266245113,
  .natural 45362 1551 16257827280,
  .natural 44867 1551 16252741360,
  .natural 44396 1551 16250590804,
  .natural 43949 1551 16251473895,
  .natural 43524 1551 16255142639,
  .natural 43119 1551 16261336964,
  .natural 42733 1551 16269959987,
  .natural 42366 1551 16281084593,
  .natural 42016 1551 16294427818,
  .natural 41682 1551 16309874320,
  .natural 41363 1551 16327302983,
  .natural 41059 1551 16346767810,
  .natural 40768 1551 16367958160,
  .natural 40490 1551 16390919496,
  .natural 40281 1560 16411510879,
  .natural 40299 1600 16424249989,
  .natural 40361 1640 16445800619,
  .natural 40461 1680 16474930276,
  .natural 40596 1720 16510965138,
  .natural 40094 1760 16432311921,
  .natural 39316 1800 16303942114,
  .natural 38674 1840 16200594750,
  .natural 38144 1880 16118137760,
  .natural 37710 1920 16053781927,
  .natural 37356 1960 16004656871,
  .natural 37072 2000 15968944988,
  .natural 36847 2040 15944609955,
  .natural 36675 2080 15930517777,
  .natural 36548 2120 15925151986,
  .natural 36463 2160 15942777267,
  .natural 36427 2200 16101959903,
  .natural 36422 2240 16266133555,
  .natural 36444 2280 16434682725,
  .natural 36492 2320 16607532045,
  .natural 36562 2360 16784023004,
  .natural 36653 2400 16964047808,
  .natural 36763 2440 17147296985,
  .natural 36889 2480 17333255827,
  .natural 37030 2520 17521783020,
  .natural 37185 2560 17712730664,
  .natural 37353 2600 17905944829,
  .natural 37532 2640 18101070044,
  .natural 37721 2680 18297939857,
  .natural 37919 2720 18496383419,
  .natural 38125 2760 18696225870,
  .natural 38339 2800 18897487173,
  .natural 38559 2840 19099788061,
  .natural 38787 2880 19303542224,
  .natural 39019 2920 19507966194,
  .natural 39256 2960 19713270530,
  .natural 39498 3000 19919466163,
  .natural 39744 3040 20126361985,
  .natural 39994 3080 20333966522,
  .natural 40248 3120 20542287883,
  .natural 40504 3160 20750928312,
  .natural 40761 3200 20959689652,
  .natural 41024 3240 21169593089,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent]) (by decide+kernel)
end aaa.bo9.dLO
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bo9.dLO
theorem dMN:Interval 27 1 131:=
 dNe (xs:=[.absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .natural 59291 1902 17490358232,
  .natural 58375 1879 17453229887,
  .natural 57492 1856 17420381916,
  .natural 56639 1837 17389192427,
  .natural 55816 1810 17366839107,
  .natural 55022 1786 17346976692,
  .natural 54257 1764 17330049556,
  .natural 53517 1744 17315304805,
  .natural 52804 1723 17305375574,
  .natural 52116 1700 17301132191,
  .natural 51452 1681 17297238089,
  .natural 50812 1663 17296163995,
  .natural 50193 1644 17299482386,
  .natural 49597 1617 17315566182,
  .natural 49023 1617 17305104234,
  .natural 48479 1617 17298316539,
  .natural 47964 1617 17295159155,
  .natural 47475 1617 17295243505,
  .natural 47012 1617 17298672588,
  .natural 46572 1617 17305034263,
  .natural 46153 1617 17314071800,
  .natural 45755 1617 17325864111,
  .natural 45377 1617 17340313946,
  .natural 45017 1617 17357142050,
  .natural 44674 1617 17376235605,
  .natural 44347 1617 17397476117,
  .natural 44035 1617 17420739601,
  .natural 43738 1617 17446076911,
  .natural 43455 1617 17473356702,
  .natural 43184 1617 17502260364,
  .natural 42926 1617 17533009962,
  .natural 42680 1617 17565462410,
  .natural 42444 1617 17599284885,
  .natural 42369 1640 17625389058,
  .natural 41522 1782 17336480545,
  .natural 40603 1746 17287367415,
  .natural 39747 1760 17179065171,
  .natural 39030 1800 17060229800,
  .natural 38441 1840 16966059324,
  .natural 37958 1880 16892566185,
  .natural 37566 1920 16836990029,
  .natural 37252 1960 16796885153,
  .natural 37003 2000 16769761430,
  .natural 36812 2040 16754249482,
  .natural 36672 2080 16748963755,
  .natural 36575 2120 16752319386,
  .natural 36518 2160 16763682462,
  .natural 36495 2200 16781846423,
  .natural 36504 2240 16806367273,
  .natural 36550 2280 16958608779,
  .natural 36623 2320 17144340069,
  .natural 36718 2360 17333822199,
  .natural 36834 2400 17526938957,
  .natural 36968 2440 17723177507,
  .natural 37119 2480 17922399474,
  .natural 37285 2520 18124264139,
  .natural 37466 2560 18328813515,
  .natural 37659 2600 18535496706,
  .natural 37864 2640 18744344300,
  .natural 38080 2680 18955186958,
  .natural 38306 2720 19167851141,
  .natural 38541 2760 19382159509,
  .natural 38783 2800 19597731864,
  .natural 39033 2840 19814782672,
  .natural 39291 2880 20033326986,
  .natural 39554 2920 20252776576,
  .natural 39822 2960 20473140926,
  .natural 40096 3000 20694630572,
  .natural 40375 3040 20917053149,
  .natural 40657 3080 21140011966,
  .natural 40944 3120 21363917743,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent]) (by decide+kernel)
end aaa.bo9.dLO
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bo9.dLO
theorem dMO:Interval 28 1 131:=
 dNe (xs:=[.absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .natural 60133 1961 18430756923,
  .natural 59320 1941 18406229129,
  .natural 58534 1913 18389595625,
  .natural 57774 1893 18372611168,
  .natural 57039 1874 18358562769,
  .natural 56328 1846 18354004068,
  .natural 55640 1827 18347188309,
  .natural 54976 1798 18351799436,
  .natural 54333 1779 18352439157,
  .natural 53711 1764 18352984086,
  .natural 53111 1740 18365186609,
  .natural 52530 1721 18376306906,
  .natural 51968 1702 18390846321,
  .natural 51425 1685 18406710749,
  .natural 50905 1683 18409539266,
  .natural 50412 1683 18413613592,
  .natural 49945 1683 18421065237,
  .natural 49501 1683 18431478611,
  .natural 49080 1683 18444937680,
  .natural 48680 1683 18461178644,
  .natural 48300 1683 18480101127,
  .natural 47939 1683 18501598825,
  .natural 47596 1683 18525559687,
  .natural 47269 1683 18551688796,
  .natural 46957 1683 18579860139,
  .natural 46661 1683 18610301262,
  .natural 46379 1683 18642701754,
  .natural 46110 1683 18676923700,
  .natural 45853 1683 18712824544,
  .natural 45199 1951 18332164429,
  .natural 44235 1922 18265654785,
  .natural 43319 1893 18206953992,
  .natural 42447 1865 18154451709,
  .natural 41617 1836 18110483333,
  .natural 40827 1813 18065890056,
  .natural 40075 1779 18043018679,
  .natural 39376 1800 17953957209,
  .natural 38797 1840 17862206340,
  .natural 38324 1880 17791827144,
  .natural 37942 1920 17739950824,
  .natural 37637 1960 17703841438,
  .natural 37398 2000 17681312684,
  .natural 37218 2040 17670940915,
  .natural 37088 2080 17670895755,
  .natural 37002 2120 17679930453,
  .natural 36957 2160 17697383264,
  .natural 36946 2200 17721811088,
  .natural 36967 2240 17752751145,
  .natural 37016 2280 17789354511,
  .natural 37090 2320 17830972669,
  .natural 37194 2360 17956809984,
  .natural 37323 2400 18161422596,
  .natural 37471 2440 18369398620,
  .natural 37637 2480 18580597609,
  .natural 37818 2520 18794480150,
  .natural 38014 2560 19011085123,
  .natural 38224 2600 19230251298,
  .natural 38446 2640 19451614628,
  .natural 38680 2680 19675201020,
  .natural 38924 2720 19900636851,
  .natural 39178 2760 20127941491,
  .natural 39441 2800 20356933206,
  .natural 39712 2840 20587427272,
  .natural 39991 2880 20819436837,
  .natural 40276 2920 21052572293,
  .natural 40568 2960 21287044178,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent]) (by decide+kernel)
end aaa.bo9.dLO
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bo9.dLO
theorem dMP:Interval 29 1 131:=
 dNe (xs:=[.absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .natural 62431 2048 19511362995,
  .natural 61668 2027 19495394494,
  .natural 60928 1998 19486618118,
  .natural 60211 1977 19477744265,
  .natural 59516 1952 19474558551,
  .natural 58844 1928 19474770176,
  .natural 58192 1908 19475872532,
  .natural 57561 1888 19480431764,
  .natural 56950 1868 19488390755,
  .natural 56358 1848 19499688772,
  .natural 55785 1828 19514423107,
  .natural 55230 1808 19532530380,
  .natural 54693 1788 19554108346,
  .natural 54173 1768 19579091138,
  .natural 53670 1749 19606486902,
  .natural 53189 1749 19616697439,
  .natural 52734 1749 19630378568,
  .natural 52302 1749 19647107676,
  .natural 51893 1749 19666963710,
  .natural 51504 1749 19689503910,
  .natural 51135 1749 19714794300,
  .natural 50784 1749 19742548739,
  .natural 50451 1749 19772824360,
  .natural 50134 1749 19805322422,
  .natural 49832 1749 19839913583,
  .natural 49130 2130 19389200712,
  .natural 48120 2101 19315576777,
  .natural 47156 2067 19253618541,
  .natural 46237 2047 19185825570,
  .natural 45359 2008 19143088438,
  .natural 44521 1987 19089180025,
  .natural 43720 1957 19050986360,
  .natural 42955 1927 19019536460,
  .natural 42224 1899 18992309012,
  .natural 41524 1869 18973694831,
  .natural 40854 1848 18949609773,
  .natural 40213 1824 18935022822,
  .natural 39618 1840 18874598404,
  .natural 39127 1880 18802516564,
  .natural 38731 1920 18750215123,
  .natural 38414 1960 18714484499,
  .natural 38166 2000 18693280422,
  .natural 37979 2040 18684936715,
  .natural 37844 2080 18687573320,
  .natural 37756 2120 18700107219,
  .natural 37709 2160 18721253571,
  .natural 37698 2200 18749930693,
  .natural 37721 2240 18785657657,
  .natural 37772 2280 18827164449,
  .natural 37851 2320 18874375732,
  .natural 37953 2360 18926234326,
  .natural 38078 2400 18982673417,
  .natural 38224 2440 19077652464,
  .natural 38397 2480 19299833526,
  .natural 38587 2520 19525106541,
  .natural 38792 2560 19753118856,
  .natural 39011 2600 19983707190,
  .natural 39243 2640 20216703463,
  .natural 39488 2680 20452133509,
  .natural 39744 2720 20689623738,
  .natural 40011 2760 20929193426,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent]) (by decide+kernel)
end aaa.bo9.dLO
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bo9.dLO
theorem dMQ:Interval 30 1 131:=
 dNe (xs:=[.absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .natural 65180 2135 20688110370,
  .natural 64451 2104 20682693205,
  .natural 63744 2084 20676664075,
  .natural 63057 2063 20674164316,
  .natural 62391 2041 20675560907,
  .natural 61745 2011 20684917402,
  .natural 61118 1990 20692818404,
  .natural 60510 1970 20703409975,
  .natural 59921 1949 20718068458,
  .natural 59350 1919 20743033885,
  .natural 58796 1898 20764858958,
  .natural 58259 1887 20781364345,
  .natural 57738 1866 20809411271,
  .natural 57234 1846 20840074127,
  .natural 56745 1825 20875015728,
  .natural 56272 1815 20901605695,
  .natural 55822 1815 20920785192,
  .natural 55396 1815 20943242544,
  .natural 54992 1815 20968710790,
  .natural 54608 1815 20996913117,
  .natural 54244 1815 21027911718,
  .natural 53341 2324 20510803704,
  .natural 52282 2283 20437917974,
  .natural 51269 2261 20359495380,
  .natural 50300 2221 20300337271,
  .natural 49372 2190 20241510423,
  .natural 48484 2159 20189319411,
  .natural 47633 2125 20146066183,
  .natural 46818 2104 20097741115,
  .natural 46036 2073 20064086363,
  .natural 45287 2042 20036756121,
  .natural 44569 2021 20005196162,
  .natural 43880 1990 19989541071,
  .natural 43219 1960 19978786700,
  .natural 42585 1939 19963228910,
  .natural 41976 1918 19952495789,
  .natural 41391 1887 19959447660,
  .natural 40829 1861 19965482544,
  .natural 40305 1880 19918043845,
  .natural 39873 1920 19861254189,
  .natural 39527 1960 19822808053,
  .natural 39255 2000 19800213039,
  .natural 39047 2040 19791359229,
  .natural 38895 2080 19794531384,
  .natural 38792 2120 19808212484,
  .natural 38733 2160 19831291945,
  .natural 38713 2200 19862661149,
  .natural 38727 2240 19901217366,
  .natural 38773 2280 19946469583,
  .natural 38848 2320 19997729479,
  .natural 38948 2360 20054116594,
  .natural 39071 2400 20115159088,
  .natural 39216 2440 20180588853,
  .natural 39381 2480 20249944381,
  .natural 39563 2520 20322575672,
  .natural 39771 2560 20549433170,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent]) (by decide+kernel)
end aaa.bo9.dLO
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bo9.dLO
theorem dMR:Interval 31 1 131:=
 dNe (xs:=[.absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .natural 67618 2192 21954512652,
  .natural 66933 2169 21955299303,
  .natural 66268 2148 21958644301,
  .natural 65621 2121 21967835334,
  .natural 64994 2095 21980472113,
  .natural 64384 2073 21994347507,
  .natural 63792 2052 22010988289,
  .natural 63217 2031 22030842304,
  .natural 62659 2010 22053993694,
  .natural 62118 1988 22081289670,
  .natural 61593 1967 22111185365,
  .natural 61083 1945 22145181135,
  .natural 60588 1926 22179834980,
  .natural 60109 1902 22222737005,
  .natural 59644 1881 22266199175,
  .natural 59005 2558 21799745162,
  .natural 57850 2515 21712054448,
  .natural 56742 2493 21622138230,
  .natural 55678 2451 21547511597,
  .natural 54658 2409 21480152060,
  .natural 53678 2382 21411239911,
  .natural 52738 2344 21354857512,
  .natural 51835 2322 21294871856,
  .natural 50967 2280 21253439809,
  .natural 50134 2259 21204012369,
  .natural 49333 2223 21170770178,
  .natural 48563 2192 21139736486,
  .natural 47824 2159 21116352096,
  .natural 47112 2138 21087903500,
  .natural 46428 2111 21069924212,
  .natural 45770 2084 21057152494,
  .natural 45138 2052 21054898075,
  .natural 44529 2031 21046265780,
  .natural 43943 2009 21043311239,
  .natural 43379 1988 21043778903,
  .natural 42836 1956 21062103840,
  .natural 42313 1934 21073172542,
  .natural 41810 1902 21102278858,
  .natural 41335 1920 21070042247,
  .natural 40944 1960 21025837329,
  .natural 40633 2000 20998998201,
  .natural 40391 2040 20987177778,
  .natural 40210 2080 20988633342,
  .natural 40082 2120 21001614368,
  .natural 40002 2160 21024987951,
  .natural 39963 2200 21057211812,
  .natural 39963 2240 21097775557,
  .natural 39996 2280 21145354701,
  .natural 40060 2320 21199450190,
  .natural 40151 2360 21259163073,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent]) (by decide+kernel)
end aaa.bo9.dLO
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bo9.dLO
theorem dMS:Interval 32 1 131:=
 dNe (xs:=[.absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .natural 71136 2279 23312602998,
  .natural 70466 2257 23318078249,
  .natural 69815 2235 23326811383,
  .natural 69181 2201 23343614095,
  .natural 68565 2179 23359163900,
  .natural 67966 2157 23377917530,
  .natural 67384 2135 23399955976,
  .natural 66819 2113 23425362252,
  .natural 66270 2091 23454060727,
  .natural 65736 2069 23485972835,
  .natural 65218 2047 23521343701,
  .natural 63901 2744 23248686565,
  .natural 62677 2709 22999779216,
  .natural 61514 2692 22892589893,
  .natural 60399 2653 22808630089,
  .natural 59327 2614 22731177772,
  .natural 58294 2581 22657658268,
  .natural 57301 2548 22590219878,
  .natural 56344 2515 22528395705,
  .natural 55423 2471 22477438932,
  .natural 54535 2448 22422352369,
  .natural 53681 2415 22377726043,
  .natural 52857 2382 22338449660,
  .natural 52064 2349 22304888453,
  .natural 51300 2321 22273627649,
  .natural 50564 2290 22249565961,
  .natural 49855 2257 22232343190,
  .natural 49171 2235 22211920279,
  .natural 48512 2212 22196884508,
  .natural 47876 2179 22194822323,
  .natural 47264 2146 22198446098,
  .natural 46673 2124 22196724544,
  .natural 46104 2102 22199541569,
  .natural 45554 2075 22211693333,
  .natural 45024 2053 22223198918,
  .natural 44513 2024 22247125785,
  .natural 44020 2002 22267524705,
  .natural 43544 1980 22292072308,
  .natural 43085 1958 22320883103,
  .natural 42647 1960 22322322084,
  .natural 42283 2000 22288513797,
  .natural 41996 2040 22271619691,
  .natural 41775 2080 22269249658,
  .natural 41612 2120 22279630983,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent]) (by decide+kernel)
end aaa.bo9.dLO
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bo9.dLO
theorem dMT:Interval 33 1 131:=
 dNe (xs:=[.absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .natural 74981 2357 24756290075,
  .natural 74321 2334 24767151664,
  .natural 73678 2311 24781122410,
  .natural 73052 2288 24798278321,
  .natural 72443 2265 24818697287,
  .natural 71851 2242 24842459138,
  .natural 70476 3008 25469284598,
  .natural 69157 2973 25205211854,
  .natural 67883 2923 24884731012,
  .natural 66655 2883 24612830594,
  .natural 65471 2848 24368111415,
  .natural 64328 2806 24100310193,
  .natural 63234 2784 23983282443,
  .natural 62187 2749 23908860790,
  .natural 61175 2715 23839483736,
  .natural 60199 2680 23775930075,
  .natural 59257 2645 23717847553,
  .natural 58347 2612 23664425108,
  .natural 57469 2578 23616716226,
  .natural 56621 2543 23574651897,
  .natural 55802 2509 23537475238,
  .natural 55011 2485 23500871307,
  .natural 54248 2451 23473949187,
  .natural 53511 2418 23451693426,
  .natural 52799 2390 23431629981,
  .natural 52111 2357 23419356599,
  .natural 51447 2333 23406322330,
  .natural 50806 2310 23397036330,
  .natural 50186 2276 23400058626,
  .natural 49588 2242 23408521854,
  .natural 49010 2219 23412830713,
  .natural 48451 2196 23421234354,
  .natural 47911 2173 23433842680,
  .natural 47390 2150 23450768023,
  .natural 46886 2127 23471723116,
  .natural 46399 2099 23502237179,
  .natural 45929 2081 23526153916,
  .natural 45474 2058 23559439620,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent]) (by decide+kernel)
end aaa.bo9.dLO
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bo9.dLO
theorem dMU:Interval 34 1 131:=
 dNe (xs:=[.absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .natural 77526 3272 27814068436,
  .natural 76112 3225 27482428312,
  .natural 74745 3189 27205764325,
  .natural 73423 3143 26891728409,
  .natural 72144 3106 26623166620,
  .natural 70907 3060 26321546853,
  .natural 69711 3024 26069324269,
  .natural 68554 2977 25775273202,
  .natural 67434 2942 25538502740,
  .natural 66352 2909 25315889430,
  .natural 65309 2886 25158872459,
  .natural 64311 2851 25092655615,
  .natural 63345 2815 25031585738,
  .natural 62411 2780 24975575962,
  .natural 61506 2745 24924389333,
  .natural 60632 2709 24878749844,
  .natural 59785 2674 24837706331,
  .natural 58966 2639 24801782190,
  .natural 58174 2615 24767320373,
  .natural 57407 2579 24741357056,
  .natural 56665 2544 24720113400,
  .natural 55947 2520 24699037877,
  .natural 55252 2485 24687350139,
  .natural 54580 2457 24677156114,
  .natural 53930 2433 24669255125,
  .natural 53300 2399 24671262230,
  .natural 52691 2374 24672583545,
  .natural 52102 2350 24677482563,
  .natural 51532 2315 24694480358,
  .natural 50980 2292 24707174385,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent]) (by decide+kernel)
end aaa.bo9.dLO
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bo9.dLO
theorem dMV:Interval 35 1 131:=
 dNe (xs:=[.absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .natural 77974 3327 28725108961,
  .natural 76685 3291 28457842303,
  .natural 75436 3242 28137541291,
  .natural 74225 3205 27877059230,
  .natural 73051 3168 27621939090,
  .natural 71912 3126 27349508988,
  .natural 70808 3084 27082345802,
  .natural 69738 3047 26842652629,
  .natural 68701 3014 26625705266,
  .natural 67696 2978 26416426296,
  .natural 66734 2954 26357026103,
  .natural 65802 2917 26302443897,
  .natural 64899 2880 26252799908,
  .natural 64023 2844 26207803403,
  .natural 63174 2819 26166205937,
  .natural 62351 2771 26132442416,
  .natural 61552 2747 26099344475,
  .natural 60779 2722 26070799847,
  .natural 60029 2685 26049284769,
  .natural 59302 2649 26032370640,
  .natural 58597 2624 26016575296,
  .natural 57914 2588 26008929074,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent]) (by decide+kernel)
end aaa.bo9.dLO
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bo9.dLO
theorem dMW:Interval 36 1 131:=
 dNe (xs:=[.absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .natural 79018 3392 29800028026,
  .natural 77824 3354 29535580382,
  .natural 76664 3310 29248094231,
  .natural 75537 3272 28993558307,
  .natural 74443 3229 28720686989,
  .natural 73379 3191 28475593167,
  .natural 72346 3154 28239810377,
  .natural 71342 3119 28017648453,
  .natural 70367 3082 27790643471,
  .natural 69429 3057 27698673971,
  .natural 68523 3020 27649595088,
  .natural 67642 2982 27604874873,
  .natural 66787 2956 27564877266,
  .natural 65956 2919 27529029377,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent]) (by decide+kernel)
end aaa.bo9.dLO
end
section
set_option backward.isDefEq.respectTransparency false
namespace aaa.bo9.dLO
theorem dMX:Interval 37 1 131:=
 dNe (xs:=[.absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .natural 79423 3416 30710564826,
  .natural 78332 3376 30449949671,
  .natural 77270 3337 30198546549,
  .natural 76237 3299 29956365221,
  .natural 75232 3260 29713634775,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent,
  .absent]) (by decide+kernel)
end aaa.bo9.dLO
end
