import ProximityPrize.SubmissionLower.FixedShiftToll19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
universe l
variable{α:Type l}
def gx2:gjB:=
 ⟨0,0,84164,55239,264939-3051*335,0,0,0,true⟩
structure gx3(I H S:Finset α) (b u:α→ℕ) (m:α→ℚ)
  (k B U R W:ℕ)(A:gjB)(F:ℚ):Prop where
 many:k≤I.card
 size:H.card≤k-1
 first:∀i∈I,gi2 (b i) (u i) (m i)
 high:∀i∈H,Frugal19 (b i) (u i) (m i)∧b i≤33∧25≤u i ∧
   (k=3→(gjc 200 1500 (b i) (u i):ℚ)≤ m i) ∧
   m i≤((giF*gja (b i) (u i):ℕ):ℚ)
 extra:∀i∈S,Frugal19 (b i) (u i) (m i)∧m i≤(gjc 200 1500 (b i) (u i):ℚ)
 width:(∑i∈I,b i)+(∑i∈H,b i)+(∑i∈S,b i)=B
 weight:(∑i∈I,u i)+(∑i∈H,u i)+(∑i∈S,u i)=U
 hB:B+R≤335
 hU:U+W≤145
 hD:(∑i∈I,(u i-b i))+(∑i∈H,(u i-b i))+(∑i∈S,(u i-b i))≤81
 front:∃M e:ℚ,A.accept R W M e H.Nonempty ∧
    F≤(A.C:ℚ)*giF+A.tax*e ∧
    ((giF*gjk (B+R) (U+W) 0:ℕ):ℚ) ≤
     (∑i∈I,m i)+(∑i∈H,m i)+(∑i∈S,m i)+M
def gx9(wide:Bool)(I H S:Finset α)(b u:α→ℕ)(m:α→ℚ)
  (B U R W:ℕ)(F:ℚ):Prop:=
 ∃(μ η ν:α→ℚ),(dLX 144500 63000 (B+R) (U+W) 0 0 0:ℚ)+(∑i∈I,μ i)+
  (∑i∈H,η i)+(∑i∈S,ν i)+F≤gjs ∧
  (∀i∈I,giE wide (b i) (u i) B U R W (m i) (μ i)) ∧
  (∀i∈H,giE wide (b i) (u i) B U R W (m i) (η i)) ∧
  ∀i∈S,giE wide (b i) (u i) B U R W (m i) (ν i)
def gx4(k:ℕ)(A:gjB)(V:giA):Prop:=
 ∀{α:Type l} {I H S:Finset α} {b u:α→ℕ} {m:α→ℚ} {B U R W:ℕ} {F:ℚ},
  gx3 I H S b u m k B U R W A F→V.has B U→ ∀wide,gx9 wide I H S b u m B U R W F
variable{I D H S:Finset α}{b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
 {k B U R W:ℕ}{A:gjB}{F:ℚ}
theorem gx3.frame(h:gx3 I H S b u m k B U R W A F):
  (⟨0,0,335-A.r,145-A.w⟩:giA).has B U:=by
 obtain⟨_,_,hh,_⟩:=h.front
 have:=hh.small
 have:=hh.few
 have:=h.hB
 have:=h.hU
 unfold giA.has
 dsimp only
 omega
theorem gi3.reduce(h:gi3 I H S b u m)(wide:Bool)
  (proof:gx4.{l} 3 gx2 ⟨0,0,335,145⟩):
  gjd wide I H S b u m:=by
 let x:=(∑i∈I,b i)+(∑i∈H,b i)+(∑i∈S,b i)
 let y:=(∑i∈I,u i)+(∑i∈H,u i)+(∑i∈S,u i)
 have hp:gx3 I H S b u m 3 x y 0 0 gx2 0:=by
  refine⟨h.many,h.size,h.first,?_,h.extra,rfl,rfl,h.hB,h.hU,h.hD,0,0,?_,?_,?_⟩
  · intro i hi
    obtain⟨ha,hb,hc,hd,he⟩:=h.high i hi
    exact⟨ha,hb,hc,fun _=>hd,he⟩
  · refine⟨by decide,by decide,?_,by decide,by decide,le_rfl,?_,fun _=>h.nonempty⟩ <;>
     norm_num[gx2,gjB.Q]
  · norm_num[gx2]
  simp only[add_zero]
  exact(Nat.cast_le.mpr (Nat.mul_le_mul_left _ (gjk.mono le_rfl le_rfl (Nat.zero_le _)))).trans h.mass
 obtain⟨μ,η,ν,hp,hq⟩:=proof hp hp.frame wide
 exact⟨μ,η,ν,by rwa[add_zero] at hp,hq⟩
theorem gi4.reduce(h:gi4 I D H S b u m see)(wide:Bool)
  (ha:A.covers wide D H b u m see)
  (proof:gx4.{l} 2 A ⟨0,0,335-A.r,145-A.w⟩):
  gji wide I D H S b u m see:=by
 obtain⟨ξ,e,hw,hf,ht⟩:=ha
 let x:=(∑i∈I,b i)+(∑i∈H,b i)+(∑i∈S,b i)
 let y:=(∑i∈I,u i)+(∑i∈H,u i)+(∑i∈S,u i)
 have hp:gx3 I H S b u m 2 x y (∑i∈D,b i) (∑i∈D,u i) A (∑i∈D,ξ i):=by
  refine⟨h.many,h.size,h.first,?_,h.extra,rfl,rfl,h.hB,h.hU,(Nat.le_add_right _ _).trans h.hD,
   _,e,hw,hf,?_⟩
  · intro i hi
    obtain⟨ha,hb,hc,hd⟩:=h.second i hi
    exact⟨ha,hb,hc,by omega,hd⟩
  exact(Nat.cast_le.mpr (Nat.mul_le_mul_left _ (gjk.mono le_rfl le_rfl (Nat.zero_le _)))).trans h.mass
 obtain⟨μ,η,ν,hp,hq,hr,hs⟩:=proof hp hp.frame wide
 exact⟨μ,η,ν,ξ,hp,hq,hr,hs,ht⟩
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
universe l
structure gxo where
 k:ℕ
 h:ℕ
 r:ℕ
 w:ℕ
def gxo.gx5(Gr:gxo)(A:gjB):Prop:=
 2≤Gr.k∧Gr.h≤1∧(Gr.h=1→ A.asW=true)∧Gr.r≤A.r∧Gr.w≤A.w
instance (Gr:gxo) (A:gjB):Decidable (Gr.gx5 A):=by unfold gxo.gx5;infer_instance
structure gxq where
 s:ℕ
 t:ℕ
 d:ℕ
 gap:ℕ
 ap9:ℤ
 gx:ℕ
 gy:ℕ
namespace gxq
variable(G:gxq)(Gr:gxo)(V:giA)(A:gjB)
def shift(B U:ℕ):ℤ:=
  G.gx*((V.b1:ℤ)-B)+G.gy*((V.u1:ℤ)-U)-G.gap
def main:gwX:=
  ⟨G.shift V 0 0,G.s,G.t,-(G.gx:ℤ),-(G.gy:ℤ)⟩
def high:gwX:=⟨G.ap9,G.s,G.t,0,0⟩
def low:gwX:=⟨0,G.s,G.t,0,0⟩
def net:ℤ:=A.C+(↑(A.tax-G.d:ℕ):ℤ)*A.E
def front(a c:ℕ)(q:ℤ):Prop:=
 a*G.d+Gr.k*G.gx≤G.s∧c*G.d+Gr.k*G.gy≤G.t ∧
 (dLX 144500 63000 (V.b0+Gr.r) (V.u0+Gr.w) 0 0 0:ℤ)+giF*
  ((G.s:ℤ)*V.b1+G.t*V.u1-Gr.k*G.gap+G.ap9+G.net A-
   G.d*(q+(a:ℤ)*V.b1+(c:ℤ)*V.u1))≤gjs
instance (a c:ℕ) (q:ℤ):Decidable (G.front Gr V A a c q):=by unfold front;infer_instance
def cfu:Prop:=
 0<V.b0∧0<V.u0∧G.shift V V.b0 V.u0≤0 ∧
 (G.ap9<0→Gr.h=1)∧(0<G.ap9→Gr.k=2) ∧
  (G.front Gr V A 114 979 (A.δ+if 36≤V.b0+A.r then 630 else 0) ∨
  G.front Gr V A 20 1400 A.η ∨
  36≤V.b0+A.r∧G.front Gr V A 0 0 (A.β+3051*V.b0))
instance:Decidable (G.cfu Gr V A):=by unfold cfu;infer_instance
variable{G Gr V A}{α:Type l}{I H S:Finset α}{b u:α→ℕ}{m:α→ℚ}
 {B U R W:ℕ}{F e M:ℚ}
theorem aDc(G:gxq)(h:A.accept R W M e H.Nonempty)
  (hf:F≤(A.C:ℚ)*giF+A.tax*e):
  F≤(G.net A:ℚ)*giF+G.d*e:=by
 have he:=mul_le_mul_of_nonneg_left h.top (Nat.cast_nonneg (α:=ℚ) (A.tax-G.d))
 have htax:=mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr
  (show A.tax≤A.tax-G.d+G.d by omega)) h.aLs
 unfold net
 push_cast at he htax ⊢
 linarith only[he,htax,hf]
theorem dWr(hg:G.cfu Gr V A)(h:gx3 I H S b u m Gr.k B U R W A F)
  (hv:V.has B U):
  ∃a c:ℕ, ∃q:ℤ,G.front Gr V A a c q ∧
   F+G.d*((q:ℚ)+a*B+c*U)*giF≤(G.net A:ℚ)*giF+
    G.d*((∑i∈I,m i)+(∑i∈H,m i)+∑i∈S,m i):=by
 obtain⟨M,e,hw,hf,hm⟩:=h.front
 have step (a c:ℕ) (q:ℤ) (ht:G.front Gr V A a c q)
   (hn:q+(a:ℤ)*B+(c:ℤ)*U+A.Q R W≤gjk (B+R) (U+W) 0):
    F+G.d*((q:ℚ)+a*B+c*U)*giF≤(G.net A:ℚ)*giF+
    G.d*((∑i∈I,m i)+(∑i∈H,m i)+∑i∈S,m i):=by
  have hn':=mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℚ) |>.mpr hn) (Nat.cast_nonneg giF)
  push_cast at hn' hm
  have h₁:((q:ℚ)+a*B+c*U)*giF+e ≤
    (∑i∈I,m i)+(∑i∈H,m i)+∑i∈S,m i:=by linarith only[hn',hw.first,hm]
  linarith only[G.aDc hw hf,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) G.d)]
 have hb:=h.hB
 have hu:=h.hU
 have hx:=hv.1
 have hs:=hw.small
 have h₀:=hw.second
 have h₁:=hw.arP
 rcases hg.2.2.2.2.2 with ht|ht|⟨he,ht⟩
 · refine⟨_,_,_,ht,step _ _ _ ht ?_⟩
   unfold gjB.Q gjk
   dsimp only
   split_ifs<;>omega
 · refine⟨_,_,_,ht,step _ _ _ ht ?_⟩
   unfold gjk
   dsimp only
   split_ifs<;>omega
 · refine⟨_,_,_,ht,step _ _ _ ht ?_⟩
   unfold gjk
   dsimp only
   split_ifs<;>omega
theorem gWz(hg:G.cfu Gr V A)(h:gx3 I H S b u m Gr.k B U R W A F)
  (hz:Gr.gx5 A)(hv:V.has B U):
  (I.card:ℤ)*G.shift V B U≤Gr.k*G.shift V B U∧(H.card:ℤ)*G.ap9≤G.ap9:=by
 have hd:G.shift V B U≤0:=by
  refine le_trans ?_ hg.2.2.1
  unfold shift
  have h₁:=hv.1
  have h₂:=hv.2.2.1
  gcongr
 refine⟨mul_le_mul_of_nonpos_right (by exact_mod_cast h.many) hd,?_⟩
 rcases lt_trichotomy G.ap9 0 with ha|ha|ha
 · obtain⟨M,e,hw,_⟩:=h.front
   have he:=card_pos.mpr (hw.gate (hz.2.2.1 (hg.2.2.2.1 ha)))
   simpa only[one_mul] using mul_le_mul_of_nonpos_right (show(1:ℤ)≤H.card by omega) ha.le
 · simp[ha]
 · have ht:=hg.2.2.2.2.1 ha
   have hs:=h.size
   simpa only[one_mul] using mul_le_mul_of_nonneg_right (show(H.card:ℤ)≤1 by omega) ha.le
end gxq
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
universe l
namespace gxq
variable{G:gxq}{Gr:gxo}{V:giA}{A:gjB}
 {α:Type l}{I H S J:Finset α}{b u:α→ℕ}{m:α→ℚ}
 {B U R W:ℕ}{F:ℚ}{wide:Bool}
def fCz(G:gxq)(L:gwX)(wide:Bool)(j g B U R W:ℕ)(t:ℚ):Prop:=
 ∃μ,μ+G.d*t≤(L.eval j g B U:ℚ)∧giE wide j g B U R W t μ
theorem grouped{L:gwX}
  (p:∀i∈J,G.fCz L wide (b i) (u i) B U R W (m i))
  (hb:L.b=G.s)(hu:L.u=G.t):
  ∃μ:α→ℚ,
   (∑i∈J,μ i)+G.d*(∑i∈J,m i)≤(giF:ℚ)*
    (G.s*↑(∑i∈J,b i)+G.t*↑(∑i∈J,u i)+J.card*((L.offset:ℚ)+L.x*B+L.y*U)) ∧
   ∀i∈J,giE wide (b i) (u i) B U R W (m i) (μ i):=by
 classical
 unfold fCz at p
 choose! μ hμ hp using p
 refine⟨μ,?_,hp⟩
 have h:=sum_le_sum hμ
 unfold gwX.eval at h
 rw[hb,hu,sum_add_distrib,←mul_sum,←Int.cast_sum,←mul_sum,
  sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
  sum_const,sum_const,sum_const,←mul_sum,←mul_sum] at h
 simp only[nsmul_eq_mul] at h
 push_cast at h ⊢
 linarith only[h]
theorem collect(hg:G.cfu Gr V A)(h:gx3 I H S b u m Gr.k B U R W A F)
  (hz:Gr.gx5 A)(hv:V.has B U)
  (hp:∀i∈I,G.fCz (G.main V) wide (b i) (u i) B U R W (m i))
  (hq:∀i∈H,G.fCz G.high wide (b i) (u i) B U R W (m i))
  (hr:∀i∈S,G.fCz G.low wide (b i) (u i) B U R W (m i)):
  gx9 wide I H S b u m B U R W F:=by
 obtain⟨μ,hμ,h₁⟩:=grouped hp rfl rfl
 obtain⟨η,hη,h₂⟩:=grouped hq rfl rfl
 obtain⟨ν,hν,h₃⟩:=grouped hr rfl rfl
 refine⟨μ,η,ν,?_,h₁,h₂,h₃⟩
 obtain⟨a,c,q,⟨h₄,h₅,h₆⟩,h₇⟩:=dWr hg h hv
 obtain⟨h₈,h₉⟩:=gWz hg h hz hv
 obtain⟨_,_,hh,_⟩:=h.front
 have hs:=Nat.add_le_add hv.1 (hz.2.2.2.1.trans hh.small)
 have ht:=Nat.add_le_add hv.2.2.1 (hz.2.2.2.2.trans hh.few)
 have ho:dLX 144500 63000 (B+R) (U+W) 0 0 0 ≤
   dLX 144500 63000 (V.b0+Gr.r) (V.u0+Gr.w) 0 0 0:=by
  have hB:=Nat.add_pos_left hg.1 Gr.r
  have hU:=Nat.add_pos_left hg.2.1 Gr.w
  rw[gj4 (hB.trans_le hs) (hU.trans_le ht),gj4 hB hU]
  exact gw3 _ _ _ _ _ _ hs ht
 have hb:=Nat.cast_le (α:=ℚ) |>.mpr ho
 have hl:=mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℚ) |>.mpr h₈) (Nat.cast_nonneg giF)
 have hh':=mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℚ) |>.mpr h₉) (Nat.cast_nonneg giF)
 have hv₁:=Nat.cast_le (α:=ℚ) |>.mpr hv.2.1
 have hv₂:=Nat.cast_le (α:=ℚ) |>.mpr hv.2.2.2
 have hx:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
  (Nat.cast_le (α:=ℚ) |>.mpr h₄) (sub_nonneg.mpr hv₁)) (Nat.cast_nonneg giF)
 have hy:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
  (Nat.cast_le (α:=ℚ) |>.mpr h₅) (sub_nonneg.mpr hv₂)) (Nat.cast_nonneg giF)
 have ht':=Int.cast_le (R:=ℚ) |>.mpr h₆
 have he:=congrArg (fun n:ℕ=>(giF:ℚ)*G.s*n) h.width
 have hf:=congrArg (fun n:ℕ=>(giF:ℚ)*G.t*n) h.weight
 dsimp only[main,high,low,shift] at hμ hη hν hl
 push_cast at hμ hη hν hb hl hh' hx hy ht' he hf
 linarith only[hμ,hη,hν,hb,hl,hh',hx,hy,ht',he,hf,h₇]
end gxq
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
universe l
namespace gxo
variable(Gr:gxo)
def line(d:ℕ):=4939*(Gr.k-d)+3265*Gr.h
def left(d:ℕ):=13*(Gr.k-d)+9*Gr.h
def aLs(d:ℕ):=3*(Gr.k-d)+25*Gr.h
def gxC(V:giA):giA:=
 ⟨max V.b0 (max (Gr.left 0) ((Gr.line 0-118*V.u1+34)/35)),
  max V.u0 (max (Gr.aLs 0) ((Gr.line 0-35*V.b1+117)/118)),V.b1,V.u1⟩
def region(V:giA)(mode:ℕ):giA:=
 if mode=0 then ⟨13,3,V.b1-Gr.left 1,V.u1-Gr.aLs 1⟩
 else if mode=1 then gwW else ⟨9,25,33,37⟩
def ghY(V E:giA)(mode:ℕ):giA:=
 if mode=0 then
  ⟨max V.b0 (E.b0+max (Gr.left 1) ((Gr.line 1-118*(V.u1-E.u0)+34)/35)),
   max V.u0 (E.u0+max (Gr.aLs 1) ((Gr.line 1-35*(V.b1-E.b0)+117)/118)),
   V.b1,min V.u1 (min (E.u1+3*(V.b1-E.b0)) (V.b1+E.b1-E.b0+81))⟩
 else V
def skip(V E:giA)(mode:ℕ):Prop:=
 if mode=0 then
  (3*E.b1<E.u0∨E.b1+81<E.u0∨giI E.b1 E.u1<gw5 E.b0 E.u0 ∨
   35*E.b1+118*E.u1<4939∨81<E.u0-E.b1+(V.u0-E.u1-(V.b1-E.b0)) ∨
   E.u1+3*(V.b1-E.b0)<V.u0∨35*(V.b1-E.b0)+118*(V.u1-E.u0)<Gr.line 1)
 else E.gT1
instance (V E:giA) (mode:ℕ):Decidable (Gr.skip V E mode):=by unfold skip;split<;>infer_instance
structure Main(j g B U:ℕ) (t:ℚ):Prop where
 item:gi2 j g t
 width:j+Gr.left 1≤B
 weight:g+Gr.aLs 1≤U
 aav:Gr.line 1≤35*(B-j)+118*(U-g)
 thin:U-g≤3*(B-j)
 ati:g-j+(U-g-(B-j))≤81
 gw6:B≤335
 gw7:U≤145
def gx6(mode j g B U:ℕ)(t:ℚ):Prop:=
 if mode=0 then Gr.Main j g B U t
 else Frugal19 j g t∧(if mode=1 then t≤(gjc 200 1500 j g:ℚ)
  else (Gr.k=3→(gjc 200 1500 j g:ℚ)≤t)∧t≤((giF*gja j g:ℕ):ℚ))
variable{Gr}{V E:giA}{mode j g B U:ℕ}{t:ℚ}
theorem Main.ghY(h:Gr.Main j g B U t)(hv:V.has B U)(he:E.has j g):
  (Gr.ghY V E 0).has B U:=by
 obtain⟨_,hx,hy,h₀,h₁,hd,_⟩:=h
 obtain⟨_,_,_,_⟩:=hv
 obtain⟨_,_,_,_⟩:=he
 simp only[gxo.ghY,if_true,giA.has]
 omega
theorem gx6.possible(h:Gr.gx6 mode j g B U t)(hv:V.has B U)(he:E.has j g):
  ¬ Gr.skip V E mode:=by
 unfold gx6 at h
 unfold skip
 split_ifs at h ⊢
 · have hi:=h.item
   have t₀:=hi.low.trans hi.cap
   have t₁:=Nat.le_of_mul_le_mul_left (Nat.cast_le.mp t₀) (show 0<giF by decide)
   have t₂:=giI.mono he.2.1 he.2.2.2
   obtain⟨_,hx,hy,h₀,h₁,hd,_⟩:=h
   have h₂:=hi.ux
   have h₃:=hi.line
   obtain⟨_,_,_,_⟩:=hv
   obtain⟨_,_,_,_⟩:=he
   unfold gw5 at *
   omega
 all_goals exact h.1.gT0 he
theorem gx6.ghY(h:Gr.gx6 mode j g B U t)(hv:V.has B U)(he:E.has j g):
  (Gr.ghY V E mode).has B U:=by
 by_cases hm:mode=0
 · subst mode
   simp only[gx6,if_true] at h
   exact h.ghY hv he
 simpa only[gxo.ghY,if_neg hm] using hv
end gxo
namespace gx3
open scoped Classical
variable{Gr:gxo}{V:giA}{A:gjB}
 {α:Type l}{I H S J:Finset α}{b u:α→ℕ}{m:α→ℚ}
 {B U R W:ℕ}{F:ℚ}{i:α}
theorem gWA(h:gx3 I H S b u m Gr.k B U R W A F)(hz:Gr.gx5 A)
  (hJ:J⊆I)(d:ℕ)(hk:Gr.k-d≤J.card):
  let x:=(∑i∈J,b i)+(∑i∈H,b i)+(∑i∈S,b i)
  let y:=(∑i∈J,u i)+(∑i∈H,u i)+(∑i∈S,u i)
  let z:=(∑i∈J,(u i-b i))+(∑i∈H,(u i-b i))+(∑i∈S,(u i-b i))
  Gr.left d≤x∧Gr.aLs d≤y∧Gr.line d≤35*x+118*y∧y≤3*x∧y≤x+z:=by
 have p (j) (hj:j∈J):=h.first j (hJ hj)
 have hx:13*J.card≤ ∑i∈J,b i:=by simpa[Nat.mul_comm] using sum_le_sum (s:=J) fun i hi=>(p i hi).aaS
 have hy:3*J.card≤ ∑i∈J,u i:=by simpa[Nat.mul_comm] using sum_le_sum (s:=J) fun i hi=>(p i hi).us
 have ht:=sum_le_sum (s:=J) fun i hi=>(p i hi).line
 rw[sum_const,sum_add_distrib,←mul_sum,←mul_sum,smul_eq_mul,Nat.mul_comm] at ht
 have ha:=sum_le_sum (s:=H) fun i hi=>(h.high i hi).2.2.1
 rw[sum_const,smul_eq_mul,Nat.mul_comm] at ha
 have hb (i) (hi:i∈H):9≤b i:=by
  have:=(h.high i hi).2.2.1
  have:=(h.high i hi).1.ux
  omega
 have hc:9*H.card≤ ∑i∈H,b i:=by simpa[Nat.mul_comm] using sum_le_sum hb
 have hn:Gr.h≤H.card:=by
  obtain⟨_,_,hw,_⟩:=h.front
  have:=hz.2.1
  by_cases hh:Gr.h=1
  · exact hh.trans_le (card_pos.mpr (hw.gate (hz.2.2.1 hh)))
  omega
 dsimp only[gxo.left,gxo.aLs,gxo.line]
 refine⟨by omega,by omega,by omega,?_,?_⟩
 · rw[Nat.mul_add,Nat.mul_add,mul_sum,mul_sum,mul_sum]
   exact add_le_add (add_le_add (sum_le_sum fun i hi=>(p i hi).ux)
    (sum_le_sum fun i hi=>(h.high i hi).1.ux)) (sum_le_sum fun i hi=>(h.extra i hi).1.ux)
 have slice (T:Finset α):
   (∑i∈T,u i)≤(∑i∈T,b i)+(∑i∈T,(u i-b i)):=by
  rw[←sum_add_distrib];exact sum_le_sum fun i hi=>by omega
 have:=slice J
 have:=slice H
 have:=slice S
 omega
theorem gxC(h:gx3 I H S b u m Gr.k B U R W A F)(hz:Gr.gx5 A)
  (hv:V.has B U):(Gr.gxC V).has B U:=by
 have hn:=h.gWA hz (show I⊆I from fun _ h=>h) 0 h.many
 dsimp only at hn
 rw[h.width,h.weight] at hn
 obtain⟨_,_,_,_⟩:=hv
 dsimp only[gxo.gxC,giA.has]
 omega
theorem selection(h:gx3 I H S b u m Gr.k B U R W A F)(hz:Gr.gx5 A)
  (hi:i∈I):Gr.Main (b i) (u i) B U (m i):=by
 have hn:=h.gWA hz (erase_subset i I) 1 (by rw[card_erase_of_mem hi];exact Nat.sub_le_sub_right h.many 1)
 have hb:=sum_erase_add I b hi
 have hu:=sum_erase_add I u hi
 have he:=sum_erase_add I (fun j=>u j-b j) hi
 have:=h.hD
 have:=h.width
 have:=h.weight
 have:=h.hB
 have:=h.hU
 dsimp only at hn
 exact⟨h.first i hi,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
end gx3
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
namespace gxo
variable{Gr:gxo}{V E:giA}{mode j g B U:ℕ}{t:ℚ}
def lower(E:giA)(flag:ℕ):gwX:=
 if flag%4=1 then ⟨0,114,979,0,0⟩
 else if flag%4=2 then ⟨0,20,1400,0,0⟩
 else if flag%4=3 then ⟨0,200,1500,0,0⟩
 else ⟨gw5 E.b0 E.u0,0,0,0,0⟩
def upper(E:giA)(mode flag:ℕ):gwX:=
 if mode=0 then
  if flag<4 then ⟨giI E.b1 E.u1,0,0,0,0⟩
  else ⟨(gV9 E.b1 E.u1:ℤ)-60000,200,1500,0,0⟩
 else if mode=1 then ⟨0,200,1500,0,0⟩
 else ⟨if E.u1≤31 then 19100 else if E.u1≤32 then 22900 else 24126,200,1500,0,0⟩
def permits(Gr:gxo)(mode flag:ℕ)(E:giA):Prop:=
 (flag%4=1→94*E.b1≤421*E.u0) ∧
 (flag%4=2→421*E.u1≤94*E.b0) ∧
 (flag%4=3→mode=2∧Gr.k=3)
instance (Gr:gxo) (flag:ℕ):Decidable (Gr.permits mode flag E):=by unfold permits;infer_instance
theorem gx6.low(h:Gr.gx6 mode j g B U t):
  ((giF*gw5 j g:ℕ):ℚ)≤t:=by
 unfold gx6 at h
 split at h
 · exact h.item.low
 exact h.1.low
theorem gx6.left{flag:ℕ}(h:Gr.gx6 mode j g B U t)
  (he:E.has j g)(hp:Gr.permits mode flag E):
  ((lower E flag).eval j g B U:ℚ)≤t:=by
 by_cases h₀:flag%4=3
 · obtain⟨rfl,h₁⟩:=hp.2.2 h₀
   simp only[gx6,show ¬(2:ℕ)=0 by decide,show ¬(2:ℕ)=1 by decide,if_false] at h
   refine le_trans ?_ (h.2.1 h₁)
   norm_num[lower,h₀,gwX.eval,gjc]
 refine le_trans ?_ h.low
 rw[←Int.cast_natCast,Int.cast_le,Int.natCast_mul]
 unfold lower gwX.eval
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 obtain⟨h₁,h₂,h₃,h₄⟩:=he
 obtain⟨hp₁,hp₂,hp₃⟩:=hp
 unfold gw5
 split_ifs<;>dsimp only<;>omega
theorem gx6.right(h:Gr.gx6 mode j g B U t)(he:E.has j g)(flag:ℕ):
  t≤((upper E mode flag).eval j g B U:ℚ):=by
 unfold gx6 at h
 split at h
 · rename_i hm
   subst mode
   have hj:=h.item
   have:=h.width
   have:=h.weight
   have:=h.gw6
   have:=h.gw7
   have:=h.ati
   obtain⟨h₀,h₁⟩:=gV9.take (show j≤335 by omega) (show g≤145 by omega)
    hj.aaS hj.us hj.ux (by omega) hj.line
   have hx:=gV9.mono he.2.1 he.2.2.2
   have hy:=giI.mono he.2.1 he.2.2.2
   refine hj.cap.trans ?_
   rw[←Int.cast_natCast,Int.cast_le,Int.natCast_mul]
   unfold upper gwX.eval
   apply mul_le_mul_of_nonneg_left _ (by positivity)
   split_ifs<;>dsimp only<;>omega
 rename_i hm
 obtain⟨_,ht⟩:=h
 split at ht
 · rename_i h₁
   refine ht.trans ?_
   norm_num[upper,hm,h₁,gwX.eval,gjc]
 rename_i h₁
 have:=he.2.2.2
 refine ht.2.trans ?_
 rw[←Int.cast_natCast,Int.cast_le,Int.natCast_mul]
 unfold upper gwX.eval gja
 apply mul_le_mul_of_nonneg_left _ (by positivity)
 split_ifs<;>dsimp only<;>omega
def accepts(E:giA)(mode:ℕ)(p:gUx)(wide:Bool):Prop:=
 (mode=0∧(gw1 p.s p.v p.f p.rate wide∨gw0 E.b1 E.u1 p.s p.v p.f p.rate)) ∨
 (p.rate=118023∧40*(E.b1-1)≤p.s∧2*E.u1≤p.v+5 ∧
   (p.f=118023^2∨(E.b1≤251∧p.f=7766500000 ∧
    (mode=0∨0<E.b0∧0<E.u0∧gwZ E.b0 E.u0=true))))
instance (p:gUx) (wide:Bool):Decidable (accepts E mode p wide):=by
 unfold accepts;infer_instance
theorem gx6.ticket(h:Gr.gx6 mode j g B U t)(he:E.has j g)
  {wide:Bool}{p:gUx}(ha:accepts E mode p wide)(hs:33*p.v≤p.s):
  gWB j g p.s p.v p.f p.rate wide false:=by
 have hupp (hm:mode=0):dLX 540 235 j g 0 0 0≤187475410:=by
  simp only[gx6,hm,if_true] at h
  exact h.item.bho.upper h.item.us h.item.ux
 obtain⟨hb,hb₁,hu,hu₁⟩:=he
 refine .inl ?_
 rcases ha with ⟨hm,hf|⟨hr,hg,he,hb',hu',hB⟩⟩|⟨hr,hs',hv,hf⟩
 · exact .inr ⟨hupp hm,.inl hf⟩
 · exact .inr ⟨hupp hm,.inr ⟨hr,hb₁.trans hg,he,by omega,by omega,hB⟩⟩
 refine .inl ⟨hr,by omega,hs,by omega,?_⟩
 rcases hf with hf|⟨h₁,h₂,h₃⟩
 · exact .inl hf
 refine .inr ⟨hb₁.trans h₁,h₂,?_⟩
 rcases h₃ with hm|⟨ha,hb',hc⟩
 · exact .inr (hupp hm)
 refine .inl ?_
 unfold gwZ at *
 rw[decide_eq_true_eq,gj4 (ha.trans_le hb) (hb'.trans_le hu)]
 rw[decide_eq_true_eq,gj4 ha hb'] at hc
 exact(gw3 _ _ _ _ _ _ hb hu).trans hc
theorem plain{wide:Bool}{R W:ℕ}{μ:ℚ}(h:gjr wide false j g B U R W t μ):
  giE wide j g B U R W t μ:=by
 obtain⟨n,s,v,f,r,ε,hn,ht,hp⟩:=h
 exact⟨n,s,v,f,r,ε,hn,ht.resolve_right (by simp),hp⟩
end gxo
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
universe l
namespace gxq
open gxo
variable(G:gxq)(Gr:gxo)(V E:giA)(mode flag:ℕ)
def gWy:gwX:=
 if mode=0 then G.main V else if mode=1 then G.low else G.high
def gUF:gUy:=⟨G.gWy V mode,G.d,Gr.r,Gr.w⟩
def ag9(p:gUx)(wide:Bool):Prop:=
 accepts E mode p wide∧(G.gUF Gr V mode).gUB E (Gr.ghY V E mode) p
  (lower E flag) (upper E mode flag)
instance (p:gUx) (wide:Bool):Decidable (G.ag9 Gr V E mode flag p wide):=by
 unfold ag9;infer_instance
def gUG(a:ℕ):Prop:=
 Gr.permits mode (a%8) E ∧
 G.ag9 Gr V E mode (a%8) (gUx.aha E (Gr.ghY V E mode) a false) false ∧
  (if (a >>> 3)%64≠0 then (gUx.aha E (Gr.ghY V E mode) a false).rate=118023
   else G.ag9 Gr V E mode (a%8) (gUx.aha E (Gr.ghY V E mode) a true) true)
instance (a:ℕ):Decidable (G.gUG Gr V E mode a):=by unfold gUG;infer_instance
def test(G:gxq)(Gr:gxo)(V E:giA)(mode:ℕ):gwS→Bool
 | .skip=>decide (Gr.skip V E mode)
 | .pay a=>decide (G.gUG Gr V E mode a)
 | .fork top l r=>
  G.test Gr V (E.giS top false) mode l && G.test Gr V (E.giS top true) mode r
variable{G Gr V E mode flag}{a B U R W j g:ℕ}{t:ℚ}{s:gwS}
theorem gUG.take(h:G.gUG Gr V E mode a)(wide:Bool):
  ∃p,G.ag9 Gr V E mode (a%8) p wide:=by
 obtain⟨_,h,f⟩:=h
 cases wide
 · exact⟨_,h⟩
 split at f
 · refine⟨gUx.aha E (Gr.ghY V E mode) a false,?_,h.2⟩
   rcases h.1 with ⟨hm,hf|hn⟩|hc
   · have:=hf.1
     omega
   · exact .inl ⟨hm,.inr hn⟩
   exact .inr hc
 exact⟨_,f⟩
theorem test.sound(h:G.test Gr V E mode s=true)
  (hj:Gr.gx6 mode j g B U t)(he:E.has j g)(hv:V.has B U)
  (hv₀:0<V.b0)(hr:Gr.r≤R)(hw:Gr.w≤W)(wide:Bool):
  G.fCz (G.gWy V mode) wide j g B U R W t:=by
 induction s generalizing E with
 | skip=>exact(hj.possible hv he (of_decide_eq_true h)).elim
 | pay a=>
  have hs:G.gUG Gr V E mode a:=of_decide_eq_true h
  obtain⟨p,h₀,h₁⟩:=hs.take wide
  have hp:0<(Gr.ghY V E mode).b0:=by
   unfold gxo.ghY
   split<;>simp only[hv₀,lt_max_iff,true_or]
  obtain⟨μ,hμ,hf⟩:=h₁.sound he (hj.ghY hv he) hp hr hw
   (hj.left he hs.1) (hj.right he _) (hj.ticket he h₀ h₁.2.1)
  exact⟨μ,hμ,plain hf⟩
 | fork top l r hl hr'=>
  simp only[test,Bool.and_eq_true] at h
  rcases he.giS top with hh|hh
  · exact hl h.1 hh
  exact hr' h.2 hh
theorem finish{A:gjB}{q p:gwS}
  (hz:Gr.gx5 A)(hg:G.cfu Gr V A)
  (h₁:G.test Gr V (Gr.region V 0) 0 s=true)
  (h₂:G.test Gr V (Gr.region V 1) 1 q=true)
  (h₃:G.test Gr V (Gr.region V 2) 2 p=true):gx4.{l} Gr.k A V:=by
 intro α I H S b u m B U R W F h hv wide
 obtain⟨_,_,hw,_⟩:=h.front
 have hr:=hz.2.2.2.1.trans hw.small
 have hu:=hz.2.2.2.2.trans hw.few
 refine collect hg h hz hv ?_ ?_ ?_
 · intro i hi
   have hf:=h.selection hz hi
   have ha:Gr.gx6 0 (b i) (u i) B U (m i):=hf
   refine test.sound h₁ ha ?_ hv hg.1 hr hu wide
   have:=hf.item.aaS
   have:=hf.item.us
   have:=hf.width
   have:=hf.weight
   have:=hv.2.1
   have:=hv.2.2.2
   simp only[region,if_true,giA.has]
   omega
 · intro i hi
   obtain⟨ha,hb,hc,hd,he⟩:=h.high i hi
   have hh:Gr.gx6 2 (b i) (u i) B U (m i):=by
    simp only[gx6,show ¬(2:ℕ)=0 by decide,show ¬(2:ℕ)=1 by decide,if_false]
    exact⟨ha,hd,he⟩
   refine test.sound h₃ hh ?_ hv hg.1 hr hu wide
   have:=ha.ux
   have:=ha.extent.2.2.2
   norm_num[region,giA.has,gwW] at this ⊢
   omega
 · intro i hi
   have ha:=h.extra i hi
   have hh:Gr.gx6 1 (b i) (u i) B U (m i):=by
    simp only[gx6,show ¬(1:ℕ)=0 by decide,if_false,if_true]
    exact ha
   exact test.sound h₂ hh ha.1.extent hv hg.1 hr hu wide
end gxq
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
universe l
def gxp(Gr:gxo)(L:List gjB)(V:giA):Prop:=
 ∀A∈L,Gr.gx5 A→ gx4.{l} Gr.k A V
def gxD(k:ℕ)(L:List gjB):Prop:=
 ∀A∈L,gx4.{l} k A ⟨0,0,335-A.r,145-A.w⟩
namespace gxp
variable{Gr:gxo}{L:List gjB}{V V₀ V₁:giA}
def good(Gr:gxo)(L:List gjB)(V:giA)(G:gxq)
  (s q p:gwS):=
 (L.all (fun A=>decide (G.cfu Gr V A))) &&
 G.test Gr V (Gr.region V 0) 0 s &&
 G.test Gr V (Gr.region V 1) 1 q &&
 G.test Gr V (Gr.region V 2) 2 p
theorem dLS(G:gxq)(s q p:gwS)
  (hg:good Gr L (Gr.gxC V) G s q p=true):gxp.{l} Gr L V:=by
 intro A ha hz α I H S b u m B U R W F h hv
 simp only[good,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hg
 obtain⟨⟨⟨hf,hm⟩,hs⟩,hh⟩:=hg
 exact gxq.finish hz (hf A ha) hm hs hh h (h.gxC hz hv)
theorem empty(hg:(Gr.gxC V).b1<(Gr.gxC V).b0 ∨
  (Gr.gxC V).u1<(Gr.gxC V).u0):gxp.{l} Gr L V:=by
 intro A ha hz α I H S b u m B U R W F h hv
 obtain⟨_,_,_,_⟩:=h.gxC hz hv
 omega
theorem join(a:gxp.{l} Gr L V₀)(b:gxp.{l} Gr L V₁)
  (h:∀x y,V.has x y→V₀.has x y∨V₁.has x y):gxp.{l} Gr L V:=by
 intro A ha hz α I H S b' u m B U R W F hp hv
 rcases h _ _ hv with hv|hv
 · exact a A ha hz hp hv
 exact b A ha hz hp hv
theorem batch(a:gxp.{l} Gr L V)
  (h:  (L.all (fun A=>decide (Gr.gx5 A∧V.b0=0∧V.u0=0 ∧
    335-A.r≤V.b1∧145-A.w≤V.u1)))=true):
  gxD.{l} Gr.k L:=by
 intro A ha α I H S b u m B U R W F hp hv
 simp only[List.all_eq_true,decide_eq_true_eq] at h
 obtain⟨hz,hb,hu,h₁,h₂⟩:=h A ha
 exact a A ha hz hp ⟨by omega,hv.2.1.trans h₁,by omega,hv.2.2.2.trans h₂⟩
end gxp
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
universe l
namespace gjB
variable(A:gjB)
def gxx(B U:ℕ):ℤ:=
 let t:=max (A.δ+(if 36≤B+A.r then 630 else 0)+114*B+979*U) (A.η+20*B+1400*U)
 if 36≤B+A.r then max t (A.β+3051*B) else t
theorem gx8{α:Type l}{H:Finset α}{M e:ℚ}{B U R W:ℕ}
  (hw:A.accept R W M e H.Nonempty)(hb:B+R≤335)(hu:U+W≤145):
  A.gxx B U+A.Q R W≤gjk (B+R) (U+W) 0:=by
 have h₁:=hw.second
 have h₂:=hw.arP
 have h₃:=hw.small
 unfold gxx gjk
 dsimp only
 have h₄:A.Q R W=84164+114*(R:ℤ)+979*(W:ℤ)-A.δ:=rfl
 split_ifs<;>omega
end gjB
namespace gxq
open gxo
variable(G:gxq)(Gr:gxo)(V:giA)(A:gjB)
def gxu:Prop:=
 0<V.b0∧0<V.u0∧G.shift V V.b0 V.u0≤0 ∧
  (G.ap9<0→Gr.h=1)∧(0<G.ap9→Gr.k=2)
instance:Decidable (G.gxu Gr V):=by unfold gxu;infer_instance
def gxz(B U:ℕ):ℤ:=
 (G.s:ℤ)*B+G.t*U+Gr.k*G.shift V B U+G.ap9+G.net A-G.d*A.gxx B U
def amB(B U:ℕ):Prop:=
 (dLX 144500 63000 (B+A.r) (U+A.w) 0 0 0:ℤ) +
   giF*G.gxz Gr V A B U≤gjs
variable{G Gr V A}{α:Type l}{I H S:Finset α}{b u:α→ℕ}{m:α→ℚ}
 {B U R W:ℕ}{F:ℚ}{wide:Bool}{s q p:gwS}
theorem a4T(G:gxq)(h:gx3 I H S b u m Gr.k B U R W A F):
  F+G.d*(A.gxx B U:ℚ)*giF≤(G.net A:ℚ)*giF+
    G.d*((∑i∈I,m i)+(∑i∈H,m i)+∑i∈S,m i):=by
 obtain⟨M,e,hw,hf,hm⟩:=h.front
 have hn:=A.gx8 hw h.hB h.hU
 have hn':=mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℚ) |>.mpr hn) (Nat.cast_nonneg giF)
 push_cast at hn' hm
 have h₁:(A.gxx B U:ℚ)*giF+e ≤
   (∑i∈I,m i)+(∑i∈H,m i)+∑i∈S,m i:=by linarith only[hn',hw.first,hm]
 linarith only[G.aDc hw hf,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) G.d)]
theorem gx7(hg:G.gxu Gr V)(h:gx3 I H S b u m Gr.k B U R W A F)
  (hz:Gr.gx5 A)(hv:V.has B U):
  (I.card:ℤ)*G.shift V B U≤Gr.k*G.shift V B U∧(H.card:ℤ)*G.ap9≤G.ap9:=by
 have hd:G.shift V B U≤0:=by
  refine le_trans ?_ hg.2.2.1
  unfold shift
  have h₁:=hv.1
  have h₂:=hv.2.2.1
  gcongr
 refine⟨mul_le_mul_of_nonpos_right (by exact_mod_cast h.many) hd,?_⟩
 rcases lt_trichotomy G.ap9 0 with ha|ha|ha
 · obtain⟨M,e,hw,_⟩:=h.front
   have he:=card_pos.mpr (hw.gate (hz.2.2.1 (hg.2.2.2.1 ha)))
   simpa only[one_mul] using mul_le_mul_of_nonpos_right (show(1:ℤ)≤H.card by omega) ha.le
 · simp[ha]
 · have ht:=hg.2.2.2.2 ha
   have hs:=h.size
   simpa only[one_mul] using mul_le_mul_of_nonneg_right (show(H.card:ℤ)≤1 by omega) ha.le
theorem balance(hg:G.gxu Gr V)(h:gx3 I H S b u m Gr.k B U R W A F)
  (hz:Gr.gx5 A)(hv:V.has B U)
  (h₆:G.amB Gr V A B U)
  (hp:∀i∈I,G.fCz (G.main V) wide (b i) (u i) B U R W (m i))
  (hq:∀i∈H,G.fCz G.high wide (b i) (u i) B U R W (m i))
  (hr:∀i∈S,G.fCz G.low wide (b i) (u i) B U R W (m i)):
  gx9 wide I H S b u m B U R W F:=by
 obtain⟨μ,hμ,h₁⟩:=grouped hp rfl rfl
 obtain⟨η,hη,h₂⟩:=grouped hq rfl rfl
 obtain⟨ν,hν,h₃⟩:=grouped hr rfl rfl
 refine⟨μ,η,ν,?_,h₁,h₂,h₃⟩
 have h₇:=G.a4T h
 obtain⟨h₈,h₉⟩:=gx7 hg h hz hv
 obtain⟨_,_,hh,_⟩:=h.front
 have hs:=Nat.add_le_add_left hh.small B
 have ht:=Nat.add_le_add_left hh.few U
 have ho:dLX 144500 63000 (B+R) (U+W) 0 0 0 ≤
   dLX 144500 63000 (B+A.r) (U+A.w) 0 0 0:=by
  have hB:=Nat.add_pos_left (hg.1.trans_le hv.1) A.r
  have hU:=Nat.add_pos_left (hg.2.1.trans_le hv.2.2.1) A.w
  rw[gj4 (hB.trans_le hs) (hU.trans_le ht),gj4 hB hU]
  exact gw3 _ _ _ _ _ _ hs ht
 have hb:=Nat.cast_le (α:=ℚ) |>.mpr ho
 have hl:=mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℚ) |>.mpr h₈) (Nat.cast_nonneg giF)
 have hh':=mul_le_mul_of_nonneg_left (Int.cast_le (R:=ℚ) |>.mpr h₉) (Nat.cast_nonneg giF)
 unfold amB gxz shift at h₆
 have ht':=Int.cast_le (R:=ℚ) |>.mpr h₆
 have he:=congrArg (fun n:ℕ=>(giF:ℚ)*G.s*n) h.width
 have hf:=congrArg (fun n:ℕ=>(giF:ℚ)*G.t*n) h.weight
 dsimp only[main,high,low,shift] at hμ hη hν hl
 push_cast at hμ hη hν hb hl hh' ht' he hf
 linarith only[hμ,hη,hν,hb,hl,hh',ht',he,hf,h₇]
theorem charge{A:gjB}{q p:gwS}
  (hz:Gr.gx5 A)(hg:G.gxu Gr V)
  (h₀:∀B U,V.has B U→B+A.r≤335→U+A.w≤145→G.amB Gr V A B U)
  (h₁:G.test Gr V (Gr.region V 0) 0 s=true)
  (h₂:G.test Gr V (Gr.region V 1) 1 q=true)
  (h₃:G.test Gr V (Gr.region V 2) 2 p=true):gx4.{l} Gr.k A V:=by
 intro α I H S b u m B U R W F h hv wide
 obtain⟨_,_,hw,_⟩:=h.front
 have hr:=hz.2.2.2.1.trans hw.small
 have hu:=hz.2.2.2.2.trans hw.few
 have hd:=h₀ B U hv ((Nat.add_le_add_left hw.small _).trans h.hB) ((Nat.add_le_add_left hw.few _).trans h.hU)
 refine balance hg h hz hv hd ?_ ?_ ?_
 · intro i hi
   have hf:=h.selection hz hi
   have ha:Gr.gx6 0 (b i) (u i) B U (m i):=hf
   refine test.sound h₁ ha ?_ hv hg.1 hr hu wide
   have:=hf.item.aaS
   have:=hf.item.us
   have:=hf.width
   have:=hf.weight
   have:=hv.2.1
   have:=hv.2.2.2
   simp only[region,if_true,giA.has]
   omega
 · intro i hi
   obtain⟨ha,hb,hc,hd,he⟩:=h.high i hi
   have hh:Gr.gx6 2 (b i) (u i) B U (m i):=by
    simp only[gx6,show ¬(2:ℕ)=0 by decide,show ¬(2:ℕ)=1 by decide,if_false]
    exact⟨ha,hd,he⟩
   refine test.sound h₃ hh ?_ hv hg.1 hr hu wide
   have:=ha.ux
   have:=ha.extent.2.2.2
   norm_num[region,giA.has,gwW] at this ⊢
   omega
 · intro i hi
   have ha:=h.extra i hi
   have hh:Gr.gx6 1 (b i) (u i) B U (m i):=by
    simp only[gx6,show ¬(1:ℕ)=0 by decide,if_false,if_true]
    exact ha
   exact test.sound h₂ hh ha.1.extent hv hg.1 hr hu wide
end gxq
end aaa.aeP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
universe l
namespace gxq
variable(G:gxq)(Gr:gxo)(V:giA)(A:gjB)
def gxv(a:ℤ)(x y:ℕ):=a*(if 0≤a then (y:ℤ) else x)
def bm1(E:giA)(s t:ℕ)(offset:ℤ):ℤ:=
 let a:=(G.s:ℤ)-Gr.k*G.gx-G.d*s
 let b:=(G.t:ℤ)-Gr.k*G.gy-G.d*t
 gxv a E.b0 E.b1+gxv b E.u0 E.u1 +
  Gr.k*G.shift V 0 0+G.ap9+G.net A-G.d*offset
def gxs(E:giA):ℤ:=
 let v:=min (G.bm1 Gr V A E 114 979 (A.δ+if 36≤E.b0+A.r then 630 else 0))
  (G.bm1 Gr V A E 20 1400 A.η)
 if 36≤E.b0+A.r then min v (G.bm1 Gr V A E 3051 0 A.β) else v
def cell(E:giA):Prop:=
  (dLX 144500 63000 (E.b0+A.r) (E.u0+A.w) 0 0 0:ℤ) +
   giF*G.gxs Gr V A E≤gjs
instance (E:giA):Decidable (G.cell Gr V A E):=by unfold cell;infer_instance
def gxA(E:giA):=decide (E.b1-E.b0<3*(E.u1-E.u0))
def gxB(G:gxq)(Gr:gxo)(V:giA)(A:gjB):ℕ→ giA→Bool
 | 0,E=>decide (G.cell Gr V A E)
 | n+1,E=>
   decide (G.cell Gr V A E) ||
   (G.gxB Gr V A n (E.giS (gxA E) false) &&
    G.gxB Gr V A n (E.giS (gxA E) true))
def gxr(V:giA)(A:gjB):giA:=
  ⟨V.b0,V.u0,min V.b1 (335-A.r),min V.u1 (145-A.w)⟩
def gxt:Bool:=
 decide (335<V.b0+A.r∨145<V.u0+A.w) || G.gxB Gr V A 20 (gxr V A)
variable{G Gr V A}{E:giA}{B U n:ℕ}
theorem gxw(a:ℤ){x y t:ℕ}(hx:x≤t)(hy:t≤y):
  a*t≤gxv a x y:=by
 unfold gxv
 split
 · exact mul_le_mul_of_nonneg_left (by omega) (by omega)
 exact mul_le_mul_of_nonpos_left (by omega) (by omega)
theorem gxy(G:gxq)(Gr:gxo)(V:giA)(A:gjB)
  (h:E.has B U)(s t:ℕ)(q:ℤ)(hq:q+(s:ℤ)*B+(t:ℤ)*U≤A.gxx B U):
  G.gxz Gr V A B U≤G.bm1 Gr V A E s t q:=by
 obtain⟨hx,hx',hy,hy'⟩:=h
 unfold gxz bm1 shift
 dsimp only
 have h₁:=gxw ((G.s:ℤ)-Gr.k*G.gx-G.d*s) hx hx'
 have h₂:=gxw ((G.t:ℤ)-Gr.k*G.gy-G.d*t) hy hy'
 have h₃:=mul_le_mul_of_nonneg_left hq (Int.ofNat_nonneg G.d)
 simp only[Nat.cast_zero]
 linarith only[h₁,h₂,h₃]
theorem aa4(G:gxq)(Gr:gxo)(V:giA)(A:gjB)
  (h:E.has B U):G.gxz Gr V A B U≤G.gxs Gr V A E:=by
 have hx:=h.1
 have hp:=G.gxy Gr V A h
 have h₁:=hp 114 979 (A.δ+if 36≤E.b0+A.r then 630 else 0)
  (by unfold gjB.gxx;dsimp only;split_ifs<;>omega)
 have h₂:=hp 20 1400 A.η (by unfold gjB.gxx;dsimp only;split_ifs<;>omega)
 unfold gxs
 dsimp only
 split
 · rename_i hq
   rw[if_pos hq] at h₁
   refine le_min (le_min h₁ h₂) (hp 3051 0 _ ?_)
   unfold gjB.gxx
   dsimp only
   split_ifs<;>omega
 rename_i hq
 rw[if_neg hq] at h₁
 exact le_min h₁ h₂
theorem cell.sound(h:G.cell Gr V A E)(he:E.has B U)
  (hx:0<E.b0)(hy:0<E.u0):G.amB Gr V A B U:=by
 have hb:=Nat.add_le_add_right he.1 A.r
 have hu:=Nat.add_le_add_right he.2.2.1 A.w
 have hp:=Nat.add_pos_left hx A.r
 have hq:=Nat.add_pos_left hy A.w
 have ho:dLX 144500 63000 (B+A.r) (U+A.w) 0 0 0 ≤
   dLX 144500 63000 (E.b0+A.r) (E.u0+A.w) 0 0 0:=by
  rw[gj4 (hp.trans_le hb) (hq.trans_le hu),gj4 hp hq]
  exact gw3 _ _ _ _ _ _ hb hu
 exact le_trans (add_le_add (Int.ofNat_le.mpr ho)
  (mul_le_mul_of_nonneg_left (G.aa4 Gr V A he) (by positivity))) h
theorem forward{i d:Bool}(he:E.has B U)(hx:0<E.b0)(hy:0<E.u0):
  0<(E.giS i d).b0∧0<(E.giS i d).u0:=by
 cases i<;>cases d<;>simp[giA.giS,hx,hy]
theorem gxB.sound(h:G.gxB Gr V A n E=true)(he:E.has B U)
  (hx:0<E.b0)(hy:0<E.u0):G.amB Gr V A B U:=by
 induction n generalizing E with
 | zero=>
  exact cell.sound (of_decide_eq_true h) he hx hy
 | succ n ih=>
  simp only[gxB,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h|⟨l,r⟩
  · exact h.sound he hx hy
  rcases he.giS (gxA E) with hs|hs
  · exact ih l hs (forward he hx hy).1 (forward he hx hy).2
  exact ih r hs (forward he hx hy).1 (forward he hx hy).2
theorem gxt.sound(h:G.gxt Gr V A=true)(hg:G.gxu Gr V)
  (he:V.has B U)(hb:B+A.r≤335)(hu:U+A.w≤145):
  G.amB Gr V A B U:=by
 simp only[gxt,Bool.or_eq_true,decide_eq_true_eq] at h
 obtain⟨h₀,h₁,h₂,h₃⟩:=he
 rcases h with h|h
 · omega
 apply gxB.sound h _ hg.1 hg.2.1
 dsimp only[gxr,giA.has]
 omega
end gxq
namespace gxp
variable{Gr:gxo}{L:List gjB}{V:giA}
def ceX(Gr:gxo)(L:List gjB)(V:giA)(G:gxq)
  (s q p:gwS):=
 decide (G.gxu Gr V) && (L.all (G.gxt Gr V)) &&
 G.test Gr V (Gr.region V 0) 0 s &&
 G.test Gr V (Gr.region V 1) 1 q &&
 G.test Gr V (Gr.region V 2) 2 p
theorem gjz(G:gxq)(s q p:gwS)
  (hg:ceX Gr L (Gr.gxC V) G s q p=true):gxp.{l} Gr L V:=by
 intro A ha hz α I H S b u m B U R W F h hv
 simp only[ceX,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hg
 obtain⟨⟨⟨⟨hc,hf⟩,hm⟩,hs⟩,hh⟩:=hg
 refine gxq.charge hz hc ?_ hm hs hh h (h.gxC hz hv)
 intro B U hv
 exact gxq.gxt.sound (hf A ha) hc hv
end gxp
end aaa.aeP
end
end
