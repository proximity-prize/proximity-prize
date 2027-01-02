import ProximityPrize.SubmissionLower.FieldPairs18
import ProximityPrize.SubmissionLower.EnhanceForce
import ProximityPrize.SubmissionLower.SkyPackedRows
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 36000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
namespace baw.avW.baD
def aEO:Fin 2→ℕ:= ![3119999,276799]
end baw.avW.baD
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
section
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
section
abbrev vn2:=fy4 fzd (Generic 2) (adu fy2 baw.avW.baD.aEO)
abbrev vn6:=fy4 fyS (Generic 1) (adu fy3 baw.avW.baD.aEO)
abbrev vn8:=fy4 fyS (Generic 1) (adu fAD baw.avW.baD.aEO)
theorem vob : vn6 = fyZ (Generic 1) (dIt fza Ω) («Y» * T^276800) := by
 have he : «Y» * T^276800 = ba8 slots Ω 88024 28896 ![0,276800] := by
  rw[pw2,pow_zero,mul_one]
 rw[he,fyx.hHY]
 change ba8 fyS (Generic 1) 88024 28896 _=_
 congr 1;funext i;fin_cases i;rfl
theorem vog : vn8 = fyZ (Generic 1) (dIt fAI Ω) («Y» * S^3120000) := by
 have he : «Y» * S^3120000 = ba8 slots Ω 88024 28896 ![3120000,0] := by
  rw[pw2,pow_zero,mul_one]
 rw[he,fAC.hHY]
 change ba8 fyS (Generic 1) 88024 28896 _=_
 congr 1;funext i;fin_cases i;rfl
theorem vn9 : vn2 = fyZ (Generic 2) (dIt slots Ω) «Y» := by
 rw [«Y»,fyw.hHY]
 change ba8 fzd (Generic 2) 88024 28896 _=_
 congr 1;funext i;exact Fin.elim0 i
theorem rQS(hp:Parent P axis):
  deg (P.map (dIt slots Ω)) vn2=88024*a7k P:=by
 have hd:=hE9 slots hp.prime (hFg hp.dGM)
 rw[hp.size,Fintype.card_fin] at hd
 have he:dim (P.map (dIt slots Ω))=1:=by omega
 rw[deg,he,vn9,a7k,uql hp.prime hp.size hp.dGM hDM,
  List.replicate_succ,List.replicate_zero]
 ring
structure Projection where
 e:(Fin 4 ⊕ Fin 1) ≃ Fin 5
 o:(Fin 1 ⊕ Fin 1) ≃ Fin 2
 h:Aligned slots fyS e o
 u:System
 v:System
 m:ℕ
 pos:0< m
 lim:adu o baw.avW.baD.aEO 0+1=m
 gu:amg u
 gv:amg v
 frame:fy4 fyS (Generic 1) (adu o baw.avW.baD.aEO) =
  fyZ (Generic 1) (dIt e Ω) («Y» * v^m)
 ind:∀{J},J.IsPrime→lWr J= ⊥ → independent e J
 line:∀{J},Line J→independent e J
 proj:∀{J L},J.IsPrime→independent e J→hEW L→dim J≤1+L.length →
  mixed J (u::L)=mixed (J.map (dIt e Ω)) (L.map (fyZ (Generic 1) (dIt e Ω)))
 drop:∀{J},J.IsPrime→dim J=3→lWr J= ⊥ → mixed J [v,u,v]=0
 both : ∀ {J}, dim J = 3 → mixed J [«Y»,u,v] = mixed J [«Y»,S,T]
 pair:∀{J},dim J=2→mixed J [u,v]=mixed J [S,T]
def hHf:Projection where
 e:=fza
 o:=fy3
 h:=fyx
 u:=S
 v:=T
 m:=276800
 pos:=by decide
 lim:=rfl
 gu:=geD
 gv:=hGD
 frame:=vob
 ind:=fun hp hi=>rSQ hp (geO hi)
 line:=fun hp=>rSQ hp.prime hp.seed
 proj:=rTp rTd
 drop:=rTw
 both:=fun _=>rfl
 pair:=fun _=>rfl
def idy:Projection where
 e:=fAI
 o:=fAD
 h:=fAC
 u:=T
 v:=S
 m:=3120000
 pos:=by decide
 lim:=rfl
 gu:=hGD
 gv:=geD
 frame:=vog
 ind:=fun hp hi=>rY1 hp (srz hi)
 line:=fun hp=>rY1 hp.prime hp.other
 proj:=rTp uhu
 drop:=by
  intro J hp hd hi
  rw[ptn (I:=J) ((hDS hGD geD).cons geD) hd.le
   ((List.Perm.swap S T []).cons S),srA hp hd hi]
 both:=fun hd=>ptn ((hDS hGD geD).cons hDM) hd.le
  ((List.Perm.swap S T []).cons «Y»)
 pair:=fun hd=>ptn (hDS hGD geD) hd.le (List.Perm.swap S T [])
end
section
namespace Projection
variable(p:Projection)
abbrev π:=dIt p.e Ω
abbrev image(P:Ideal R):=P.map p.π
abbrev D:=fy4 fyS (Generic 1) (adu p.o baw.avW.baD.aEO)
abbrev jet := fyZ (Generic 1) p.π «Y»
def β:ℚ:=p.m/88024
def I (P : Ideal R) := mixed P [«Y»,«Y»,p.u] / 88024^2
def H(P:Ideal R):=a7k P/2+p.I P/(4*p.β)
def hHi (P : Ideal R) := mixed P [«Y»,p.u] / 88024
def count(P:Ideal R):=mixed P [p.u]
def W:ℕ:=fzb 4 (adu p.o baw.avW.baD.aEO)
theorem β_pos:0<p.β:=div_pos (Nat.cast_pos.mpr p.pos) (by norm_num)
theorem rRR:(p.W:ℚ)=4*p.β*Dual.V*88024^4:=by
 rw[W,fzb,Fin.prod_univ_one,p.lim,β,Dual.V]
 norm_num[Nat.factorial]
 ring
theorem dimension(hp:P.IsPrime)(hi:independent p.e P):
  dim (p.image P)+1=dim P:=by
 rw[hE9 p.e hp hi,Fintype.card_fin,Nat.add_comm]
theorem center(hp:P.IsPrime)(hi:independent p.e P):
  (p.image P).comap p.π=P:=(hFc p.e hp hi).2
theorem prime(hp:P.IsPrime)(hi:independent p.e P):
  (p.image P).IsPrime:=(hFc p.e hp hi).1
theorem utp(hp:Parent P axis):
  deg (p.image P) p.D=88024^2*(p.I P+2*p.β*a7k P):=by
 have hi:=p.ind hp.prime hp.dGM
 have hd:=p.dimension hp.prime hi
 rw[hp.size] at hd
 have he:dim (p.image P)=2:=by omega
 have hf:=hDM.mul (p.gv.pow p.m)
 have hh:=p.proj hp.prime hi (hDS hf hf) hp.size.le
 rw[deg,he]
 simp only[D,p.frame,List.replicate_succ,List.replicate_zero]
 simp only[List.map_cons,List.map_nil] at hh
 rw[show p.image P=P.map (dIt p.e Ω) from rfl,←hh,pth p.gu hDM p.gv hp.size,
  p.drop hp.prime hp.size hp.dGM,p.both hp.size,a7k,I,β]
 ring
theorem utn(hp:Parent P axis):
  deg (p.image P) p.D=88024^2*(4*p.β*p.H P):=by
 rw[p.utp hp,H]
 have:=p.β_pos
 field_simp
 ring
theorem utl(hp:Parent P axis):
  mixed (p.image P) [p.D,p.jet]=88024^2*(p.I P+p.β*a7k P):=by
 have hi:=p.ind hp.prime hp.dGM
 have hf:=hDM.mul (p.gv.pow p.m)
 have hh:=p.proj hp.prime hi (hDS hf hDM) hp.size.le
 simp only[List.map_cons,List.map_nil] at hh
 rw[D,p.frame]
 exact hh.symm.trans (by rw[utm p.gu hDM p.gv hp.size,p.both hp.size,a7k,I,β];ring)
theorem utq(hp:hEX P):
  deg (p.image P) p.D=88024*(p.hHi P+p.β*hFx P):=by
 have hi:=p.ind hp.prime hp.dGM
 have hd:=p.dimension hp.prime hi
 rw[hp.size] at hd
 have he:dim (p.image P)=1:=by omega
 have hf:=hDM.mul (p.gv.pow p.m)
 have hh := p.proj hp.prime hi (L:=[«Y» * p.v^p.m]) (by simpa [hEW] using hf) hp.size.le
 rw[deg,he,D,p.frame,List.replicate_succ,List.replicate_zero]
 exact hh.symm.trans (by rw[srD p.gu hDM p.gv hp.size,p.pair hp.size,hHi,hFx,β];ring)
theorem utT(hp:hEX P):deg (p.image P) p.jet=88024*p.hHi P:=by
 have hi:=p.ind hp.prime hp.dGM
 have hd:=p.dimension hp.prime hi
 rw[hp.size] at hd
 have he:dim (p.image P)=1:=by omega
 have hh := p.proj hp.prime hi (L:=[«Y»]) (by simpa [hEW] using hDM) hp.size.le
 rw[deg,he,List.replicate_succ,List.replicate_zero]
 exact hh.symm.trans (by rw[ptn (I:=P) (hDS p.gu hDM) hp.size.le
  (List.Perm.swap «Y» p.u []),hHi];ring)
theorem uto(hp:Line P):deg (p.image P) p.D=p.count P:=by
 have hd:=p.dimension hp.prime (p.line hp)
 rw[hp.size] at hd
 rw[deg,show dim (p.image P)=0 by omega,List.replicate_zero]
 exact(p.proj hp.prime (p.line hp) (L:=[]) (by simp[hEW]) hp.size.le).symm
end Projection
end
section
theorem voc:(fzb 3 (adu fy2 baw.avW.baD.aEO):ℚ)=Dual.V*88024^3:=by
 norm_num[fzb,Dual.V,Nat.factorial]
theorem voa(hs:kCp G C E)(hp:Parent P axis):
  akY axis E*a7k P/(E*Dual.V)*(fzb 3 (adu fy2 baw.avW.baD.aEO):ℚ) /
   (baw.avW.factor C)^2*rqh axis G C=deg (P.map (dIt slots Ω)) vn2:=by
 rw[hs.norm,voc,rQS hp,Dual.V]
 ring
namespace Projection
variable(p:Projection)
def uvl(E:ℚ)(P:Ideal R):=(p.hHi P+p.β*hFx P)/(4*p.β*Dual.V*E)
def uvb(E:ℚ)(P:Ideal R):=p.count P/(4*p.β*Dual.V*E^2)
def a9j(E:ℚ)(axis:Bool)(P:Ideal R):=akY axis E*p.H P
theorem hF7(he:0<E)(hp:Parent P axis):0≤p.a9j E axis P:=by
 have hI:0≤p.I P:=div_nonneg
  (gdM ((hDS hDM p.gu).cons hDM) hp.size.le) (by norm_num)
 exact mul_nonneg (mult_pos he axis).le (add_nonneg (div_nonneg (hDI hp) (by norm_num))
  (div_nonneg hI (mul_pos (by norm_num) p.β_pos).le))
theorem hFW(hp:hEX P):0≤p.hHi P:=
 div_nonneg (gdM (hDS hDM p.gu) hp.size.le) (by norm_num)
theorem uvm(he:0<E)(hp:hEX P):0≤p.uvl E P:=by
 have hn:0≤hFx P:=gdM swZ hp.size.le
 have:=p.β_pos
 have:=Dual.hHe
 exact div_nonneg (add_nonneg (p.hFW hp) (mul_nonneg p.β_pos.le hn)) (by positivity)
theorem uvc(he:0<E)(hp:Line P):0≤p.uvb E P:=by
 have:=p.β_pos
 have:=Dual.hHe
 exact div_nonneg (gdM (l:=[p.u]) (by simpa[hEW] using p.gu) hp.size.le) (by positivity)
theorem rRZ(hs:kCp G C E)(hp:Parent P axis):
  p.a9j E axis P/(E*Dual.V)*p.W/(baw.avW.factor C)^2*rqh axis G C =
   deg (p.image P) p.D:=by
 rw[a9j,hs.norm,p.rRR,p.utn hp,Dual.V]
 ring
theorem uvo(hs:kCp G C E)(hp:hEX P):
  p.uvl E P*p.W/(baw.avW.factor C)^3*(C*C*G:ℕ)=deg (p.image P) p.D:=by
 rw[uvl,p.rRR,p.utq hp,baw.avW.factor]
 push_cast
 rw[hs.ratio]
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have:=hs.aaS
 have:=p.β_pos
 have:=Dual.hHe
 field_simp
theorem mfh(hs:kCp G C E)(hp:Line P):
  p.uvb E P*p.W/(baw.avW.factor C)^4*(C*C*G^2:ℕ)=deg (p.image P) p.D:=by
 rw[uvb,p.rRR,p.uto hp,baw.avW.factor]
 push_cast
 rw[hs.ratio]
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have:=hs.aaS
 have:=p.β_pos
 have:=Dual.hHe
 field_simp
end Projection
end
section
namespace Projection
variable(p:Projection){M:Ideal (MvPolynomial (Fin 4) (Generic 1))}
theorem direct:Restriction p.π:=restricted p.e Ω
theorem rSB(h:Child P k):independent p.e P:=
 h.elim (fun hl=>p.line hl.2) (fun hs=>p.ind hs.2.prime hs.2.dGM)
theorem shift(hm:M.IsPrime):dim (M.comap p.π)=dim M+1:=by
 have h:=uhB (tTS Ω (Fin 1)) (tTA p.e Ω)
  (fun i=>⟨p.e (.inl i),tTz p.e Ω i⟩) hm (uhz Ω (Fin 1))
 rw[Fintype.card_fin,Nat.add_comm] at h
 exact h
theorem compare(hp:P.IsPrime)(hi:independent p.e P)(hj:J.IsPrime)
  (hj':independent p.e J)(h:p.image P≤p.image J):P≤J:=by
 have he:=Ideal.comap_mono (f:=p.π) h
 rwa[p.center hp hi,p.center hj hj'] at he
theorem rY2(hp:P.IsPrime)(hi:independent p.e P)(h:M<p.image P):
  M.comap p.π<P:=by
 conv_rhs=>rw[←p.center hp hi]
 exact lt_of_le_not_ge (Ideal.comap_mono h.le) (fun he=>h.not_ge (p.direct.ut0 he))
theorem rRW(hp:P.IsPrime)(hi:independent p.e P):
  height N p.π (unitC C) (p.image P)=age N C P:=by
 rw[height,p.center hp hi];rfl
theorem uu6(hp:Parent P axis)(ht:lGN N C P z s x)
  (a:ℚ)(hm:M.IsPrime)(h:M<p.image P)(hd:dim M<4):
  usZ a z s (dim M)≤height N p.π (unitC C) M:=by
 have hl:=p.rY2 hp.prime (p.ind hp.prime hp.dGM) h
 have hh:=hHz (hm.comap p.π) hl hp.prime.ne_top
 rw[hp.size,p.shift hm] at hh
 have he:dim M=3:=by omega
 rw[he]
 exact ht.2 _ (hm.comap _) hl (by rw[p.shift hm,he])
theorem uu5(hp:Child P k)(ht:hHr N C P k z s b r)
  (a:ℚ)(hm:M.IsPrime)(h:M<p.image P)(hd:dim M<4):
  kCu a z s r (dim M)≤height N p.π (unitC C) M:=by
 have hl:=p.rY2 hp.prime (p.rSB hp) h
 have hh:=hHz (hm.comap p.π) hl hp.prime.ne_top
 rw[hp.size,p.shift hm] at hh
 have h₀:1≤dim M:=by omega
 interval_cases he:dim M
 · exact ht.2.2.2 _ (hm.comap _) hl (by rw[p.shift hm,he])
 · exact ht.2.2.1 _ (hm.comap _) hl (by rw[p.shift hm,he])
 · exact ht.2.1 _ (hm.comap _) hl (by rw[p.shift hm,he])
end Projection
end
section
namespace Projection
variable(p:Projection)
def cost(E:ℚ)(P:Ideal R)(k:ℕ):=if k=0 then p.uvb E P else p.uvl E P
def uvh(G C k:ℕ):=C*C*G^(2-k)
theorem uvg(q:bbV N G C)(hp:Parent P axis):
  ∃Q:pud N p.π (p.image P) 4 (rqh axis G C),rYO Q 1:=by
 have hi:=p.ind hp.prime hp.dGM
 apply q.parent p.direct (p.prime hp.prime hi) _ _ rfl
 · rw[p.center hp.prime hi];exact hp
 · rw[p.center hp.prime hi];exact p.dimension hp.prime hi
theorem rRU(q:bbV N G C)(hp:Child P k):
  ∃Q:pud N p.π (p.image P) 4 (uvh G C k),rYO Q 1:=by
 have hi:=p.rSB hp
 have hc:=p.center hp.prime hi
 have h:=q.two p.direct (p.prime hp.prime hi) (by rw[hc];exact hp.asH)
  (by rw[hc,hp.size];have:=hp.small;omega)
  (r:=1) (by rw[hc];exact p.dimension hp.prime hi) (n:=4) rfl
 rw[hc,hp.size,show 3-(k+1)=2-k by omega] at h
 exact h
theorem uu2(hs:0<E)(hp:Child P k):0≤p.cost E P k:=by
 rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
 · exact p.uvc hs h
 · exact p.uvm hs h
theorem rRY(hs:kCp G C E)(hp:Child P k):
  p.cost E P k*p.W/(unitC C)^(4-k)*uvh G C k=deg (p.image P) p.D:=by
 rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
 · exact p.mfh hs h
 · rw[uvh,show 2-1=1 by decide,pow_one]
   exact p.uvo hs h
theorem uvi(q:bbV N G C)(hs:kCp G C E)(hp:Parent P axis)
  (ht:lGN N C P z s x)(a:ℚ):
  boa N p.π p.D (unitC C) p.W 4 (p.image P) x (p.a9j E axis P/(E*Dual.V)) 2
   (usZ a z s):=by
 have hi:=p.ind hp.prime hp.dGM
 obtain⟨Q,hQ⟩:=p.uvg q hp
 exact⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),
  div_nonneg (p.hF7 hs.aaS hp) (mul_pos hs.aaS Dual.hHe).le,
  ⟨_,⟨Q⟩,(p.rRZ hs hp).le⟩,
  (p.rRW hp.prime hi).le.trans ht.1,fun _=>p.uu6 hp ht a⟩
theorem kCL(q:bbV N G C)(hs:kCp G C E)(hp:Child P k)
  (ht:hHr N C P k z s b r)(a:ℚ):
  boa N p.π p.D (unitC C) p.W 4 (p.image P) (kCr z b k) (p.cost E P k) k
   (kCu a z s r):=by
 have hi:=p.rSB hp
 obtain⟨Q,hQ⟩:=p.rRU q hp
 exact⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),p.uu2 hs.aaS hp,
  ⟨_,⟨Q⟩,(p.rRY hs hp).le⟩,
  (p.rRW hp.prime hi).le.trans ht.1,fun _=>p.uu5 hp ht a⟩
theorem rRX(q:bbV N G C)(hp:Parent P axis)(hj:Child J k)(h:P≤J)
  {Q:pud N p.π (p.image J) 4 l}(hq:rYO Q 1):
  (rqh axis G C:ℚ)≤Q.T.mass 2 (p.image P):=by
 have hi:=p.ind hp.prime hp.dGM
 have hc:=p.center hp.prime hi
 have hd:=Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size)
 change dim (p.image P)=2 at hd
 have hr:=hq (p.image P) (p.prime hp.prime hi) (Ideal.map_mono h)
  (by rw[hc,hd,hp.size]) (by omega)
 rw[hc,hd] at hr
 exact hr _ (q.floor hp)
end Projection
end
section
def hEZ:Lens (Fin 3) (Fin 0) (Fin 2) where
 e:=slots
 u:=fzd
 lim:=adu fy2 baw.avW.baD.aEO
 n:=1
 card:=Fintype.card_fin _
 add:=by simp
 coeff:=1
 positive:=zero_lt_one
 h4x:=intrinsic
 agx:=fyw.uu8 _
 rel:=by intro F;rw[one_mul]
 dvd:=igE
 primary:=fun hp=>hFg hp.dGM
 aav:=fun E axis P=>akY axis E*a7k P
 nn:=fun he hp=>mul_nonneg (mult_pos he _).le (hDI hp)
 degree:=voa
def Projection.rate(p:Projection)(F:R):=3/4*intrinsic F +
 (wt (fsT slots (p.o (.inl 0))) F:ℚ)*88024/(4*((adu p.o baw.avW.baD.aEO 0:ℚ)+1))
def Projection.lens(p:Projection):Lens (Fin 4) (Fin 1) (Fin 1) where
 e:=p.e
 u:=fyS
 lim:=adu p.o baw.avW.baD.aEO
 n:=2
 card:=Fintype.card_fin _
 add:=by simp
 coeff:=3/4
 positive:=by norm_num
 h4x:=p.rate
 agx:=p.h.uve _
 rel:=by intro F;unfold rate;exact le_add_of_nonneg_right (by positivity)
 dvd:=by
  intro F H hd hn
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (igE hd hn) (by norm_num)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (uvp (fy8 slots _) hd hn)) (by norm_num)
 primary:=fun hp=>p.ind hp.prime hp.dGM
 aav:=p.a9j
 nn:=p.hF7
 degree:=p.rRZ
end
section
namespace Projection
variable(p:Projection)
variable{ι:Type}{U₀:Finset ι}{M:ι→Ideal R}
variable{f:ι→Bool}{t:ι→ℚ}{d₀:ι→ℕ}
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
def cfa(E b r:ℚ)(P:Ideal R)(k:ℕ):=share b k r (p.cost E P k)
theorem hFR(hs:0<E)(hb:0≤b)(hr:0≤r)(hp:Child P k):
  0≤p.cfa E b r P k:=by
 have:=p.uu2 hs hp
 unfold cfa share
 split<;>positivity
theorem kBy(q:bbV N G C)(hs:kCp G C E)(hz:0≤z)(hs':0<s)
  (hF:Focus N p.π fyS (adu p.o baw.avW.baD.aEO) (unitC C) 4 rows)
  (hn:Set.InjOn M U₀)(hp:∀i∈U₀,Parent (M i) (f i))
  (ht:∀i∈U₀,lGN N C (M i) z s (t i))(hl:∀i∈U₀,z≤t i):
  kBq rows z s (E*Dual.V) U₀ (fun i=>p.a9j E (f i) (M i)) t:=by
 refine hF.kBy (L:=fun i=>p.image (M i)) hs' hz (mul_pos hs.aaS Dual.hHe) ?_
  (fun i hi=>p.uvi q hs (hp i hi) (ht i hi)) hl
 intro i hi j hj h
 have h₁:=hp i hi
 have h₂:=hp j hj
 have h₃:=p.compare h₁.prime (p.ind h₁.prime h₁.dGM) h₂.prime (p.ind h₂.prime h₂.dGM) h
 exact hn hi hj (hJX h₁.prime h₂.prime.ne_top h₃ (by rw[h₁.size,h₂.size]))
theorem kCw(hn:∀i∈U₀, ∀j∈U₀,M i≤M j→i=j)
  (hp:∀i∈U₀,Child (M i) (d₀ i)):
  ∀i∈U₀, ∀j∈U₀,p.image (M i)≤p.image (M j)→i=j:=by
 intro i hi j hj h
 exact hn i hi j hj (p.compare (hp i hi).prime (p.rSB (hp i hi)) (hp j hj).prime
  (p.rSB (hp j hj)) h)
end Projection
end
end
section
open ahk.Dual (val)
open scoped Classical
local notation "unitC" => baw.avW.factor
structure baH(N:Net Ω (Fin 5)) (G C:ℕ) (E:ℚ) {M:ℕ}
  (tab:aeP (val M)):Prop where
 weights:bbV N G C
 scale:kCp G C E
 box:∀j,N.V j≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO
 five:Focus N (AlgHom.id Ω R) slots baw.avW.baD.aEO (unitC C) 5 tab
 base:Focus N (dIt slots Ω) fzd (adu fy2 baw.avW.baD.aEO) (unitC C) 3 tab
 left:Focus N (dIt fza Ω) fyS (adu fy3 baw.avW.baD.aEO) (unitC C) 4 tab
 right:Focus N (dIt fAI Ω) fyS (adu fAD baw.avW.baD.aEO) (unitC C) 4 tab
 raw:∀i<tab.n, ∃j:ℕ,(j:ℚ)/unitC C=tab.level i ∧
  tab.R i≤6*(finrank Ω (N.V j):ℚ)/(92151602049024 * ∏u,((baw.avW.baD.aEO u:ℚ)+1))
end
section
open scoped Classical
section
local instance vn3:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance vn4:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem tTp(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:fyu slots V f)
  (q:fyv fzd (adu fy2 baw.avW.baD.aEO)
   (fyZ (Generic 2) (dIt slots Ω) (auB c V)) 3 r d)
  (p:fyv fyS (adu fy3 baw.avW.baD.aEO)
   (fyZ (Generic 1) (dIt fza Ω) (auB c V)) 4 r e):
  4*ratio e 1-3*ratio d 1=((wt (fsT slots 1) f:ℚ)+1)/276800:=by
 obtain⟨a,ha,ha',haj,hai,_⟩:=fyv.fyR (n:=1) fyw hc hpr hf ht q
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=fyv.fyR (n:=2) fyx hc hpr hf ht p
 have ht₃:=fzh (E:=fzd) (adu fy2 baw.avW.baD.aEO) ha
 have ht₄:=fzi (E:=fyS) (adu fy3 baw.avW.baD.aEO) hb
 have hd:d 0=fzb 3 (adu fy2 baw.avW.baD.aEO):=q.volume
 have he:e 0=fzb 4 (adu fy3 baw.avW.baD.aEO):=p.volume
 have hi:fy3 (.inl 0)=1:=rfl
 have hl:adu fy3 baw.avW.baD.aEO 0=276799:=rfl
 rw[ha',haj,hai,←hd] at ht₃
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold baw.baA.normalized at ht₃ ht₄
 unfold ratio
 push_cast at ht₄
 rw[mul_div_right_comm] at ht₃ ht₄
 linarith only[ht₃,ht₄]
end
section
local instance vn5:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem voh(hc:c≠0)[Module.Finite Ω V]
  (hf:f∈V)(ht:fyu slots V f)
  (hv:V≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO):
  finrank Ω (auB c V)≤3120000*(wt (fsT slots 1) f+1) *
   finrank (Generic 2) (fyZ (Generic 2) (dIt slots Ω) (auB c V)):=by
 have h:=fyw.rank MonomialOrder.lex ht.2
 rw[fy6 hc,fy0,
  fy6 ((map_ne_zero_iff _ (fyV slots Ω)).mpr hc)]
 refine h.trans (Nat.mul_le_mul_right _ ?_)
 rw[Fin.prod_univ_two]
 change (wt (fsT slots 0) f+1)*(wt (fsT slots 1) f+1)≤_
 have hs:wt (fsT slots 0) f≤3119999:=((ba9 slots).mp (hv hf)).2.2 0
 exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)
theorem voi
  (hv:U≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO)
  (hr:r≤6*(finrank Ω U:ℚ)/(92151602049024 * ∏u,((baw.avW.baD.aEO u:ℚ)+1)))
  (q:fyv fzd (adu fy2 baw.avW.baD.aEO)
   (fyZ (Generic 2) (dIt slots Ω) U) 3 r d)
  (p:fyv fyS (adu fy3 baw.avW.baD.aEO)
   (fyZ (Generic 1) (dIt fza Ω) U) 4 r e):
  r≤ min 1 (4*p.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:fyZ (Generic 2) (dIt slots Ω) U= ⊥ := by simp[fyZ,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (fyN (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨c,hc,hdiv,hpr⟩:=fzc hn
 let V:=aqm U c
 have hV:V≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO:=
  fun _ h=>fyM slots hc (hv h)
 have:=(fyC slots Ω 88021 28892 baw.avW.baD.aEO).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(fyT slots (show V≠ ⊥ from fyL hn hdiv)).choose
 have he:auB c V=U:=fy1 U hdiv
 have hw:=tTp (d:=d) (e:=e) (r:=r) hc hpr hf ht
  (by rw[he];exact q) (by rw[he];exact p)
 have hc':=voh hc hf ht hV
 rw[he] at hc'
 have hm:=q.aEI MonomialOrder.lex (fyw.fto hv)
 have ht':wt (fsT slots 1) f≤276799:=((ba9 slots).mp (hV hf)).2.2 1
 have hl:((wt (fsT slots 1) f:ℚ)+1)/276800≤1:=by
  have:(wt (fsT slots 1) f:ℚ)≤276799:=by exact_mod_cast ht'
  linarith
 change r≤ min 1 (4*ratio e 1-3*ratio d 1)*ratio d 3
 rw[hw,min_eq_right hl]
 refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc'
 norm_num[Fin.prod_univ_two,baw.avW.baD.aEO] at hh ⊢
 linarith only[hh]
end
section
open ahk.Dual (val)
open ahk.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{M:ℕ}{tab:aeP (val M)}
local notation "unitC" => baw.avW.factor
theorem baH.cross(ss:baH N G C E tab){i t j:ℕ}{d f:ℕ→ℕ}
  (hi:i<tab.n)(ht:(t:ℚ)/unitC C=tab.level i)
  (hj:(j:ℚ)/unitC C=tab.level i)
  (q:fyv fzd (adu fy2 baw.avW.baD.aEO)
   (fyZ (Generic 2) (dIt slots Ω) (N.V t)) 3 (tab.R i) d)
  (u:fyv fyS (adu fy3 baw.avW.baD.aEO)
   (fyZ (Generic 1) (dIt fza Ω) (N.V j)) 4 (tab.R i) f):
  tab.R i≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 obtain⟨k,hk,hr⟩:=ss.raw i hi
 have hu (a b:ℕ) (he:(a:ℚ)/unitC C=b/unitC C):a=b:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) he
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 have h₁:=hu j t (hj.trans ht.symm)
 have h₂:=hu k t (hk.trans ht.symm)
 subst j k
 exact voi (ss.box t) hr q u
theorem baH.fAJ(ss:baH N G C E tab){i:ℕ}
  (hi:i<tab.n)(hr:0<tab.R i):
  ∃(t:ℕ) (d f:ℕ→ℕ),t≤N.T∧(t:ℚ)/unitC C=tab.level i ∧
   ∃(q:fyv fzd (adu fy2 baw.avW.baD.aEO)
    (fyZ (Generic 2) (dIt slots Ω) (N.V t)) 3 (tab.R i) d)
    (u:fyv fyS (adu fy3 baw.avW.baD.aEO)
    (fyZ (Generic 1) (dIt fza Ω) (N.V t)) 4 (tab.R i) f),
    tab.R i≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 obtain⟨t,d,ht,he,q⟩:=ss.base.axa i hi hr
 obtain⟨j,f,_,hj,u⟩:=ss.left.axa i hi hr
 have hh:j=t:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) (hj.trans he.symm)
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 subst j
 exact⟨t,d,f,ht,he,q,u,ss.cross hi he he q u⟩
end
section
local instance vn7:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem vof(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:fyu slots V f)
  (hv:V≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO)
  (q:fyv fyS (adu fAD baw.avW.baD.aEO)
   (fyZ (Generic 1) (dIt fAI Ω) (auB c V)) 4 r d)
  (p:fyv fyS (adu fy3 baw.avW.baD.aEO)
   (fyZ (Generic 1) (dIt fza Ω) (auB c V)) 4 r e):
  ((wt (fsT slots 1) f:ℚ)+1)/276800≤ min 1 (1+4*ratio e 1-4*ratio d 1):=by
 obtain⟨a,ha,ha',haj,hai,has⟩:=fyv.fyR (n:=2) fAC hc hpr hf ht q
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=fyv.fyR (n:=2) fyx hc hpr hf ht p
 have ht₃:=fzi (E:=fyS) (adu fAD baw.avW.baD.aEO) ha
 have ht₄:=fzi (E:=fyS) (adu fy3 baw.avW.baD.aEO) hb
 have hd:d 0=fzb 4 (adu fAD baw.avW.baD.aEO):=q.volume
 have he:e 0=fzb 4 (adu fy3 baw.avW.baD.aEO):=p.volume
 have hi:fy3 (.inl 0)=1:=rfl
 have hl:adu fy3 baw.avW.baD.aEO 0=276799:=rfl
 have hi':fAD (.inl 0)=0:=rfl
 have hl':adu fAD baw.avW.baD.aEO 0=3119999:=rfl
 rw[ha',haj,hai,has 0,hi',hl',←hd] at ht₃
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold baw.baA.normalized at ht₃ ht₄
 unfold ratio
 push_cast at ht₃ ht₄
 rw[mul_div_right_comm] at ht₃ ht₄
 have h₀:(wt (fsT slots 0) f:ℚ)≤3119999:=by
  exact_mod_cast (show wt (fsT slots 0) f≤3119999 from ((ba9 slots).mp (hv hf)).2.2 0)
 have h₁:(wt (fsT slots 1) f:ℚ)≤276799:=by
  exact_mod_cast (show wt (fsT slots 1) f≤276799 from ((ba9 slots).mp (hv hf)).2.2 1)
 exact le_min (by linarith only[h₁]) (by linarith only[ht₃,ht₄,h₀])
theorem voe
  (hv:U≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO)
  (hr:r≤6*(finrank Ω U:ℚ)/(92151602049024 * ∏u,((baw.avW.baD.aEO u:ℚ)+1)))
  (q:fyv fyS (adu fAD baw.avW.baD.aEO)
   (fyZ (Generic 1) (dIt fAI Ω) U) 4 r d)
  (p:fyv fyS (adu fy3 baw.avW.baD.aEO)
   (fyZ (Generic 1) (dIt fza Ω) U) 4 r e):
  r≤ min 1 (1+4*p.four.r₁-4*q.four.r₁)*q.four.r₄:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:fyZ (Generic 1) (dIt fAI Ω) U= ⊥ := by simp[fyZ,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (fyN (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨c,hc,hdiv,hpr⟩:=fzc hn
 let V:=aqm U c
 have hV:V≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO:=
  fun _ h=>fyM slots hc (hv h)
 have:=(fyC slots Ω 88021 28892 baw.avW.baD.aEO).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(fyT slots (show V≠ ⊥ from fyL hn hdiv)).choose
 have he:auB c V=U:=fy1 U hdiv
 have hw:=vof (d:=d) (e:=e) (r:=r) hc hpr hf ht hV
  (by rw[he];exact q) (by rw[he];exact p)
 have hc':finrank Ω (auB c V)≤(wt (fsT slots 1) f+1) *
   finrank (Generic 1) (fyZ (Generic 1) (dIt fAI Ω) (auB c V)):=by
  rw[fy6 hc,fy0,
   fy6 ((map_ne_zero_iff _ (fyV fAI Ω)).mpr hc)]
  have hh:=fAC.rank MonomialOrder.lex ht.2
  rw[Fin.prod_univ_one] at hh
  exact hh
 rw[he] at hc'
 have hm:=q.aEI MonomialOrder.lex (fAC.fto hv)
 change r≤ min 1 (1+4*ratio e 1-4*ratio d 1)*ratio d 4
 refine hr.trans (le_trans ?_ (mul_le_mul hw hm (by positivity) (le_trans (by positivity) hw)))
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc'
 have hl':adu fAD baw.avW.baD.aEO 0=3119999:=rfl
 rw[Fin.prod_univ_one,hl']
 norm_num[Fin.prod_univ_two,baw.avW.baD.aEO] at hh ⊢
 linarith only[hh]
end
section
open ahk.Dual (val)
open ahk.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{M:ℕ}{tab:aeP (val M)}
local notation "unitC" => baw.avW.factor
theorem baH.fAF(ss:baH N G C E tab){i:ℕ}
  (hi:i<tab.n)(hr:0<tab.R i):
  ∃(t:ℕ) (d f:ℕ→ℕ),t≤N.T∧(t:ℚ)/unitC C=tab.level i ∧
   ∃(q:fyv fyS (adu fAD baw.avW.baD.aEO)
    (fyZ (Generic 1) (dIt fAI Ω) (N.V t)) 4 (tab.R i) d)
    (u:fyv fyS (adu fy3 baw.avW.baD.aEO)
    (fyZ (Generic 1) (dIt fza Ω) (N.V t)) 4 (tab.R i) f),
    tab.R i≤ min 1 (1+4*u.four.r₁-4*q.four.r₁)*q.four.r₄:=by
 obtain⟨t,d,ht,he,q⟩:=ss.right.axa i hi hr
 obtain⟨j,f,_,hj,u⟩:=ss.left.axa i hi hr
 obtain⟨k,hk,hm⟩:=ss.raw i hi
 have hu (a:ℕ) (he':(a:ℚ)/unitC C=tab.level i):a=t:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) (he'.trans he.symm)
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 have h₁:=hu j hj
 have h₂:=hu k hk
 subst j k
 exact⟨t,d,f,ht,he,q,u,voe (ss.box t) hm q u⟩
end
section
local instance vm0:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance vm1:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem tTn(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:fyu slots V f)
  (q:fyv fzd (adu fy2 baw.avW.baD.aEO)
   (fyZ (Generic 2) (dIt slots Ω) (auB c V)) 3 r d)
  (p:fyv fyS (adu fAD baw.avW.baD.aEO)
   (fyZ (Generic 1) (dIt fAI Ω) (auB c V)) 4 r e):
  4*ratio e 1-3*ratio d 1=((wt (fsT slots 0) f:ℚ)+1)/3120000:=by
 obtain⟨a,ha,ha',haj,hai,_⟩:=fyv.fyR (n:=1) fyw hc hpr hf ht q
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=fyv.fyR (n:=2) fAC hc hpr hf ht p
 have ht₃:=fzh (E:=fzd) (adu fy2 baw.avW.baD.aEO) ha
 have ht₄:=fzi (E:=fyS) (adu fAD baw.avW.baD.aEO) hb
 have hd:d 0=fzb 3 (adu fy2 baw.avW.baD.aEO):=q.volume
 have he:e 0=fzb 4 (adu fAD baw.avW.baD.aEO):=p.volume
 have hi:fAD (.inl 0)=0:=rfl
 have hl:adu fAD baw.avW.baD.aEO 0=3119999:=rfl
 rw[ha',haj,hai,←hd] at ht₃
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold baw.baA.normalized at ht₃ ht₄
 unfold ratio
 push_cast at ht₄
 rw[mul_div_right_comm] at ht₃ ht₄
 linarith only[ht₃,ht₄]
end
section
local instance vm2:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem vm3(hc:c≠0)[Module.Finite Ω V]
  (hf:f∈V)(ht:fyu slots V f)
  (hv:V≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO):
  finrank Ω (auB c V)≤276800*(wt (fsT slots 0) f+1) *
   finrank (Generic 2) (fyZ (Generic 2) (dIt slots Ω) (auB c V)):=by
 have h:=fyw.rank MonomialOrder.lex ht.2
 rw[fy6 hc,fy0,
  fy6 ((map_ne_zero_iff _ (fyV slots Ω)).mpr hc)]
 refine h.trans (Nat.mul_le_mul_right _ ?_)
 rw[Fin.prod_univ_two]
 change (wt (fsT slots 0) f+1)*(wt (fsT slots 1) f+1)≤_
 rw[Nat.mul_comm (wt (fsT slots 0) f+1)]
 have hs:wt (fsT slots 1) f≤276799:=((ba9 slots).mp (hv hf)).2.2 1
 exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)
theorem vm4
  (hv:U≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO)
  (hr:r≤6*(finrank Ω U:ℚ)/(92151602049024 * ∏u,((baw.avW.baD.aEO u:ℚ)+1)))
  (q:fyv fzd (adu fy2 baw.avW.baD.aEO)
   (fyZ (Generic 2) (dIt slots Ω) U) 3 r d)
  (p:fyv fyS (adu fAD baw.avW.baD.aEO)
   (fyZ (Generic 1) (dIt fAI Ω) U) 4 r e):
  r≤ min 1 (4*p.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:fyZ (Generic 2) (dIt slots Ω) U= ⊥ := by simp[fyZ,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (fyN (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨c,hc,hdiv,hpr⟩:=fzc hn
 let V:=aqm U c
 have hV:V≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO:=
  fun _ h=>fyM slots hc (hv h)
 have:=(fyC slots Ω 88021 28892 baw.avW.baD.aEO).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(fyT slots (show V≠ ⊥ from fyL hn hdiv)).choose
 have he:auB c V=U:=fy1 U hdiv
 have hw:=tTn (d:=d) (e:=e) (r:=r) hc hpr hf ht
  (by rw[he];exact q) (by rw[he];exact p)
 have hc':=vm3 hc hf ht hV
 rw[he] at hc'
 have hm:=q.aEI MonomialOrder.lex (fyw.fto hv)
 have ht':wt (fsT slots 0) f≤3119999:=((ba9 slots).mp (hV hf)).2.2 0
 have hl:((wt (fsT slots 0) f:ℚ)+1)/3120000≤1:=by
  have:(wt (fsT slots 0) f:ℚ)≤3119999:=by exact_mod_cast ht'
  linarith
 change r≤ min 1 (4*ratio e 1-3*ratio d 1)*ratio d 3
 rw[hw,min_eq_right hl]
 refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc'
 norm_num[Fin.prod_univ_two,baw.avW.baD.aEO] at hh ⊢
 linarith only[hh]
end
section
open ahk.Dual (val)
open ahk.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{M:ℕ}{tab:aeP (val M)}
local notation "unitC" => baw.avW.factor
theorem baH.vby(ss:baH N G C E tab){i t j:ℕ}{d f:ℕ→ℕ}
  (hi:i<tab.n)(ht:(t:ℚ)/unitC C=tab.level i)
  (hj:(j:ℚ)/unitC C=tab.level i)
  (q:fyv fzd (adu fy2 baw.avW.baD.aEO)
   (fyZ (Generic 2) (dIt slots Ω) (N.V t)) 3 (tab.R i) d)
  (u:fyv fyS (adu fAD baw.avW.baD.aEO)
   (fyZ (Generic 1) (dIt fAI Ω) (N.V j)) 4 (tab.R i) f):
  tab.R i≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 obtain⟨k,hk,hr⟩:=ss.raw i hi
 have hu (a b:ℕ) (he:(a:ℚ)/unitC C=b/unitC C):a=b:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) he
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 have h₁:=hu j t (hj.trans ht.symm)
 have h₂:=hu k t (hk.trans ht.symm)
 subst j k
 exact vm4 (ss.box t) hr q u
theorem baH.reR(ss:baH N G C E tab){i:ℕ}
  (hi:i<tab.n)(hr:0<tab.R i):
  ∃(t:ℕ) (d f:ℕ→ℕ),t≤N.T∧(t:ℚ)/unitC C=tab.level i ∧
   ∃(q:fyv fzd (adu fy2 baw.avW.baD.aEO)
    (fyZ (Generic 2) (dIt slots Ω) (N.V t)) 3 (tab.R i) d)
    (u:fyv fyS (adu fAD baw.avW.baD.aEO)
    (fyZ (Generic 1) (dIt fAI Ω) (N.V t)) 4 (tab.R i) f),
    tab.R i≤ min 1 (4*u.four.r₁-3*q.three.r₁)*q.three.r₃:=by
 obtain⟨t,d,ht,he,q⟩:=ss.base.axa i hi hr
 obtain⟨j,f,_,hj,u⟩:=ss.right.axa i hi hr
 have hh:j=t:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) (hj.trans he.symm)
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 subst j
 exact⟨t,d,f,ht,he,q,u,ss.vby hi he he q u⟩
end
section
local instance vmX:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{U V:System}{c f:R}{r:ℚ}{d e:ℕ→ℕ}
theorem vmZ(hc:c≠0)(hpr:Primitive V)
  (hf:f∈V)(ht:fyu slots V f)
  (hv:V≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO)
  (q:fyv fyS (adu fy3 baw.avW.baD.aEO)
   (fyZ (Generic 1) (dIt fza Ω) (auB c V)) 4 r d)
  (p:fyv fyS (adu fAD baw.avW.baD.aEO)
   (fyZ (Generic 1) (dIt fAI Ω) (auB c V)) 4 r e):
  ((wt (fsT slots 0) f:ℚ)+1)/3120000≤ min 1 (1+4*ratio e 1-4*ratio d 1):=by
 obtain⟨a,ha,ha',haj,hai,has⟩:=fyv.fyR (n:=2) fyx hc hpr hf ht q
 obtain⟨b,hb,hb',hbj,hbi,hbs⟩:=fyv.fyR (n:=2) fAC hc hpr hf ht p
 have ht₃:=fzi (E:=fyS) (adu fy3 baw.avW.baD.aEO) ha
 have ht₄:=fzi (E:=fyS) (adu fAD baw.avW.baD.aEO) hb
 have hd:d 0=fzb 4 (adu fy3 baw.avW.baD.aEO):=q.volume
 have he:e 0=fzb 4 (adu fAD baw.avW.baD.aEO):=p.volume
 have hi:fAD (.inl 0)=0:=rfl
 have hl:adu fAD baw.avW.baD.aEO 0=3119999:=rfl
 have hi':fy3 (.inl 0)=1:=rfl
 have hl':adu fy3 baw.avW.baD.aEO 0=276799:=rfl
 rw[ha',haj,hai,has 0,hi',hl',←hd] at ht₃
 rw[hb',hbj,hbi,hbs 0,hi,hl,←he] at ht₄
 unfold baw.baA.normalized at ht₃ ht₄
 unfold ratio
 push_cast at ht₃ ht₄
 rw[mul_div_right_comm] at ht₃ ht₄
 have h₀:(wt (fsT slots 1) f:ℚ)≤276799:=by
  exact_mod_cast (show wt (fsT slots 1) f≤276799 from ((ba9 slots).mp (hv hf)).2.2 1)
 have h₁:(wt (fsT slots 0) f:ℚ)≤3119999:=by
  exact_mod_cast (show wt (fsT slots 0) f≤3119999 from ((ba9 slots).mp (hv hf)).2.2 0)
 exact le_min (by linarith only[h₁]) (by linarith only[ht₃,ht₄,h₀])
theorem vmY
  (hv:U≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO)
  (hr:r≤6*(finrank Ω U:ℚ)/(92151602049024 * ∏u,((baw.avW.baD.aEO u:ℚ)+1)))
  (q:fyv fyS (adu fy3 baw.avW.baD.aEO)
   (fyZ (Generic 1) (dIt fza Ω) U) 4 r d)
  (p:fyv fyS (adu fAD baw.avW.baD.aEO)
   (fyZ (Generic 1) (dIt fAI Ω) U) 4 r e):
  r≤ min 1 (1+4*p.four.r₁-4*q.four.r₁)*q.four.r₄:=by
 have hn:U≠ ⊥ := by
  intro hz
  have hh:fyZ (Generic 1) (dIt fza Ω) U= ⊥ := by simp[fyZ,hz]
  apply q.pos
  rw[hh]
  exact bot_unique (fyN (by intro f hf _ _;rw[Submodule.mem_bot] at hf;simp[hf]))
 obtain⟨c,hc,hdiv,hpr⟩:=fzc hn
 let V:=aqm U c
 have hV:V≤ba8 slots Ω 88021 28892 baw.avW.baD.aEO:=
  fun _ h=>fyM slots hc (hv h)
 have:=(fyC slots Ω 88021 28892 baw.avW.baD.aEO).2
 have:Module.Finite Ω V:=Submodule.finiteDimensional_of_le hV
 obtain⟨⟨f,hf⟩,ht⟩:=(fyT slots (show V≠ ⊥ from fyL hn hdiv)).choose
 have he:auB c V=U:=fy1 U hdiv
 have hw:=vmZ (d:=d) (e:=e) (r:=r) hc hpr hf ht hV
  (by rw[he];exact q) (by rw[he];exact p)
 have hc':finrank Ω (auB c V)≤(wt (fsT slots 0) f+1) *
   finrank (Generic 1) (fyZ (Generic 1) (dIt fza Ω) (auB c V)):=by
  rw[fy6 hc,fy0,
   fy6 ((map_ne_zero_iff _ (fyV fza Ω)).mpr hc)]
  have hh:=fyx.rank MonomialOrder.lex ht.2
  rw[Fin.prod_univ_one] at hh
  exact hh
 rw[he] at hc'
 have hm:=q.aEI MonomialOrder.lex (fyx.fto hv)
 change r≤ min 1 (1+4*ratio e 1-4*ratio d 1)*ratio d 4
 refine hr.trans (le_trans ?_ (mul_le_mul hw hm (by positivity) (le_trans (by positivity) hw)))
 have hh:=Nat.cast_le (α:=ℚ) |>.mpr hc'
 have hl':adu fy3 baw.avW.baD.aEO 0=276799:=rfl
 rw[Fin.prod_univ_one,hl']
 norm_num[Fin.prod_univ_two,baw.avW.baD.aEO] at hh ⊢
 linarith only[hh]
end
section
open ahk.Dual (val)
open ahk.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{M:ℕ}{tab:aeP (val M)}
local notation "unitC" => baw.avW.factor
theorem baH.reQ(ss:baH N G C E tab){i:ℕ}
  (hi:i<tab.n)(hr:0<tab.R i):
  ∃(t:ℕ) (d f:ℕ→ℕ),t≤N.T∧(t:ℚ)/unitC C=tab.level i ∧
   ∃(q:fyv fyS (adu fy3 baw.avW.baD.aEO)
    (fyZ (Generic 1) (dIt fza Ω) (N.V t)) 4 (tab.R i) d)
    (u:fyv fyS (adu fAD baw.avW.baD.aEO)
    (fyZ (Generic 1) (dIt fAI Ω) (N.V t)) 4 (tab.R i) f),
    tab.R i≤ min 1 (1+4*u.four.r₁-4*q.four.r₁)*q.four.r₄:=by
 obtain⟨t,d,ht,he,q⟩:=ss.left.axa i hi hr
 obtain⟨j,f,_,hj,u⟩:=ss.right.axa i hi hr
 obtain⟨k,hk,hm⟩:=ss.raw i hi
 have hu (a:ℕ) (he':(a:ℚ)/unitC C=tab.level i):a=t:=by
  have h:=congrArg (fun x:ℚ=>x*unitC C) (he'.trans he.symm)
  simp only[div_mul_cancel₀ _ ss.scale.fac.ne'] at h
  exact_mod_cast h
 have h₁:=hu j hj
 have h₂:=hu k hk
 subst j k
 exact⟨t,d,f,ht,he,q,u,vmY (ss.box t) hm q u⟩
end
end
end ahk.Geo
end
namespace ahk
namespace aeH
open Finset
structure qrH(F:aeH) (mode:ℕ) {m:ℚ}
  (L:aeP m){ι:Type}(I:Finset ι)(w t n:ι→ℚ)(z s c b Q:ℚ):Prop where
 nonneg:∀i∈I,0≤w i
 time:∀i∈I,0≤t i
 agx:∀i∈I,F.f*w i≤n i
 axa:∀J⊆I,0<(∑i∈J,w i)→ ∀i<L.n,0<L.R i →
  ∃(P:j3K (L.R i)) (U:Residual3 (L.R i)),
   (z<L.level i→ P.j3N (L.level i-z) s c b Q) ∧
   Alignment P mode U ∧
   F.kCj ℕ J w t n (L.R i) (L.level i) U.r₁ U.r₂
theorem qrH.source{F:aeH}{mode:ℕ}{m z s c b Q:ℚ}{L:aeP m}
  {ι:Type}{I:Finset ι}{w t n:ι→ℚ}(a:F.qrH mode L I w t n z s c b Q):
  F.Source ℕ L I w t n:=by
 refine⟨a.nonneg,a.time,a.agx,?_⟩
 intro J hJ hp i hi hR
 obtain⟨_,_,_,_,h⟩:=a.axa J hJ hp i hi hR
 exact h.axa
lemma Alignment.auP{R:ℚ}(p:j3K R):Alignment p 5 p.toResidual3:=by
 apply Alignment.right
 simp only[add_sub_cancel_right,min_self,one_mul]
 exact p.rank₄
end aeH
end ahk
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
open ahk.Dual (val)
open ahk.Certificate (Parameters)
variable{G C:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}
variable{M:ℕ}{tab:aeP (val M)}
local notation "unitC" => baw.avW.factor
local instance vkl:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
def Projection.vcj(p:Projection)(N:Net Ω (Fin 5))(C:ℕ){μ:ℚ}(rows:aeP μ)
  (z s c b Q:ℚ):Prop:=
 ∀i<rows.n,0<rows.R i→ ∀(j:ℕ) (d:ℕ→ℕ),j≤N.T →
  (j:ℚ)/unitC C=rows.level i →
  ∀hd:fyv fyS (adu p.o baw.avW.baD.aEO) (fyZ (Generic 1) p.π (N.V j)) 4 (rows.R i) d,
   z<rows.level i→hd.four.j3N (rows.level i-z) s c b Q
/-- Sites of one actual payment, retained when its amount is weakened. -/
structure Projection.rSz(p:Projection) (N:Net Ω (Fin 5)) (C:ℕ) (z s δ b:ℚ) where
 Index:Type
 U:Finset Index
 M:Index→Ideal R
 k:Index→ℕ
 q:Index→ℚ
 ℓ:Index→ℚ
 hE4:hJH N p.π p.D (unitC C)
 gap:0<s
 pos:0<δ
 wide:δ≤ s
 base:0≤b
 anti:∀i∈U, ∀j∈U,p.image (M i)≤p.image (M j)→i=j
 site:∀i∈U, ∀v:ℚ,boa N p.π p.D (unitC C) p.W 4 (p.image (M i))
  (kCr z b (k i)) (q i) (k i) (kCu v z s (ℓ i))
 small:∀i∈U,k i≤1
 nonneg:∀i∈U,0≤ℓ i
 fsB:∀i∈U,ℓ i≤δ
def Projection.rSz.aKV{p:Projection}{z s δ b:ℚ}
  (d:p.rSz N C z s δ b):ℚ:=
 ∑i∈d.U,share b (d.k i) (d.ℓ i) (d.q i)
structure Projection.rSA(p:Projection) (N:Net Ω (Fin 5)) (C:ℕ) {μ:ℚ} (rows:aeP μ)
  (z s δ b Q:ℚ):Prop where
 old:p.vcj N C rows z s δ b Q
 real:0<Q→ ∃d:p.rSz N C z s δ b,Q≤d.aKV
def n4O(N:Net Ω (Fin 5))(C:ℕ){μ:ℚ}(rows:aeP μ)(z s c b Q:ℚ):Prop:=
 hHf.rSA N C rows z s c b Q∨idy.rSA N C rows z s c b Q
variable{z s c b Q:ℚ}{κ:Type}{I:Finset κ}{w t n:κ→ℚ}{F:aeH}
theorem baH.vkh(ss:baH N G C E tab)
  (hp:n4O N C tab z s c b Q)
  (h:hEZ.kCl N C F tab I w t n):
  F.qrH 3 tab I w t n z s c b Q:=by
 refine⟨h.nonneg,h.time,h.agx,?_⟩
 intro J hJ hpos i hi hR
 rcases hp with hp | hp
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.fAJ hi hR
   exact⟨u.four,q.three,hp.old i hi hR j f hj he u,.base q.three hc,
    h.axa J hJ hpos i hi hR j d hj he q⟩
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.reR hi hR
   exact⟨u.four,q.three,hp.old i hi hR j f hj he u,.base q.three hc,
    h.axa J hJ hpos i hi hR j d hj he q⟩
theorem baH.vki(ss:baH N G C E tab)
  (hp:n4O N C tab z s c b Q)
  (h:hHf.lens.kCl N C F tab I w t n):
  F.qrH 5 tab I w t n z s c b Q:=by
 refine⟨h.nonneg,h.time,h.agx,?_⟩
 intro J hJ hpos i hi hR
 rcases hp with hp | hp
 · obtain⟨j,d,hj,he,u⟩:=ss.left.axa i hi hR
   exact⟨u.four,u.four.toResidual3,hp.old i hi hR j d hj he u,.auP u.four,
    h.axa J hJ hpos i hi hR j d hj he u⟩
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.reQ hi hR
   exact⟨u.four,q.four.toResidual3,hp.old i hi hR j f hj he u,.right q.four hc,
    h.axa J hJ hpos i hi hR j d hj he q⟩
theorem baH.vkj(ss:baH N G C E tab)
  (hp:n4O N C tab z s c b Q)
  (h:idy.lens.kCl N C F tab I w t n):
  F.qrH 5 tab I w t n z s c b Q:=by
 refine⟨h.nonneg,h.time,h.agx,?_⟩
 intro J hJ hpos i hi hR
 rcases hp with hp | hp
 · obtain⟨j,d,f,hj,he,q,u,hc⟩:=ss.fAF hi hR
   exact⟨u.four,q.four.toResidual3,hp.old i hi hR j f hj he u,.right q.four hc,
    h.axa J hJ hpos i hi hR j d hj he q⟩
 · obtain⟨j,d,hj,he,u⟩:=ss.right.axa i hi hR
   exact⟨u.four,u.four.toResidual3,hp.old i hi hR j d hj he u,.auP u.four,
    h.axa J hJ hpos i hi hR j d hj he u⟩
end ahk.Geo
end
/- The stopping time of a child is a separate input from the divisor age.
   This lets a pressure window keep its stopping time when its gate moves. -/
namespace ahk
variable{u s r b q δ:ℚ}
lemma vmC(hu:0≤u)(hs:0<s)(hδ:0<δ)(hr:0≤r)(hrs:r≤δ)
  (hq:0≤q):
  (r*q)*u*min u s*min u (δ)/δ≤q*u*min u s*min u r:=by
 apply(div_le_iff₀ (hδ)).mpr
 have hd:=le_min hu hs.le
 have h:=mul_le_mul_of_nonneg_left (ubI hu (hδ) hr hrs)
  (show 0≤q*u*min u s by positivity)
 linarith only[h]
lemma vnU(hu:0≤u)(hs:0<s)(hδ:0<δ)(hb:0≤b):
  u*min u s*min u (δ)/δ ≤
   (u+b)*min (u+b) (s+b)*min (u+b) (δ+b)/(δ+b):=by
 have hc:=hδ
 have hd:=le_min hu hs.le
 have hds:=min_le_right u (δ)
 have hm:min u (δ)*(δ+b)≤(min u (δ)+b)*δ:=by
  linarith only[mul_le_mul_of_nonneg_right hds hb]
 apply(div_le_div_iff₀ hc (by positivity:0<δ+b)).mpr
 rw[min_add_add_right,min_add_add_right]
 have he:=le_min hu hc.le
 rw[mul_assoc,mul_assoc (a:=(u+b)*(min u s+b))]
 gcongr<;>linarith
lemma vmB(hu:0≤u)(hs:0<s)(hδ:0<δ)(hr:0≤r)(hrs:r≤δ)
  (hb:0≤b)(hq:0≤q):
  ((r+b)*b*q)*u*min u s*min u (δ)/δ ≤
   q*(u+b)*min (u+b) (s+b)*b*min (u+b) (r+b):=by
 have hc:=hδ
 have h:=mul_le_mul_of_nonneg_left (vnU hu hs hδ hb)
  (show 0≤(r+b)*b*q by positivity)
 have hh:=mul_le_mul_of_nonneg_left
  (ubI (add_nonneg hu hb) (add_pos_of_pos_of_nonneg hc hb)
   (add_nonneg hr hb) (add_le_add_left hrs b))
  (show 0≤q*(u+b)*min (u+b) (s+b)*b by positivity)
 rw[←mul_div_assoc, ←mul_div_assoc] at h
 apply le_trans (le_of_eq (by ring:_=(r+b)*b*q*(u*min u s*min u (δ))/δ))
 apply h.trans
 apply(div_le_iff₀ (by positivity:0<δ+b)).mpr
 linarith only[hh]
end ahk
noncomputable section
namespace baw.baA
open Finset abk.Geometry
open scoped Classical
section
variable{a b s r z x u y q m δ:ℚ}{j l:ℕ}{d:ℕ→ℕ}
def vmI(u s b δ:ℚ):=
 band u (if u≤ s then s else δ) b
def vmV(u s b δ:ℚ):=nxw (band u s b) (band u s b*vmI u s b δ) (band u s b*vmI u s b δ*(b/(u+b)))
def vmU(u s b δ:ℚ):=nxn (band u s b) (band u s b*vmI u s b δ) (band u s b*vmI u s b δ*(b/(u+b))) u s
theorem vmJ(hu:0<u)(hs:0<s)(hδ:0<δ)(hb:0≤b):0<vmI u s b δ:=
 usG hu (by split;exact hs;exact hδ) hb
theorem vmW(hu:0<u)(hs:0<s)(hδ:0<δ)(hb:0≤b):
  Factors 4 (vmV u s b δ) (vmU u s b δ):=by
 have:=usG hu hs hb
 have hd:=vmJ hu hs hδ hb
 exact us6 this.le (mul_pos this hd).le (by positivity) _ _
theorem vmM(hu:0<u)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hx:z-b≤x)(hz:x≤z)(hl:l≤1)(hr:r≤δ):
  Balance 4 (z+u) x (kCu (z+u) z s r) l (vmV u s b δ) (vmU u s b δ):=by
 have hb:0≤b:=by linarith
 have ha:=usG hu hs hb
 have hd:=vmJ hu hs hδ hb
 have hrc:r≤(if u≤ s then s else δ):=by
  split
  · exact hr.trans (hδs)
  exact hr
 refine⟨by linarith,?_,fun _ hj _ hh=>us7 (by omega:l≤2) le_rfl hj hh⟩
 intro j hj _
 interval_cases j
 · simp only[vmV,nxw,kCu,min_eq_right (show z≤z+u by linarith)]
   rw[mul_assoc (band u s b*vmI u s b δ) (b/(u+b))]
   exact mul_le_mul_of_nonneg_left (usS hu hx hz) (mul_pos ha hd).le
 · simp only[vmV,nxw,kCu,mul_assoc]
   exact mul_le_mul_of_nonneg_left (usF hu hrc hx hz) ha.le
 · simp only[vmV,nxw,kCu,one_mul]
   exact usF hu le_rfl hx hz
 simp[vmV,nxw,kCu]
variable{σ κ K:Type} [Fintype σ][Fintype κ][Field K]
variable{E:(Fin 3 ⊕ κ) ≃ σ}{A:κ→ℕ}{V:Submodule K (MvPolynomial σ K)}
variable{R:ℚ}
theorem fyv.vnV(p:fyv E A V 4 R d)(hu:0<u)(hb:0≤b)(s:ℚ)(hδs:δ≤ s):
  stream (vmU u s b δ) 4 (ratio d) =
  if u≤ s then p.four.pre (b/(u+b)) else p.four.post ((s+b)/(u+b)) ((δ+b)/(u+b)) (b/(u+b)):=by
 rw[vmU,utc,p.unit]
 simp only[ahk.j3K.pre,ahk.j3K.post,fyv.four,fyv.three]
 split
 next hs=>
  rw[vmI,if_pos hs,band,aht (show 0<u+b by positivity) (by linarith only[hs])]
  ring
 next hs=>
  have hcs:=hδs
  simp only[vmI,if_neg hs,band,clip,
   min_eq_right (by linarith only[hs]:s+b≤u+b),
   min_eq_right (by linarith only[hs,hcs]:δ+b≤u+b)]
  ring
end
section
variable{σ K τ F ι:Type} [Field K][Field F][Algebra K F][Fintype σ][Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable{J P:Ideal (MvPolynomial τ F)}
variable{D E:Submodule F (MvPolynomial τ F)}
variable{n m r j t:ℕ}
variable{U:Finset ι}{T:ι→hJd τ F}
variable{v:ℕ→ι→ℚ}{c b:ℕ→ℚ}{d:ℕ→ℕ}
variable{Λ W:ℚ}{N:Net K σ}{π:MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable{z:ι→ℚ}{low:ι→ℕ→ℚ}
variable{q:ι→ℚ}{k:ι→ℕ}{a x:ℚ}{y:ℕ→ℚ}{l:ℕ}
variable{L:ι→Ideal (MvPolynomial τ F)}
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable{lim:κ→ℕ}{ℓ:ι→ℚ}
variable[Infinite F]
variable{δ:ℚ}
theorem vnT (k : ℕ) (hk : k ≤ 1) («Z» : ℚ) (hu : 0 < u) (hs : 0 < s) (hδ : 0 < δ) (hb : 0 ≤ B₀)
  (hl:0≤x)(hr:x≤δ)(hq:0≤a):
  share B₀ k x a*u*min u s*min u (δ)/δ ≤
   arh («Z»+u) (kCr «Z» B₀ k) (kCu («Z»+u) «Z» s x) a k 4 := by
 interval_cases k
 · simp only[share,kCr,ite_true]
   rw[usP hu]
   exact ahk.vmB hu.le hs hδ hl hr hb hq
 simp only[share,kCr,one_ne_zero,ite_false,ute]
 exact ahk.vmC hu.le hs hδ hl hr hq
theorem hJH.vmK(hδs:δ≤ s)(H:hJH N π D Λ)(ht:t≤N.T)
  (p : aCN D (ak5 N π t) ⊥ 4 d) (he : (t:ℚ)/Λ = «Z»+u)
  (hu:0<u)(hs:0<s)(hδ:0<δ)(hb:0≤B₀)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, boa N π D Λ (d 0) 4 (L i) (kCr «Z» B₀ (k i)) (q i) (k i)
   (kCu («Z»+u) «Z» s (ℓ i)))
  (hk:∀i∈U,k i≤1)(hl:∀i∈U,0≤ℓ i)(hr:∀i∈U,ℓ i≤δ):
  (∑i∈U,share B₀ (k i) (ℓ i) (q i))*u*min u s*min u (δ)/δ≤ stream (vmU u s B₀ δ) 4 (ratio d):=by
 have hz (i : ι) : «Z»-B₀ ≤ kCr «Z» B₀ (k i) ∧ kCr «Z» B₀ (k i) ≤ «Z» := by
  unfold kCr;split<;>constructor<;>linarith
 have hh':=H.sum ht p he hn hh
  (by
   intro i hi j hj _
   apply(hz i).2.trans
   have:=hl i hi
   interval_cases j<;>simp[kCu]<;>linarith)
  (by intro i _;exact le_rfl) (vmW hu hs hδ hb)
  (fun i hi=>vmM hu hs hδ hδs (hz i).1 (hz i).2 (hk i hi) (hr i hi))
 apply le_trans _ hh'
 rw[div_eq_mul_inv,sum_mul,sum_mul,sum_mul,sum_mul]
 exact sum_le_sum fun i hi=>by
  rw[←div_eq_mul_inv]
  exact vnT _ (hk _ hi) «Z» hu hs hδ hb (hl i hi) (hr i hi) (hh i hi).nonneg
theorem hJH.vck(H:hJH N π (fy4 e F lim) Λ)(ht:t≤N.T)
  (p:fyv e lim (fyZ F π (N.V t)) 4 R d)
  (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 ≤ B₀)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, boa N π (fy4 e F lim) Λ (d 0) 4 (L i) (kCr «Z» B₀ (k i))
   (q i) (k i) (kCu a «Z» s (ℓ i)))
  (hk:∀i∈U,k i≤1)(hl:∀i∈U,0≤ℓ i)(hr:∀i∈U,ℓ i≤δ):
  p.four.j3N (a-«Z») s δ B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
 have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
 have hh':=H.vmK (ℓ:=ℓ) (k:=k) (q:=q) hδs ht p.d3a ha (sub_pos.mpr hu) hs hδ hb hn
  (by simpa only[add_sub_cancel] using hh) hk hl hr
 rw[p.vnV (sub_pos.mpr hu) hb s hδs] at hh'
 exact hh'
theorem hJH.vmL{ρ:ℚ}{g:MvPolynomial σ K}(hδs:δ≤ s)(H:hJH N π D Λ)(ht:t≤N.T)
  (p : aCN D E ⊥ 4 d) (he : (t:ℚ)/Λ = «Z»+u)
  (hu:0<u)(hs:0<s)(hδ:0<δ)(hb:0≤B₀)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, boa N π D Λ (d 0) 4 (L i) (kCr «Z» B₀ (k i)) (q i) (k i)
   (kCu («Z»+u) «Z» s (ℓ i)))
  (hk:∀i∈U,k i≤1)(hl:∀i∈U,0≤ℓ i)(hr:∀i∈U,ℓ i≤δ)
  (hg:g≠0)(hE:E≤aqm (ak5 N π t) (π g))
  (hout:∀i∈U,g∉(L i).comap π)(hcut:hJc D E ρ):
  (∑i∈U,share B₀ (k i) (ℓ i) (q i))*u*min u s*min u (δ)/δ≤hJj ρ (vmV u s B₀ δ) 4 (ratio d):=by
 have hz (i : ι) : «Z»-B₀ ≤ kCr «Z» B₀ (k i) ∧ kCr «Z» B₀ (k i) ≤ «Z» := by
  unfold kCr;split<;>constructor<;>linarith
 have hh':=H.hJU ht p he hn hh
  (by
   intro i hi j hj _
   apply(hz i).2.trans
   have:=hl i hi
   interval_cases j<;>simp[kCu]<;>linarith)
  (by intro i _;exact le_rfl) (vmW hu hs hδ hb)
  (fun i hi=>vmM hu hs hδ hδs (hz i).1 (hz i).2 (hk i hi) (hr i hi)) hg hE hout hcut
 apply le_trans _ hh'
 rw[div_eq_mul_inv,sum_mul,sum_mul,sum_mul,sum_mul]
 exact sum_le_sum fun i hi=>by
  rw[←div_eq_mul_inv]
  exact vnT _ (hk _ hi) «Z» hu hs hδ hb (hl i hi) (hr i hi) (hh i hi).nonneg
private theorem vmT{ρ Q:ℚ}
  {W₁:Submodule F (MvPolynomial τ F)}(p:fyv e lim W₁ 4 R d)
  (hu:0<u)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0≤B₀)
  (hq:Q*u*min u s*min u δ/δ≤hJj ρ (vmV u s B₀ δ) 4 (ratio d)):
  ahk.hJC u s δ B₀ Q ρ (ratio d 1) (ratio d 2) (ratio d 3):=by
 have nn (j:ℕ):0≤ratio d j:=by unfold ratio;positivity
 refine⟨nn 1,nn 2,nn 3,p.four.step₃,p.four.hodge₁,p.four.hodge₂,hq.trans ?_⟩
 have ha:min 1 ((s+B₀)/(u+B₀))=band u s B₀:=by
  by_cases h:u≤ s
  · rw[band,aht (by positivity) (by linarith),
     min_eq_left ((one_le_div (by positivity:0<u+B₀)).mpr (by linarith))]
  · rw[band,clip,min_eq_right (by linarith:s+B₀≤u+B₀),
     min_eq_right ((div_le_one (by positivity:0<u+B₀)).mpr (by linarith))]
 have hd:(if u≤ s then (1:ℚ) else (δ+B₀)/(u+B₀))=vmI u s B₀ δ:=by
  unfold vmI band
  by_cases h:u≤ s
  · rw[if_pos h,if_pos h,aht (by positivity) (by linarith)]
  · rw[if_neg h,if_neg h,clip,min_eq_right (by linarith:δ+B₀≤u+B₀)]
 have he:=mul_nonneg (mul_nonneg (mul_nonneg (usG hu hs hb).le
  (vmJ hu hs hδ hb).le) (div_nonneg hb (by positivity:0≤u+B₀))) (nn 4)
 rw[ha,hd]
 simp only[hJj,vmV,nxw,p.unit]
 linarith only[he]
-- namespace Atlas71.Multi. Base variables as for Clocked.child_layer_clock in TwoPane7112.
theorem hJH.tS4
  {V:Submodule K (MvPolynomial σ K)}{g:MvPolynomial σ K}{ρ:ℚ}
  (H:hJH N π (fy4 e F lim) Λ)(ht:t≤N.T)
  (p:fyv e lim (fyZ F π V) 4 R d)
  (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hδ : 0 < δ) (hδs : δ ≤ s) (hb : 0 ≤ B₀)
  (hn:∀i∈U, ∀k∈U,L i≤L k→i=k)
  (hh : ∀ i ∈ U, boa N π (fy4 e F lim) Λ (d 0) 4 (L i) (kCr «Z» B₀ (k i))
   (q i) (k i) (kCu a «Z» s (ℓ i)))
  (hk:∀i∈U,k i≤1)(hl:∀i∈U,0≤ℓ i)(hr:∀i∈U,ℓ i≤δ)
  (hg:g≠0)(hsub:V≤aqm (N.V t) g)
  (hout:∀i∈U,g∉(L i).comap π)
  (hr₀:0≤ρ)(hr₁:ρ≤1)
  (hfit:∀f∈enlarge (fyZ F π V),
     (wt (fsQ e) f:ℚ)≤ρ*88024∧(wt (fsP e) f:ℚ)≤ρ*28896 ∧
     ∀i,(wt (fsT e i) f:ℚ)≤ρ*((lim i:ℚ)+1)):
  ahk.hJC (a-«Z») s δ B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i))
   ρ (ratio d 1) (ratio d 2) (ratio d 3)
  := by
 have hu':=sub_pos.mpr hu
 have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
 apply vmT p hu' hs hδ hδs hb
 exact H.vmL (ℓ:=ℓ) (k:=k) (q:=q) hδs ht p.d3a ha hu' hs hδ hb hn
  (by simpa only[add_sub_cancel] using hh) hk hl hr hg (hJR π hsub)
  hout (hJn e lim hr₀ hr₁ hfit)
end
end baw.baA
end
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open ahk.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:aeP μ}
variable{k l:ℕ}
local notation "unitC" => baw.avW.factor
namespace Projection
variable(p:Projection)
variable{ι:Type}{U₀:Finset ι}{M:ι→Ideal R}
variable{f:ι→Bool}{t:ι→ℚ}{d₀:ι→ℕ}
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{δ:ℚ}
theorem rSz.a9j
  (d:p.rSz N C z s δ b):p.rSA N C rows z s δ b d.aKV:=by
 refine⟨?_,fun _=>⟨d,le_rfl⟩⟩
 intro i hi hR j a hj he hd hu
 refine d.hE4.vck (L:=fun i=>p.image (d.M i))
  (q:=d.q) (k:=d.k) (ℓ:=d.ℓ) hj hd he hu d.gap d.pos d.wide d.base
  d.anti ?_ d.small d.nonneg d.fsB
 intro i hi
 rw[hd.volume]
 exact d.site i hi _
theorem vcl(q:bbV N G C)(hs:kCp G C E)(hs':0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0≤b)
  (hF:Focus N p.π fyS (adu p.o baw.avW.baD.aEO) (unitC C) 4 rows)
  (hn:∀i∈U₀, ∀j∈U₀,M i≤M j→i=j)
  (hp:∀i∈U₀,Child (M i) (d₀ i))
  (ht:∀i∈U₀,hHr N C (M i) (d₀ i) z s b (t i))
  (hl:∀i∈U₀,0≤t i)(hr:∀i∈U₀,t i≤δ):
  p.rSA N C rows z s δ b (∑i∈U₀,p.cfa E b (t i) (M i) (d₀ i)):=by
 let pay:p.rSz N C z s δ b:=
  ⟨ι,U₀,M,d₀,fun i=>p.cost E (M i) (d₀ i),t,hF.hE4,hs',hδ,hδs,hb,
   p.kCw hn hp,fun i hi=>p.kCL q hs (hp i hi) (ht i hi),
   fun i hi=>(hp i hi).small,hl,hr⟩
 exact rSz.a9j p pay
end Projection
end ahk.Geo
end
namespace ahk.Certificate.aj0
section
section
variable{x y r ρ x₀ y₀ m z a T k L g A B D:ℚ}
private theorem nef(x y:ℚ):4*x*y≤(x+y)^2:=by
 linarith only[sq_nonneg (x-y)]
private theorem nee{x y z:ℚ}(hx:0≤x)(hy:0≤y)(hz:0≤z):
  256*x*y*z^2≤(x+y+2*z)^4:=by
 have h₁:=mul_le_mul_of_nonneg_right (nef x y) (sq_nonneg (8*z))
 have h₂:=pow_le_pow_left₀ (show 0≤4*(x+y)*(2*z) by positivity) (nef (x+y) (2*z)) 2
 linarith only[h₁,h₂]
private theorem neE{x y z:ℚ}(hx:0≤x)(hy:0≤y)(hz:0≤z):
  3125*x*y*z^3≤(x+y+3*z)^5:=by
 have h₁:=mul_nonneg (sq_nonneg (x-y)) (pow_nonneg hz 3)
 have h₂:=mul_nonneg (sq_nonneg (x+y-2*z))
  (show 0≤4*(x+y)^3+76*(x+y)^2*z+648*(x+y)*z^2+243*z^3 by positivity)
 linarith only[h₁,h₂]
lemma triangle(hx:0≤x)(hx':x≤1)(hy:0≤y)(hy':y≤1)
  (h:3*x+y≤4*g)(ha:0≤A)(hb:0≤B):
  A*x+B*y≤ min (A+B) (min (4*g*B+max 0 (A-3*B)) ((4*g*A+max 0 (3*B-A))/3)):=by
 refine le_min ?_ (le_min ?_ ?_)
 · exact add_le_add (mul_le_of_le_one_right ha hx') (mul_le_of_le_one_right hb hy')
 · have hu:=(mul_le_mul_of_nonneg_right (le_max_right 0 (A-3*B)) hx).trans
    (mul_le_of_le_one_right (le_max_left _ _) hx')
   linarith only[hu,mul_le_mul_of_nonneg_right h hb]
 · have hu:=(mul_le_mul_of_nonneg_right (le_max_right 0 (3*B-A)) hy).trans
    (mul_le_of_le_one_right (le_max_left _ _) hy')
   linarith only[hu,mul_le_mul_of_nonneg_right h ha]
lemma square(hx:x≤1)(hy:0≤y)(hy':y≤1)(hg:g≤1)
  (h:4*x+y≤1+4*g)(ha:0≤A)(hb:0≤B):
  A*x+B*y≤B+A*g+max 0 (A-4*B)*min (1-g) (1/4):=by
 rcases le_total x g with h₁|h₁
 · have hp:0≤ min (1-g) (1/4):=le_min (by linarith) (by norm_num)
   linarith only[mul_le_mul_of_nonneg_left h₁ ha,mul_le_of_le_one_right hb hy',
    mul_nonneg (le_max_left 0 (A-4*B)) hp]
 · have hp:x-g≤ min (1-g) (1/4):=le_min (by linarith) (by linarith)
   have hu:=(mul_le_mul_of_nonneg_right (le_max_right 0 (A-4*B)) (sub_nonneg.mpr h₁)).trans
    (mul_le_mul_of_nonneg_left hp (le_max_left _ _))
   linarith only[hu,mul_le_mul_of_nonneg_right h hb]
lemma plane{d:ℕ}(hd:d=2∨d=3)(hX:0<x₀)(hY:0<y₀)
  (hm:0≤ m)(hx:0≤x)(hy:0≤y)(hz:0≤z)
  (hh:m^d*x₀*y₀≤x*y*z^d):
  ((d:ℚ)+2)*m≤ m*x/x₀+m*y/y₀+(d:ℚ)*z:=by
 have hw:m^2*m^d≤(m*x/x₀)*(m*y/y₀)*z^d:=by
  field_simp
  linarith only[mul_le_mul_of_nonneg_left hh (sq_nonneg m)]
 have ha:0≤ m*x/x₀:=by positivity
 have hb:0≤ m*y/y₀:=by positivity
 rcases hd with rfl|rfl
 · norm_num
   by_contra! h
   have ht:=pow_lt_pow_left₀ h (by positivity) (by decide:(4:ℕ)≠0)
   linarith only[ht,hw,nee ha hb hz]
 · norm_num
   by_contra! h
   have ht:=pow_lt_pow_left₀ h (by positivity) (by decide:(5:ℕ)≠0)
   linarith only[ht,hw,neE ha hb hz]
/-- A supporting plane for a motion layer, using either two or three copies
    of the second residual divided by the first. -/
lemma support{d:ℕ}(hd:d=2∨d=3)(hX:0<x₀)(hY:0<y₀)
  (hm:0≤ m)(hx:0<x)(hy:0≤y)(hr:0≤r)
  (ht:0<T)(hk:0<k)
  (ad3:(max 0 (L-a*(1-x)))^2≤T^2*(x^2-r))
  (hρ:m^d*x₀*y₀≤ρ)(hv:ρ≤x*y*(r/x)^d)
  (ha:(d:ℚ)*ney a T k+T*m/x₀≤2*d*k*A)
  (hb:T*m/y₀≤2*d*k*B):
  2*d*k*(L-a)+((d:ℚ)+2)*T*m≤2*d*k*(A*x+B*y):=by
 have hh:=plane hd hX hY hm hx.le hy (div_nonneg hr hx.le) (hρ.trans hv)
 have hh':=mul_le_mul_of_nonneg_left hh ht.le
 rw[mul_add,mul_add,show T*(m*x/x₀)=T*m/x₀*x by ring,
   show T*(m*y/y₀)=T*m/y₀*y by ring] at hh'
 have h₀:=neC ht hk.le hx ad3
 linarith only[hh',mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) d),
  mul_le_mul_of_nonneg_right ha hx.le,mul_le_mul_of_nonneg_right hb hy]
end
end
section
/-- The old lower witness may stop working as the cutoff increases.
    The high-end charge must be tested at the cutoff used for selection. -/
structure Choice(n:ℕ) (W:ℕ→ℚ→ Prop) (hEN:ℕ→ Prop)
  (q:ℕ→ℚ)(j g:ℕ):Prop where
 inside:j<n
 aih:g=j∨g=j+1
 old:W j (q j)
 good:hEN g
 vnQ:¬W g (q (j+1))
theorem choose{n:ℕ}{W:ℕ→ℚ→ Prop}{hEN:ℕ→ Prop}{q:ℕ→ℚ}
  (hn:0<n)(hw:W 0 (q 0))(h₀:hEN 0)
  (advance:∀i,i+1<n→ W i (q i)→hEN i→ W i (q (i+1))→hEN (i+1))
  (halt:∀i,i+1=n→ W i (q i)→hEN i→ ¬W i (q (i+1))):
  ∃j g,Choice n W hEN q j g:=by
 classical
 by_contra h
 have step (i:ℕ) (hi:i<n) (a:W i (q i)) (b:hEN i):
   W i (q (i+1)):=by
  by_contra hn
  exact h ⟨i,i,hi,Or.inl rfl,a,b,hn⟩
 have aL8 (i:ℕ) (hi:i<n):W i (q i)∧hEN i:=by
  induction i with
  | zero=>exact⟨hw,h₀⟩
  | succ i ih=>
   have lt:i<n:=by omega
   obtain⟨a,b⟩:=ih lt
   have c:=advance i hi a b (step i lt a b)
   refine⟨?_,c⟩
   by_contra hn
   exact h ⟨i,i+1,lt,Or.inr rfl,a,c,hn⟩
 obtain⟨a,b⟩:=aL8 (n-1) (by omega)
 exact halt (n-1) (by omega) a b (step _ (by omega) a b)
/-- When a cutoff moves, the pressure used for movement is the previous
    witness. Child charges use the actual selected cutoff. -/
theorem Choice.bound{n j g:ℕ}{W:ℕ→ℚ→ Prop}{hEN:ℕ→ Prop}{q:ℕ→ℚ}
  (h:Choice n W hEN q j g)
  (down:∀{x y:ℚ},x≤y→ W g y→ W g x)
  {x:ℚ}(hx:W g x):x<q (j+1):=
 lt_of_not_ge (fun hu=>h.vnQ (down hu hx))
end
end ahk.Certificate.aj0
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
open ahk.Certificate
variable{N:Net Ω (Fin 5)}{C G:ℕ}{E m z s c b x y:ℚ}{rows:aeP m}
variable{p:Projection}
local notation "unitC" => baw.avW.factor
local instance vmP:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
theorem Projection.vcj.weaken(hw:p.vcj N C rows z s c b y)
  (hs:0<s)(hc:0<c)(h:x≤y):p.vcj N C rows z s c b x:=
 fun i hi hr j d hj he hd hu=>
  (hw i hi hr j d hj he hd hu).weaken (sub_pos.mpr hu) hs hc h
theorem Projection.rSA.weaken(hw:p.rSA N C rows z s c b y)
  (hs:0<s)(hc:0<c)(h:x≤y):p.rSA N C rows z s c b x:=by
 refine⟨hw.old.weaken hs hc h,fun hx=> ?_⟩
 obtain⟨d,hd⟩:=hw.real (hx.trans_le h)
 exact⟨d,h.trans hd⟩
theorem n4O.weaken(hw:n4O N C rows z s c b y)
  (hs:0<s)(hc:0<c)(h:x≤y):n4O N C rows z s c b x:=
 hw.imp (fun a=>a.weaken hs hc h) (fun a=>a.weaken hs hc h)
theorem n4O.empty(hs:0<s)(hc:0<c)(hb:0≤b):
  n4O N C rows z s c b 0:=
 Or.inl ⟨(fun _ _ _ _ _ _ _ hd hu=> .empty hd.four (sub_pos.mpr hu) hs hc hb),
  fun hq=>(lt_irrefl _ hq).elim⟩
theorem n4O.row(hw:n4O N C rows z s c b x)
  (hL:Focus N hHf.π fyS (adu hHf.o baw.avW.baD.aEO) (unitC C) 4 rows)
  (hR:Focus N idy.π fyS (adu idy.o baw.avW.baD.aEO) (unitC C) 4 rows)
  (i:ℕ)(hi:i<rows.n)(hr:0<rows.R i)(hu:z<rows.level i):
  ∃P:j3K (rows.R i),P.j3N (rows.level i-z) s c b x:=by
 rcases hw with hw|hw
 · obtain⟨j,d,hj,he,hd⟩:=hL.axa i hi hr
   exact⟨hd.four,hw.old i hi hr j d hj he hd hu⟩
 obtain⟨j,d,hj,he,hd⟩:=hR.axa i hi hr
 exact⟨hd.four,hw.old i hi hr j d hj he hd hu⟩
def vkg(N:Net Ω (Fin 5))(C:ℕ){m:ℚ}(rows:aeP m)(z b:ℚ)
  (s c:ℕ→ℚ)(i:ℕ)(x:ℚ):=n4O N C rows z (s i) (c i) b x
variable{qs gap cap:ℕ→ℚ}{n j g:ℕ}{hEN:ℕ→ Prop}
theorem vnS(hn:0<n)(h₀:qs 0=0)
  (hg:0<gap 0)(hc:0<cap 0)(hb:0≤b)(hfirst:hEN 0)
  (advance:∀i,i+1<n→n4O N C rows z (gap i) (cap i) b (qs i)→hEN i →
   n4O N C rows z (gap i) (cap i) b (qs (i+1))→hEN (i+1))
  (halt:∀i,i+1=n→n4O N C rows z (gap i) (cap i) b (qs i)→hEN i →
   ¬n4O N C rows z (gap i) (cap i) b (qs (i+1))):
  ∃i k,aj0.Choice n (vkg N C rows z b gap cap) hEN qs i k:=
 aj0.choose hn (by rw[h₀];exact n4O.empty hg hc hb) hfirst advance halt
/-- The actual payments need not give the movement witness. This inequality
    applies independently to both panes, even when the selected gate changes. -/
theorem voj{ι:Type}{U:Finset ι}{M:ι→Ideal R}
  {d:ι→ℕ}{t:ι→ℚ}
  (h:aj0.Choice n (vkg N C rows z b gap cap) hEN qs j g)
  (hpane:p=hHf∨p=idy)
  (hF:Focus N p.π fyS (adu p.o baw.avW.baD.aEO) (unitC C) 4 rows)
  (q:bbV N G C)(hs:kCp G C E)(hsg:0<gap g)
  (hcg:0<cap g)(hcs:cap g≤gap g)(hb:0≤b)
  (hmon:cap j≤cap g)
  (hn:∀i∈U, ∀k∈U,M i≤M k→i=k)
  (hp:∀i∈U,Child (M i) (d i))
  (ht:∀i∈U,hHr N C (M i) (d i) z (gap g) b (t i))
  (hl:∀i∈U,0≤t i)(hr:∀i∈U,t i≤cap j):
  (∑i∈U,p.cfa E b (t i) (M i) (d i))<qs (j+1):=by
 have hw:=p.vcl q hs hsg hcg hcs hb hF hn hp ht hl (fun i hi=>(hr i hi).trans hmon)
 apply h.bound (fun {_ _} h₁ h₂=>n4O.weaken h₂ hsg hcg h₁)
 rcases hpane with rfl|rfl
 · exact Or.inl hw
 exact Or.inr hw
end ahk.Geo
end
namespace ahk.j3K
variable{R u s b Q q ρ x p p₂ p₃ δ:ℚ}(P:j3K R)
theorem skC(hP:P.j3N u s δ b Q)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hb:0<b)(hq:0<q)(hQ:q≤Q)(hρ:0≤ρ)(hR:ρ<R)
  (hx:s≤x)(hu:x<u)(hp:0≤p)
  (h₂:p₂^3≤p^2*ρ)(h₃:p₃^3≤p*ρ^2)
  (ht:pO5 ((s+b)/(x+b)) ((δ+b)/(x+b)) (b/(x+b)) p p₂ p₃ ρ ≤
   q*x*s):P.r₁<p:=by
 by_contra! hle
 have hsu:=hx.trans_lt hu
 have hx':=hs.trans_le hx
 have hu':=hx'.trans hu
 have hc:=hδ
 have hd:=(hδs).trans hx
 unfold j3N at hP
 rw[min_eq_right hsu.le,min_eq_right (hd.trans hu.le),ite_eq_right hsu.not_ge] at hP
 have hxb:0<x+b:=by positivity
 have ha:(s+b)/(x+b)≤1:=(div_le_one hxb).mpr (by gcongr)
 have hd':(δ+b)/(x+b)≤1:=(div_le_one hxb).mpr (by gcongr)
 have hy:b/(x+b)≤1:=(div_le_one hxb).mpr (by linarith)
 have hra:=P.pO6 (a:=(s+b)/(x+b)) (d:=(δ+b)/(x+b)) (y:=b/(x+b))
  hρ hR hp hle h₂ h₃ (by positivity) ha (by positivity) hd'
  (by positivity) hy
 have hm:P.post ((s+b)/(u+b)) ((δ+b)/(u+b)) (b/(u+b)) ≤
   P.post ((s+b)/(x+b)) ((δ+b)/(x+b)) (b/(x+b)):=by
  have h₁:=sub_nonneg.mpr P.step₂
  have h₂':=sub_nonneg.mpr P.step₃
  have h₃':=sub_nonneg.mpr P.step₄
  unfold post
  gcongr
 apply(hP.trans (hm.trans (hra.trans ht))).not_gt
 calc
  q*x*s<q*u*s:=by gcongr
  _≤Q*u*s:=by gcongr
  _=Q*u*s*δ/δ:=by field_simp
end ahk.j3K
namespace ahk.Certificate
section
open j3K
variable{n S s δ b v r x p p₂ p₃ i:ℕ}{R u Q:ℚ}
/-- All quantities use denominator S except for the pressure lower bound v/r
and the rank floor i/n. The target time is the starting time plus x/S. -/
def reu(n S s δ b v r x p p₂ p₃ i:ℕ):Prop:=
 let D:=x+b
 let A:=s+b
 let E:=δ+b
 s≤x∧p₂^3*n≤p^2*i*S∧p₃^3*n^2≤p*i^2*S^2 ∧
  r*S^2*n*D^3≤v*x*s*n*D^3+r*S*n*((x-s)*p*D^2+A*(x-δ)*p₂*D +
   A*E*x*p₃)+r*S^2*A*E*b*i
instance:Decidable (reu n S s δ b v r x p p₂ p₃ i):=by
 unfold reu
 infer_instance
private theorem vmS{n S s b v r x p p₂ p₃ i d:ℚ}
  (hn:0<n)(hS:0<S)(hr:0<r)(hD:0<x+b)
  (h:r*S^2*n*(x+b)^3≤v*x*s*n*(x+b)^3 +
   r*S*n*((x-s)*p*(x+b)^2+(s+b)*(x-d)*p₂*(x+b)+(s+b)*(d+b)*x*p₃) +
   r*S^2*(s+b)*(d+b)*b*i):
  pO5 ((s+b)/(x+b)) ((d+b)/(x+b)) (b/(x+b)) (p/S) (p₂/S) (p₃/S) (i/n) ≤
   v/r*(x/S)*(s/S):=by
 unfold pO5
 field_simp
 linarith only[h]
theorem reu.bound(hδs:δ≤ s)(hn:0<n)(hS:S=100000000)(hr:0<r)(hb:0<b)
  (h:reu n S s δ b v r x p p₂ p₃ i):
  rat S s≤rat S x ∧
  rat S p₂^3≤rat S p^2*aha n i ∧
  rat S p₃^3≤rat S p*aha n i^2 ∧
  pO5 ((rat S s+rat S b)/(rat S x+rat S b))
   ((rat S δ+rat S b)/(rat S x+rat S b)) (rat S b/(rat S x+rat S b))
   (rat S p) (rat S p₂) (rat S p₃) (aha n i)≤rat r v*rat S x*rat S s:=by
 obtain⟨hx,h₂,h₃,ht⟩:=h
 have hS₀:0<S:=by omega
 have hS':0<(S:ℚ):=by exact_mod_cast hS₀
 have hn':0<(n:ℚ):=by exact_mod_cast hn
 have hr':0<(r:ℚ):=by exact_mod_cast hr
 have hb':0<(b:ℚ):=by exact_mod_cast hb
 refine⟨(hKl hS₀).mpr hx,?_,?_,?_⟩
 · have ht':(p₂:ℚ)^3*n≤(p:ℚ)^2*i*S:=by exact_mod_cast h₂
   unfold rat aha
   field_simp
   linarith only[ht']
 · have ht':(p₃:ℚ)^3*n^2≤(p:ℚ)*i^2*S^2:=by exact_mod_cast h₃
   unfold rat aha
   field_simp
   linarith only[ht']
 · have hd:δ≤x:=hδs.trans hx
   unfold rat aha
   rw[←add_div,←add_div,←add_div,div_div_div_cancel_right₀ hS'.ne',
    div_div_div_cancel_right₀ hS'.ne',div_div_div_cancel_right₀ hS'.ne']
   apply vmS hn' hS' hr' (by positivity)
   rw[←Nat.cast_sub hx,←Nat.cast_sub hd]
   exact_mod_cast ht
theorem reu.sound(hδ:0<δ)(hδs:δ≤ s)(hn:0<n)(hS:S=100000000)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hb:0<b)(hr:0<r)(hv:0<v)
  (h:reu n S s δ b v r x p p₂ p₃ i)
  {P:j3K R}(hP:P.j3N u (rat S s) (rat S δ) (rat S b) Q)
  (hQ:rat r v≤Q)(hR:aha n i<R)(hu:rat S x<u):
  P.r₁<rat S p:=by
 have hS₀:0<S:=by omega
 obtain⟨hx,h₂,h₃,ht⟩:=reu.bound hδs hn hS hr hb h
 exact P.skC hP (hKp hS₀ hs) (hKp hS₀ hδ) ((hKl hS₀).mpr hδs) (hKp hS₀ hb) (hKp hr hv)
  hQ (hKq n i) hR hx hu (hG6 _ _) h₂ h₃ ht
end
section
variable {mode n S t s δ b v r z a T «X» p p₂ p₃ u l f i : ℕ}
variable{R Q w:ℚ}{P:j3K R}{U:Residual3 R}
def rrM (n S t s δ b v r «X» p p₂ p₃ i : ℕ) : Bool :=
 decide (S ≤ p ∨ t ≤ «X» ∧ 0 < v ∧ reu n S s δ b v r («X»-t) p p₂ p₃ i)
theorem rrM.sound(hn:0<n)(hS:S=100000000)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hb:0<b)(hr:0<r)
  (h : rrM n S t s δ b v r «X» p p₂ p₃ i = true)
  (hP:rat S t<w→ P.j3N (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
  (hQ : rat r v ≤ Q) (hR : aha n i < R) (hw : rat S «X» < w) :
  P.r₁≤rat S p:=by
 have hS₀:0<S:=by omega
 unfold rrM at h
 rcases of_decide_eq_true h with hp | ⟨ht,hv,hc⟩
 · exact P.bound.trans ((one_le_div (by exact_mod_cast hS₀:0<(S:ℚ))).mpr
    (by exact_mod_cast hp))
 have htw:rat S t<w:=((hKl hS₀).mpr ht).trans_lt hw
 exact(reu.sound hδ hδs hn hS hs hδ hδs hb hr hv hc (hP htw) hQ hR
  (by rw[rat_sub ht];linarith only[hw])).le
def vnW (n S t s δ b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
 decide (z ≤ «X») && rrM n S t s δ b v r «X» p p₂ p₃ i &&
  kBV n S a T («X»-z) p u l f i
def vnX (n S t s δ b v r z a T «X» p p₂ p₃ u l i : ℕ) : Bool :=
 decide (z ≤ «X») && rrM n S t s δ b v r «X» p p₂ p₃ i &&
  kBW n S a T («X»-z) p u l i
theorem vnW.sound(hn:0<n)(hS:S=100000000)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hb:0<b)(hr:0<r)
  (h : vnW n S t s δ b v r z a T «X» p p₂ p₃ u l f i = true)
  (hP:rat S t<w→ P.j3N (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
  (hQ:rat r v≤Q)(hR:aha n i<R)
  (hlink:R≤ min 1 (4*P.r₁-3*U.r₁)*U.r₃)
  (ad3:(max 0 (w-rat S z-rat S a*(1-U.r₁)))^2 ≤
   (rat S T)^2*(U.r₁^2-U.r₂)):
  w ≤ rat S «X» := by
 by_contra! hw
 simp only[vnW,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hp⟩,hm⟩:=h
 have hS₀:0<S:=by omega
 have hR₀:=(hKq n i).trans_lt hR
 have hcap:=rrM.sound hn hS hs hδ hδs hb hr hp hP hQ hR hw
 let y:=min 1 (4*P.r₁-3*U.r₁)
 have hy:0<y:=pos_of_mul_pos_left (hR₀.trans_le hlink) (U.pos₃ hR₀).le
 have hy₁:y≤1:=min_le_left ..
 have ha:3*U.r₁+y≤4*rat S p:=by
  have hd:y≤4*P.r₁-3*U.r₁:=min_le_right ..
  linarith only[hd,hcap]
 have hvol:U.r₁*R≤y*U.r₂^2:=by
  calc
   U.r₁*R≤U.r₁*(y*U.r₃):=mul_le_mul_of_nonneg_left hlink (U.pos₁ hR₀).le
   _=y*(U.r₁*U.r₃):=by ring
   _≤y*U.r₂^2:=mul_le_mul_of_nonneg_left U.hodge₂ hy.le
 have hlt:=kBV.sound hS₀ hn hm hR (U.pos₁ hR₀) hy (U.pos₂ hR₀).le
  hy₁ ha hvol ad3
 rw[rat_sub hz] at hlt
 linarith only[hlt,hw]
theorem vnX.sound(hn:0<n)(hS:S=100000000)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hb:0<b)(hr:0<r)
  (h : vnX n S t s δ b v r z a T «X» p p₂ p₃ u l i = true)
  (hP:rat S t<w→ P.j3N (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
  (hQ:rat r v≤Q)(hR:aha n i<R)
  (ad3:(max 0 (w-rat S z-rat S a*(1-P.r₁)))^2 ≤
   (rat S T)^2*(P.r₁^2-P.r₂)):
  w ≤ rat S «X» := by
 by_contra! hw
 simp only[vnX,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hp⟩,hm⟩:=h
 have hS₀:0<S:=by omega
 have hR₀:=(hKq n i).trans_lt hR
 have hcap:=rrM.sound hn hS hs hδ hδs hb hr hp hP hQ hR hw
 have hlt:=kBW.sound hS₀ hn hm hR (P.toResidual3.pos₁ hR₀)
  (P.toResidual3.pos₂ hR₀).le hcap (P.rank₂ hR₀) ad3
 rw[rat_sub hz] at hlt
 linarith only[hlt,hw]
def vnY (n S t s δ b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
 decide (z ≤ «X») && rrM n S t s δ b v r «X» p p₂ p₃ i &&
  kvq n S a T («X»-z) p u l f i
theorem vnY.sound{V:j3K R}(hn:0<n)(hS:S=100000000)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)
  (hb:0<b)(hr:0<r)
  (h : vnY n S t s δ b v r z a T «X» p p₂ p₃ u l f i = true)
  (hP:rat S t<w→ P.j3N (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
  (hQ:rat r v≤Q)(hR:aha n i<R)
  (hlink:R≤ min 1 (1+4*P.r₁-4*V.r₁)*V.r₄)
  (ad3:(max 0 (w-rat S z-rat S a*(1-V.r₁)))^2 ≤
   (rat S T)^2*(V.r₁^2-V.r₂)):
  w ≤ rat S «X» := by
 by_contra! hw
 simp only[vnY,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hz,hp⟩,hm⟩:=h
 have hS₀:0<S:=by omega
 have hR₀:=(hKq n i).trans_lt hR
 have hcap:=rrM.sound hn hS hs hδ hδs hb hr hp hP hQ hR hw
 let y:=min 1 (1+4*P.r₁-4*V.r₁)
 have hy:0<y:=pos_of_mul_pos_left (hR₀.trans_le hlink) (hR₀.le.trans V.rank₄)
 have hy₁:y≤1:=min_le_left ..
 have ha:4*V.r₁+y≤1+4*rat S p:=by
  have hd:y≤1+4*P.r₁-4*V.r₁:=min_le_right ..
  linarith only[hd,hcap]
 have h₁:=V.toResidual3.pos₁ hR₀
 have h₂:=V.toResidual3.pos₂ hR₀
 have h₃:=V.toResidual3.pos₃ hR₀
 have hvol:V.r₁^2*R≤y*V.r₂^3:=by
  calc
   _≤V.r₁^2*(y*V.r₄):=mul_le_mul_of_nonneg_left hlink (sq_nonneg _)
   _=y*(V.r₁^2*V.r₄):=by ring
   _≤y*V.r₂^3:=by
    apply mul_le_mul_of_nonneg_left _ hy.le
    apply le_of_mul_le_mul_left _ h₂
    calc
     _=V.r₁^2*(V.r₂*V.r₄):=by ring
     _≤V.r₁^2*V.r₃^2:=mul_le_mul_of_nonneg_left V.hodge₃ (sq_nonneg _)
     _=(V.r₁*V.r₃)^2:=by ring
     _≤(V.r₂^2)^2:=pow_le_pow_left₀ (mul_nonneg h₁.le h₃.le) V.hodge₂ _
     _=_:=by ring
 have hlt:=kvq.sound hS₀ hn hm hR h₁ hy h₂.le hy₁ ha hvol ad3
 rw[rat_sub hz] at hlt
 linarith only[hlt,hw]
def vnZ (mode n S t s δ b v r z a T «X» p p₂ p₃ u l f i : ℕ) : Bool :=
 if mode = 3 then vnW n S t s δ b v r z a T «X» p p₂ p₃ u l f i
 else if mode = 4 then vnX n S t s δ b v r z a T «X» p p₂ p₃ u l i
 else vnY n S t s δ b v r z a T «X» p p₂ p₃ u l f i
theorem vnZ.sound{a₀ z₀:ℚ}
  (hn:0<n)(hS:S=100000000)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0<b)(hr:0<r)
  (h : vnZ mode n S t s δ b v r z a T «X» p p₂ p₃ u l f i = true)
  (hP:rat S t<w→ P.j3N (w-rat S t) (rat S s) (rat S δ) (rat S b) Q)
  (hQ:rat r v≤Q)(hR:aha n i<R)
  (hlink:aeH.Alignment P mode U)
  (ha:a₀≤rat S a)(hz:z₀≤rat S z)
  (ad3:(max 0 (w-z₀-a₀*(1-U.r₁)))^2≤(rat S T)^2*(U.r₁^2-U.r₂)):
  w ≤ rat S «X» := by
 have hc:(max 0 (w-rat S z-rat S a*(1-U.r₁)))^2≤(rat S T)^2*(U.r₁^2-U.r₂):=by
  exact le_trans (pow_le_pow_left₀ (le_max_left _ _) (max_le_max le_rfl
   (sub_le_sub (sub_le_sub_left hz _) (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr U.bound)))) 2)
   ad3
 cases hlink with
 | base V hv=>exact vnW.sound hn hS hs hδ hδs hb hr h hP hQ hR hv hc
 | left=>exact vnX.sound hn hS hs hδ hδs hb hr h hP hQ hR hc
 | right V hv=>exact vnY.sound hn hS hs hδ hδs hb hr h hP hQ hR hv hc
end
end ahk.Certificate
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Certificate (rat hG6)
open ahk.Certificate.a9e
open scoped Classical
local notation "unitC" => baw.avW.factor
local instance vnR:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
variable{M C G:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}{rows:aeP (value M)}
variable{r i j:Bin}{l:List Bin}{p:Projection}
def Active(N:Net Ω (Fin 5))(C:ℕ){M:ℕ}(rows:aeP (value M))(r:Bin)(q:ℕ):=
 n4O N C rows (value 215000) (value r.gap) (value (r.stop-215000))
  (value 170000) (rat 200 q)
def aND(f:ℕ)(bins:List Bin)(k b:ℕ):Prop:=
 (k=1024∧b=f)∨ ∃r∈bins,0<r.k∧k=r.k∧b=r.fee
structure nXC(N:Net Ω (Fin 5)) (C:ℕ) {M:ℕ} (rows:aeP (value M))
  (ajC:ℕ→ℕ→ Prop)(bins:List Bin)(i j:Bin):Prop where
 row:i∈bins
 aTj:j∈bins
 valid:i.check=true
 valid':j.check=true
 gap:i.gap≤j.gap
 stop:i.stop≤j.stop
 aih:i=j∨i.hi=j.lo
 lower:Active N C rows i i.lo
 good:j3L rows ajC j.gap
 upper:¬Active N C rows j i.hi
lemma hFO(h:i.check=true):0<value i.gap ∧
  0<value (i.stop-215000)∧value (i.stop-215000)≤value 5196000 ∧
  value 5196000≤value i.gap:=by
 simp only[Bin.check,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨_,h₁,h₂,h₃⟩,_⟩:=h
 exact⟨Dual.val_pos (by omega),Dual.val_pos (by omega),Dual.val_le.mpr (by omega),Dual.val_le.mpr h₃⟩
lemma Active.witness(ha:Active N C rows r r.hi)(hr:r.check=true)
  (hL:Focus N hHf.π fyS (adu hHf.o baw.avW.baD.aEO) (unitC C) 4 rows)
  (hR:Focus N idy.π fyS (adu idy.o baw.avW.baD.aEO) (unitC C) 4 rows):
  Witness rows r:=by
 exact n4O.row ha hL hR
theorem n9Y{f:ℕ}(first:r.first M f=true)(rt:hJL M r l)
  (hL:Focus N hHf.π fyS (adu hHf.o baw.avW.baD.aEO) (unitC C) 4 rows)
  (hR:Focus N idy.π fyS (adu idy.o baw.avW.baD.aEO) (unitC C) 4 rows):
  ∃i j,nXC N C rows (aND f (r::l)) (r::l) i j:=by
 have all (a:Bin) (ha:a∈r::l):a.check=true:=by
  clear first
  induction rt with
  | last u ht=>
   obtain rfl:=List.mem_singleton.mp ha
   exact((Bool.and_eq_true _ _).mp ht).1
  | step u v l ht _ ih=>
   rcases List.mem_cons.mp ha with rfl|ha
   · exact((Bool.and_eq_true _ _).mp ht).1
   exact ih ha
 have init:Active N C rows r r.lo:=by
  obtain⟨hs,hc,_⟩:=hFO (all r (by simp))
  have hl:r.lo=0:=by
   simp only[Bin.first,decide_eq_true_eq] at first
   exact first.1
  unfold Active
  rw[hl,show rat 200 0=0 by norm_num[rat]]
  exact n4O.empty hs hc (Dual.gcn _)
 obtain⟨i,hi,j,hj,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩:=rt.select (A:=Active N C rows)
  (ajC:=aND f (r::l)) (fun a ha q=>q.witness (all a ha) hL hR)
  (fun a ha hk=>Or.inr ⟨a,ha,hk,rfl,rfl⟩) init
  ⟨1024,f,Or.inl ⟨rfl,rfl⟩,ahk.Certificate.a9e.start rows first⟩
 exact⟨i,j,hi,hj,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
theorem nXC.cfa{ajC:ℕ→ℕ→ Prop}(h:nXC N C rows ajC l i j)
  {ι:Type}{U:Finset ι}{F:ι→Ideal R}{d:ι→ℕ}{t:ι→ℚ}
  (hpane:p=hHf∨p=idy)
  (hF:Focus N p.π fyS (adu p.o baw.avW.baD.aEO) (unitC C) 4 rows)
  (q:bbV N G C)(hs:kCp G C E)
  (hn:∀a∈U, ∀k∈U,F a≤F k→a=k)
  (hp:∀a∈U,Child (F a) (d a))
  (ht:∀a∈U,hHr N C (F a) (d a) (value 215000) (value j.gap) (value 170000) (t a))
  (hl:∀a∈U,0≤t a)(hr:∀a∈U,t a≤value (i.stop-215000)):
  (∑a∈U,p.cfa E (value 170000) (t a) (F a) (d a))<rat 200 i.hi:=by
 obtain⟨hg,hc,h₁,h₂⟩:=hFO h.valid'
 have hmon:value (i.stop-215000)≤value (j.stop-215000):=
  Dual.val_le.mpr (Nat.sub_le_sub_right h.stop _)
 have hw:=p.vcl q hs hg hc (h₁.trans h₂) (Dual.gcn _) hF hn hp ht hl
  (fun a ha=>(hr a ha).trans hmon)
 by_contra! hu
 apply h.upper
 have hu':=hw.weaken hg hc hu
 rcases hpane with rfl|rfl
 · exact Or.inl hu'
 exact Or.inr hu'
end ahk.Geo
end
namespace ahk.Certificate.a9e
section
open Finset
section
/-- The length of a block and its exact untruncated charge. The same
    block can be clipped at several different cutoffs. -/
structure Block where
 len:ℕ
 cost:ℕ
def vkk(f:ℕ→ℕ)(z n:ℕ):=bbK n (fun i=>f (z+i))
def covered(f:ℕ→ℕ):ℕ→ List Block→Bool
 | _,[]=>true
 | z,b::t=>decide (vkk f z b.len=b.cost) && covered f (z+b.len) t
def length:List Block→ℕ
 | []=>0
 | b::t=>b.len+length t
def lKq(v:ℕ):List Block→ℕ
 | []=>0
 | b::t=>min (v*b.len) b.cost+lKq v t
theorem pvk{f:ℕ→ℕ}{bs:List Block}{z:ℕ}(v:ℕ)
  (h:covered f z bs=true):
  (∑i∈range (length bs),min v (f (z+i)))≤lKq v bs:=by
 induction bs generalizing z with
 | nil=>simp[length,lKq]
 | cons b t ih=>
  simp only[covered,Bool.and_eq_true,decide_eq_true_eq] at h
  rw[length,lKq,sum_range_add]
  refine Nat.add_le_add (le_min ?_ ?_) ?_
  · exact(sum_le_sum (s:=range b.len) (g:=fun _=>v)
     (fun i _=>min_le_left _ _)).trans (by simp[Nat.mul_comm])
  · rw[←h.1,vkk,bbL]
    exact sum_le_sum fun i _=>min_le_right ..
  · simpa only[Nat.add_assoc] using ih h.2
def denominator:ℕ:=92151602049024*3120000*276800
structure Shape where
 u:ℕ
 v:ℕ
 a:ℕ
 b:ℕ
def Shape.fits(p:Shape)(n:ℕ):Bool:=
 decide (n*p.u≤88021∧n*p.v≤28892∧n*p.a≤3119999∧n*p.b≤276799)
def boxes(d w:ℕ):ℕ:=
 let j:=(w+1)/2
 let k:=(d+1)/2
 if 2*j≤d then (j+1)^2*(d-j+1) else 2*(k+1)^2*(d+1-k+1)
def Shape.agE(p:Shape)(n:ℕ):ℕ:=
 boxes (88021-n*p.u) (28892-n*p.v)*((3119999-n*p.a+1)*(276799-n*p.b+1))
def Shape.cell(p:Shape)(i:ℕ):=6144*p.agE (i+1)
def Shape.sound(p:Shape)(t:List Block):Bool:=
 (!p.fits (length t+1)) && covered p.cell 0 t
def skw(t:List Block)(w:ℕ)(ajC:List (ℕ×ℕ)):Bool:=
 ajC.all fun q=>decide (100000000*w*lKq (q.1*denominator) t <
  1024*q.2*3*88024*denominator)
def aEj(p:Shape)(w:ℕ)(ajC:List (ℕ×ℕ)):Prop:=
 ∃n,p.fits (n+1)=false∧ ∀k f,(k,f)∈ajC →
  100000000*w*bbK n (fun i=>min (k*denominator) (6144*p.agE (i+1))) <
   1024*f*3*88024*denominator
theorem license{p:Shape}{t:List Block}{w:ℕ}{ajC:List (ℕ×ℕ)}
  (hs:p.sound t=true)(h:skw t w ajC=true):aEj p w ajC:=by
 simp only[Shape.sound,Bool.and_eq_true,Bool.not_eq_true'] at hs
 refine⟨length t,hs.1, ?_⟩
 intro k f hk
 have h₀:=of_decide_eq_true (List.all_eq_true.mp h (k,f) hk)
 have hv:=pvk (k*denominator) hs.2
 simp only[Nat.zero_add,Shape.cell] at hv
 rw[bbL]
 exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hv) h₀
/-- The extra degrees removed by the strengthened forced-factor argument. -/
def Shape.j95(n:ℕ):ℕ:=if 6500≤n then n-2 else 0
def Shape.pvn(p:Shape)(n:ℕ):Bool:=
 decide (n*p.u+Shape.j95 n≤88021∧n*p.v+Shape.j95 n≤28892 ∧
  n*p.a≤3119999∧n*p.b≤276799)
def Shape.pvo(p:Shape)(n:ℕ):ℕ:=
 boxes (88021-n*p.u-Shape.j95 n) (28892-n*p.v-Shape.j95 n) *
  ((3119999-n*p.a+1)*(276799-n*p.b+1))
def Shape.pvm(p:Shape)(i:ℕ):=6144*p.pvo (i+1)
def Shape.ouY(p:Shape)(t:List Block):Bool:=
 (!p.pvn (length t+1)) && covered p.pvm 0 t
def otZ(p:Shape)(w:ℕ)(ajC:List (ℕ×ℕ)):Prop:=
 ∃n,p.pvn (n+1)=false∧ ∀k f,(k,f)∈ajC →
  100000000*w*bbK n (fun i=>min (k*denominator) (6144*p.pvo (i+1))) <
   1024*f*3*88024*denominator
theorem ouX{p:Shape}{t:List Block}{w:ℕ}{ajC:List (ℕ×ℕ)}
  (hs:p.ouY t=true)(h:skw t w ajC=true):otZ p w ajC:=by
 simp only[Shape.ouY,Bool.and_eq_true,Bool.not_eq_true'] at hs
 refine⟨length t,hs.1, ?_⟩
 intro k f hk
 have h₀:=of_decide_eq_true (List.all_eq_true.mp h (k,f) hk)
 have hv:=pvk (k*denominator) hs.2
 simp only[Nat.zero_add,Shape.pvm] at hv
 rw[bbL]
 exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hv) h₀
end
section
variable{μ:ℚ}
theorem pvp(rows:aeP μ)(a:ℕ)(m L₀ W:ℕ)(cap:ℕ→ℚ)
  (hc:∀i,0≤cap i)
  (ha:∀i<rows.n,L₀+m*W≤ i→ rows.R i≤0)
  (hb:∀j< m, ∀i<rows.n,L₀+j*W≤ i→min (a:ℚ) (1024*rows.R i)≤cap j):
  (∑i∈range rows.n,min (a:ℚ) (1024*rows.R i))≤a*(L₀:ℚ)+(W:ℚ)*∑j∈range m,cap j:=by
 let f:=fun i=>if i<rows.n then min (a:ℚ) (1024*rows.R i) else 0
 have first: ∑i∈range rows.n,min (a:ℚ) (1024*rows.R i)≤ ∑i∈range (L₀+m*W),f i:=by
  rw[show(∑i∈range rows.n,min (a:ℚ) (1024*rows.R i))= ∑i∈range rows.n,f i from
   sum_congr rfl (fun i hi=>(if_pos (mem_range.mp hi)).symm)]
  rcases le_total rows.n (L₀+m*W) with h|h
  · apply sum_le_sum_of_subset_of_nonneg (range_mono h)
    intro i _ hi
    simp[f,mt mem_range.mpr hi]
  have hs:=sum_le_sum_of_subset_of_nonneg (f:=fun i=> -f i) (range_mono h) (by
   intro i hi hi'
   rw[neg_nonneg,show f i=min (a:ℚ) (1024*rows.R i) from if_pos (mem_range.mp hi)]
   exact(min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (ha _ (mem_range.mp hi) (le_of_not_gt (mt mem_range.mpr hi')))))
  simpa only[sum_neg_distrib,neg_le_neg_iff] using hs
 have aux (k:ℕ) (hk:k≤ m):
   ∑i∈range (L₀+k*W),f i≤a*(L₀:ℚ)+(W:ℚ)*∑j∈range k,cap j:=by
  induction k with
  | zero=>
   simp only[zero_mul,add_zero,sum_range_zero,mul_zero]
   calc
    _≤ ∑_∈range L₀,(a:ℚ):=by
     apply sum_le_sum
     intro i _
     unfold f
     split
     · exact min_le_left _ _
     exact Nat.cast_nonneg _
    _=_:=by simp[mul_comm]
  | succ k ih=>
   rw[Nat.succ_mul,←Nat.add_assoc,sum_range_add,sum_range_succ,mul_add,←add_assoc]
   refine add_le_add (ih (by omega)) ?_
   calc
    _≤ ∑_∈range W,cap k:=by
     apply sum_le_sum
     intro i _
     unfold f
     split
     · exact hb k hk _ ‹_› (Nat.le_add_right _ _)
     exact hc _
    _=_:=by simp
 exact first.trans (aux m le_rfl)
def clipped(a x:ℕ):=min (a*denominator) (6144*x)
def allowed(x:ℕ):ℚ:=6*(x:ℚ)/denominator
variable{M s w h:ℕ}{rows:aeP (value M)}{p:Shape}{ajC:List (ℕ×ℕ)}
def aNJ(ajC:List (ℕ×ℕ))(k f:ℕ):=(k,f)∈ajC
def vkf(rows:aeP (value M))(s h w:ℕ)(p:Shape):=
 ∀i<rows.n,0<rows.R i→ ∀j:ℕ,
  value (s+215100)*rows.scale+(j:ℚ)*(w*h:ℕ)<(i:ℚ)+1 →
  p.fits (j+1)=true∧rows.R i≤allowed (p.agE (j+1))
theorem aEj.nl8(ht:aEj p w ajC)(hh:0<h)
  (hs:rows.scale=(3*h*88024:ℕ))(hm:j3L rows (aNJ ajC) s)
  (hb:vkf rows s h w p):False:=by
 let z:=value (s+215100)
 have hz:0≤z:=hG6 _ _
 obtain⟨m,hf,hc⟩:=ht
 let L₀:= ⌊z*rows.scale⌋₊
 have hl:(L₀:ℚ)≤z*rows.scale:=Nat.floor_le (mul_nonneg hz rows.pos.le)
 have hu:z*rows.scale<(L₀:ℚ)+1:=Nat.lt_floor_add_one _
 have step (j i:ℕ) (hi:i<rows.n) (hr:0<rows.R i) (hx:L₀+j*(w*h)≤ i):=
  hb i hi hr j (by
   have hy:(L₀:ℚ)+j*(w*h:ℕ)≤ i:=by exact_mod_cast hx
   linarith only[hy,hu])
 have hd:0<(denominator:ℚ):=by exact_mod_cast (show 0<denominator by decide)
 obtain⟨a,b,hab,ht⟩:=hm
 change ((a:ℚ)*z+1024*((b:ℚ)/100000000))*rows.scale≤_ at ht
 let cost:=fun j=>clipped a (p.agE (j+1))
 have nn (j:ℕ):0≤(cost j:ℚ)/denominator:=by positivity
 have bound:=pvp rows a m L₀ (w*h) _ nn (by
  intro i hi hx
  exact le_of_not_gt fun hr=>Bool.false_ne_true (hf.symm.trans (step m i hi hr hx).1)) (by
  intro j _ i hi hx
  rcases le_or_gt (rows.R i) 0 with hr|hr
  · exact(min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) hr).trans (nn j))
  have h:=(step j i hi hr hx).2
  unfold allowed at h
  apply(le_div_iff₀ hd).mpr
  unfold cost clipped
  rw[Nat.cast_min,Nat.cast_mul,Nat.cast_mul,min_mul_of_nonneg _ _ hd.le]
  apply min_le_min le_rfl
  push_cast
  linarith only[(le_div_iff₀ hd).mp h])
 have he:=ht.trans bound
 rw[add_mul,mul_assoc] at he
 have hh₁:=le_of_add_le_add_left (he.trans
  (add_le_add_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)) _))
 rw[←sum_div,hs] at hh₁
 let S:=bbK m cost
 have hS: ∑j∈range m,(cost j:ℚ)=(S:ℚ):=by unfold S;rw[bbL,Nat.cast_sum]
 rw[hS,←mul_div_assoc _ (S:ℚ),le_div_iff₀ hd] at hh₁
 have good:100000000*(w:ℚ)*S<1024*(b:ℚ)*3*88024*denominator:=by
  exact_mod_cast (show 100000000*w*S<1024*b*3*88024*denominator from hc a b hab)
 push_cast at hh₁
 linarith only[hh₁,mul_lt_mul_of_pos_right good (show 0<(h:ℚ) by positivity)]
def vke(rows:aeP (value M))(s h w:ℕ)(p:Shape):=
 ∀i<rows.n,0<rows.R i→ ∀j:ℕ,
  value (s+215100)*rows.scale+(j:ℚ)*(w*h:ℕ)<(i:ℚ)+1 →
  p.pvn (j+1)=true∧rows.R i≤allowed (p.pvo (j+1))
theorem otZ.nl8(ht:otZ p w ajC)(hh:0<h)
  (hs:rows.scale=(3*h*88024:ℕ))(hm:j3L rows (aNJ ajC) s)
  (hb:vke rows s h w p):False:=by
 let z:=value (s+215100)
 have hz:0≤z:=hG6 _ _
 obtain⟨m,hf,hc⟩:=ht
 let L₀:= ⌊z*rows.scale⌋₊
 have hl:(L₀:ℚ)≤z*rows.scale:=Nat.floor_le (mul_nonneg hz rows.pos.le)
 have hu:z*rows.scale<(L₀:ℚ)+1:=Nat.lt_floor_add_one _
 have step (j i:ℕ) (hi:i<rows.n) (hr:0<rows.R i) (hx:L₀+j*(w*h)≤ i):=
  hb i hi hr j (by
   have hy:(L₀:ℚ)+j*(w*h:ℕ)≤ i:=by exact_mod_cast hx
   linarith only[hy,hu])
 have hd:0<(denominator:ℚ):=by exact_mod_cast (show 0<denominator by decide)
 obtain⟨a,b,hab,ht⟩:=hm
 change ((a:ℚ)*z+1024*((b:ℚ)/100000000))*rows.scale≤_ at ht
 let cost:=fun j=>clipped a (p.pvo (j+1))
 have nn (j:ℕ):0≤(cost j:ℚ)/denominator:=by positivity
 have bound:=pvp rows a m L₀ (w*h) _ nn (by
  intro i hi hx
  exact le_of_not_gt fun hr=>Bool.false_ne_true (hf.symm.trans (step m i hi hr hx).1)) (by
  intro j _ i hi hx
  rcases le_or_gt (rows.R i) 0 with hr|hr
  · exact(min_le_right _ _).trans ((mul_nonpos_of_nonneg_of_nonpos (by norm_num) hr).trans (nn j))
  have h:=(step j i hi hr hx).2
  unfold allowed at h
  apply(le_div_iff₀ hd).mpr
  unfold cost clipped
  rw[Nat.cast_min,Nat.cast_mul,Nat.cast_mul,min_mul_of_nonneg _ _ hd.le]
  apply min_le_min le_rfl
  push_cast
  linarith only[(le_div_iff₀ hd).mp h])
 have he:=ht.trans bound
 rw[add_mul,mul_assoc] at he
 have hh₁:=le_of_add_le_add_left (he.trans
  (add_le_add_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg a)) _))
 rw[←sum_div,hs] at hh₁
 let S:=bbK m cost
 have hS: ∑j∈range m,(cost j:ℚ)=(S:ℚ):=by unfold S;rw[bbL,Nat.cast_sum]
 rw[hS,←mul_div_assoc _ (S:ℚ),le_div_iff₀ hd] at hh₁
 have good:100000000*(w:ℚ)*S<1024*(b:ℚ)*3*88024*denominator:=by
  exact_mod_cast (show 100000000*w*S<1024*b*3*88024*denominator from hc a b hab)
 push_cast at hh₁
 linarith only[hh₁,mul_lt_mul_of_pos_right good (show 0<(h:ℚ) by positivity)]
end
end
section
def qsV:List (ℕ×ℕ):=(aaa.aap.gcQ 12 122 1918148 2704235 31 2014526 277 558023979 0x1932355326c8cd25daa0bd4e705b7c9ace1794f6ce8bcfd087a97c017333d3579bfdb836109c0862add41a07)
def qsW:List (ℕ×ℕ):=(aaa.aap.gcQ 10 164 2432840 2437314 45 1821683 247 449955948 0xac464a9dd34d8523afa3fd4ef5f5f6e2ad16107803126448fcabd213d8af9db41f5ae9bf)
def qsX:List (ℕ×ℕ):=(aaa.aap.gcQ 12 302 3707416 1287594 24 874737 180 166584240 0xc60456aa99fdab9d701941248e6b1b9ce87bf88d32da945219d97abedf5923eaa4b422c426f1e682f7)
def qsY:List (ℕ×ℕ):=[(425,4559917),(614,5459982),(770,5921720),(916,6149873),(1024,6199157)]
def hKK:Shape:=⟨154,0,0,0⟩
def vm5:List Block:=[⟨263,15509088748297107290456064000000⟩,⟨308,4672906010785329306402816000000⟩]
theorem ovp:hKK.sound vm5=true :=Kq
theorem vkO:aEj hKK 52 qsV:=license ovp Kq
theorem vlg:aEj hKK 53 qsW:=license ovp Kq
theorem vlI:aEj hKK 49 qsX:=license ovp Kq
theorem vl9:aEj hKK 34 qsY:=license ovp Kq
def a9q:Shape:=⟨122,12,0,0⟩
def vm6:List Block:=[⟨313,17051906347185036346785792000000⟩,⟨171,3636706712056271855419392000000⟩,⟨53,521964739658997291810816000000⟩,⟨12,163223370509599918522368000000⟩,⟨172,527133513649333450309632000000⟩]
theorem ovq:a9q.sound vm6=true :=Kq
theorem vkP:aEj a9q 52 qsV:=license ovq Kq
theorem vlh:aEj a9q 53 qsW:=license ovq Kq
theorem vlJ:aEj a9q 49 qsX:=license ovq Kq
theorem vma:aEj a9q 34 qsY:=license ovq Kq
def a9x:Shape:=⟨108,19,0,0⟩
def vnh:List Block:=[⟨341,17388426325606709397553152000000⟩,⟨157,2972323594029999818539008000000⟩,⟨317,1394253298696879051112448000000⟩]
theorem vnD:a9x.sound vnh=true :=Kq
theorem vk0:aEj a9x 52 qsV:=license vnD Kq
theorem vls:aEj a9x 53 qsW:=license vnD Kq
theorem vlU:aEj a9x 49 qsX:=license vnD Kq
theorem vmm:aEj a9x 34 qsY:=license vnD Kq
def ov7:Shape:=⟨99,22,0,0⟩
def vnp:List Block:=[⟨170,10943235678977509105336320000000⟩,⟨190,6811654952823528766832640000000⟩,⟨144,2578215680019023794274304000000⟩,⟨385,1567753210834028464177152000000⟩]
theorem vnJ:ov7.sound vnp=true :=Kq
theorem vk8:aEj ov7 52 qsV:=license vnJ Kq
theorem vlB:aEj ov7 53 qsW:=license vnJ Kq
theorem vl2:aEj ov7 49 qsX:=license vnJ Kq
theorem vmu:aEj ov7 34 qsY:=license vnJ Kq
def ov8:Shape:=⟨94,24,0,0⟩
def vnq:List Block:=[⟨366,17747952260382463568117760000000⟩,⟨570,3997625948878938765262848000000⟩]
theorem vnK:ov8.sound vnq=true :=Kq
theorem vk9:aEj ov8 52 qsV:=license vnK Kq
theorem vlC:aEj ov8 53 qsW:=license vnK Kq
theorem vl3:aEj ov8 49 qsX:=license vnK Kq
theorem vmv:aEj ov8 34 qsY:=license vnK Kq
def ov9:Shape:=⟨90,25,0,0⟩
def vnr:List Block:=[⟨178,11271503801152137636347904000000⟩,⟨193,6581312560505209205293056000000⟩,⟨607,3956989531095703022469120000000⟩]
theorem vnL:ov9.sound vnr=true :=Kq
theorem vla:aEj ov9 52 qsV:=license vnL Kq
theorem vlD:aEj ov9 53 qsW:=license vnL Kq
theorem vl4:aEj ov9 49 qsX:=license vnL Kq
theorem vmw:aEj ov9 34 qsY:=license vnL Kq
def owa:Shape:=⟨85,26,0,0⟩
def vns:List Block:=[⟨178,11278147318736195791355904000000⟩,⟨194,6625851278589817666928640000000⟩,⟨133,2286772333109626741456896000000⟩,⟨459,1744780937180111588818944000000⟩,⟨71,1868828152792092770304000000⟩]
theorem vnM:owa.sound vns=true :=Kq
theorem vlb:aEj owa 52 qsV:=license vnM Kq
theorem vlE:aEj owa 53 qsW:=license vnM Kq
theorem vl5:aEj owa 49 qsX:=license vnM Kq
theorem vmx:aEj owa 34 qsY:=license vnM Kq
def owb:Shape:=⟨81,27,0,0⟩
def vnt:List Block:=[⟨191,11872251244555678034952192000000⟩,⟨222,6863331101722730125590528000000⟩,⟨556,3154474919287661700317184000000⟩,⟨101,2116179307745388527616000000⟩]
theorem vnN:owb.sound vnt=true :=Kq
theorem vlc:aEj owb 52 qsV:=license vnN Kq
theorem vlF:aEj owb 53 qsW:=license vnN Kq
theorem vl6:aEj owb 49 qsX:=license vnN Kq
theorem vmy:aEj owb 34 qsY:=license vnN Kq
def owc:Shape:=⟨76,28,0,0⟩
def vnu:List Block:=[⟨178,11275112450549952082870272000000⟩,⟨194,6617020391962154355916800000000⟩,⟨132,2266523102396220856860672000000⟩,⟨454,1733734516009628431024128000000⟩,⟨73,1785592897578487775232000000⟩]
theorem vnO:owc.sound vnu=true :=Kq
theorem vld:aEj owc 52 qsV:=license vnO Kq
theorem vlG:aEj owc 53 qsW:=license vnO Kq
theorem vl7:aEj owc 49 qsX:=license vnO Kq
theorem vmz:aEj owc 34 qsY:=license vnO Kq
def owd:Shape:=⟨71,29,0,0⟩
def vnv:List Block:=[⟨178,11279427085033440538263552000000⟩,⟨194,6618709415662199470817280000000⟩,⟨565,3945860976530081766703104000000⟩,⟨59,1499617285450534748160000000⟩]
theorem vnP:owd.sound vnv=true :=Kq
theorem vlf:aEj owd 52 qsV:=license vnP Kq
theorem vlH:aEj owd 53 qsW:=license vnP Kq
theorem vl8:aEj owd 49 qsX:=license vnP Kq
theorem vmA:aEj owd 34 qsY:=license vnP Kq
def ovQ:Shape:=⟨62,30,0,0⟩
def vm7:List Block:=[⟨182,11526661477734225234886656000000⟩,⟨195,6655685539170839581163520000000⟩,⟨131,2254859073236376425594880000000⟩,⟨455,1657901197470246811729920000000⟩]
theorem vnw:ovQ.sound vm7=true :=Kq
theorem vkQ:aEj ovQ 52 qsV:=license vnw Kq
theorem vli:aEj ovQ 53 qsW:=license vnw Kq
theorem vlK:aEj ovQ 49 qsX:=license vnw Kq
theorem vmb:aEj ovQ 34 qsY:=license vnw Kq
def ovR:Shape:=⟨53,32,0,0⟩
def vm8:List Block:=[⟨361,17733249295799401358032896000000⟩,⟨541,3966549257269179706245120000000⟩]
theorem vnx:ovR.sound vm8=true :=Kq
theorem vkR:aEj ovR 52 qsV:=license vnx Kq
theorem vlj:aEj ovR 53 qsW:=license vnx Kq
theorem vlL:aEj ovR 49 qsX:=license vnx Kq
theorem vmc:aEj ovR 34 qsY:=license vnx Kq
def ovS:Shape:=⟨35,34,0,0⟩
def vm9:List Block:=[⟨353,17780561128419553494171648000000⟩,⟨496,4060871454827028903100416000000⟩]
theorem vny:ovS.sound vm9=true :=Kq
theorem vkS:aEj ovS 52 qsV:=license vny Kq
theorem vlk:aEj ovS 53 qsW:=license vny Kq
theorem vlM:aEj ovS 49 qsX:=license vny Kq
theorem vmd:aEj ovS 34 qsY:=license vny Kq
def ovT:Shape:=⟨0,38,0,0⟩
def vna:List Block:=[⟨335,17611343542070307811491840000000⟩,⟨425,4013916048900355601203200000000⟩]
theorem vnz:ovT.sound vna=true :=Kq
theorem vkT:aEj ovT 52 qsV:=license vnz Kq
theorem vll:aEj ovT 53 qsW:=license vnz Kq
theorem vlN:aEj ovT 49 qsX:=license vnz Kq
theorem vme:aEj ovT 34 qsY:=license vnz Kq
def ovU:Shape:=⟨6,1,0,0⟩
def vnb:List Block:=[⟨192,15428967287483462854901760000000⟩,⟨116,9115186657335121818943488000000⟩,⟨76,5888648741794220451299328000000⟩,⟨86,6584532441300645093310464000000⟩,⟨7,532282877398555281063936000000⟩,⟨56,4238444751917157502156800000000⟩,⟨22,1655497872969653385953280000000⟩,⟨21,1575206111961800989212672000000⟩,⟨181,13374134742604393268379648000000⟩,⟨11,801159025945164594020352000000⟩,⟨47,3408242921495779520544768000000⟩,⟨7,505545532403155860455424000000⟩,⟨7,505016440140256965033984000000⟩,⟨131,9352960155906071819452416000000⟩,⟨2,141357309046945236910080000000⟩,⟨67,4710668311217845427503104000000⟩,⟨120,8317318705972549213224960000000⟩,⟨3,205974085308276346454016000000⟩,⟨141,9574106820542625780596736000000⟩,⟨51,3411787544618673320755200000000⟩,⟨25,1662583988516847585067008000000⟩,⟨16,1060656501811963811069952000000⟩,⟨22,1454083620381828513792000000000⟩,⟨109,7130892481998401581350912000000⟩,⟨20,1295216829893956369121280000000⟩,⟨43,2770929383973296483598336000000⟩,⟨55,3516874728632778381852672000000⟩,⟨31,1968778065448182947512320000000⟩,⟨8,506500300057363076874240000000⟩,⟨8,505856788377036342165504000000⟩,⟨40,2519648553262890363125760000000⟩,⟨7,439288275929849969246208000000⟩,⟨1,62717811804560014442496000000⟩,⟨32,2001628709566229728198656000000⟩,⟨32,1991419319681568479379456000000⟩,⟨32,1981241407581495566008320000000⟩,⟨48,2952847270877964691046400000000⟩,⟨32,1955934041411076772331520000000⟩,⟨15,913374335284288025001984000000⟩,⟨1,60815191895893420277760000000⟩,⟨25,1517139459508069028855808000000⟩,⟨49,2955858371521281820459008000000⟩,⟨49,2932453372458368906035200000000⟩,⟨49,2909168090617226408755200000000⟩,⟨8,472761978397193618325504000000⟩,⟨11,649037871593006856929280000000⟩,⟨23,1353319301739643379122176000000⟩,⟨50,2924464849296307008307200000000⟩,⟨8,465691898771145479946240000000⟩,⟨25,1451344405668424829632512000000⟩,⟨33,1906656176968842259464192000000⟩,⟨42,2411685998300315185053696000000⟩,⟨11,628868296098974835671040000000⟩,⟨65,3692742048243122050695168000000⟩,⟨51,2869579307353063165526016000000⟩,⟨51,2845273857474476727336960000000⟩,⟨25,1385897967505045148663808000000⟩,⟨9,497505916573784065179648000000⟩,⟨18,992756901806741315911680000000⟩,⟨34,1867034604273612910755840000000⟩,⟨9,492427871635350447194112000000⟩,⟨69,3750560915526715546533888000000⟩,⟨52,2797716504804290238873600000000⟩,⟨1,53558894377392943398912000000⟩,⟨79,4202624575963959172005888000000⟩,⟨8,422433733845402318274560000000⟩,⟨105,5491118414111517676929024000000⟩,⟨2,103634778874790718996480000000⟩,⟨135,6913235355597789578919936000000⟩,⟨36,1816358930433376274350080000000⟩,⟨19,954049972249410681176064000000⟩,⟨146,7226231469792412036497408000000⟩,⟨46,2238577590719624753184768000000⟩,⟨84,4041081446605789905027072000000⟩,⟨28,1333673634198194890997760000000⟩,⟨80,3773952224997588043038720000000⟩,⟨129,5972410353787259312406528000000⟩,⟨63,2866503931047401152315392000000⟩,⟨92,4127359918432166778765312000000⟩,⟨100,4408010590989817951027200000000⟩,⟨192,8238016491374230697410560000000⟩,⟨66,2764250044905402259734528000000⟩,⟨126,5182542697596681170976768000000⟩,⟨59,2384428850919649734819840000000⟩,⟨133,5277210923696578258010112000000⟩,⟨192,7382498099527349446901760000000⟩,⟨192,7109308229046132856061952000000⟩,⟨16,580295995753991019429888000000⟩,⟨176,6261714679229272264015872000000⟩,⟨115,3972506036968142016086016000000⟩,⟨45,1529193779709741620527104000000⟩,⟨32,1078846132471542155575296000000⟩,⟨192,6324854563355305445425152000000⟩,⟨192,6074877029411587306291200000000⟩,⟨192,5830553859128956437921792000000⟩,⟨192,5591825564318097903452160000000⟩,⟨3,85508723035313734680576000000⟩,⟨189,5273123933754383031336960000000⟩,⟨192,5130915648354438088753152000000⟩,⟨192,4908615050823006934794240000000⟩,⟨165,4044815758699796845559808000000⟩,⟨27,646855617306291521716224000000⟩,⟨192,4480025135714367449333760000000⟩,⟨192,4273616841758529244102656000000⟩,⟨192,4072387005949258814717952000000⟩,⟨192,3876276140097241224314880000000⟩,⟨192,3685224756013161536028672000000⟩,⟨192,3499173365507704812994560000000⟩,⟨192,3318062480391556118347776000000⟩,⟨192,3141832612475400515223552000000⟩,⟨192,2970424273569923066757120000000⟩,⟨192,2803777975485808836083712000000⟩,⟨192,2641834230033742886338560000000⟩,⟨69,910746655197622047866880000000⟩,⟨123,1573786893826788232790016000000⟩,⟨192,2331816444268496082173952000000⟩,⟨192,2183623427576685354024960000000⟩,⟨192,2039895010759663159345152000000⟩,⟨147,1467395478779216987160576000000⟩,⟨45,433176226848897574109184000000⟩,⟨192,1765594023992724622934016000000⟩,⟨192,1634902477664178407473152000000⟩,⟨192,1508437578453160978022400000000⟩,⟨192,1386139838170357397716992000000⟩,⟨192,1267949768626452729692160000000⟩,⟨192,1153807881632132037083136000000⟩,⟨192,1043654688998080383025152000000⟩,⟨192,937430702534982830653440000000⟩,⟨192,835076434053524443103232000000⟩,⟨192,736532395364390283509760000000⟩,⟨192,888949462944125458317312000000⟩,⟨192,1048679984157641939091456000000⟩,⟨192,838512670457577439494144000000⟩,⟨192,658499784720824175427584000000⟩,⟨192,506305063512468262748160000000⟩,⟨192,379592243397595817312256000000⟩,⟨192,276025060941292954976256000000⟩,⟨192,193267252708645791596544000000⟩,⟨192,128982555264740443029504000000⟩,⟨192,80834705174663025131520000000⟩,⟨192,46487439003499653758976000000⟩,⟨192,23604493316336444768256000000⟩,⟨192,9849604678259514015744000000⟩,⟨192,2886509654354977357824000000⟩,⟨192,378944809708950650880000000⟩,⟨78,2673969712933109760000000⟩]
theorem vnA:ovU.sound vnb=true :=Kq
theorem vkU:aEj ovU 3 qsV:=license vnA Kq
theorem vlm:aEj ovU 3 qsW:=license vnA Kq
theorem vlO:aEj ovU 3 qsX:=license vnA Kq
theorem vmf:aEj ovU 3 qsY:=license vnA Kq
def ovV:Shape:=⟨4,1,0,8⟩
def vnc:List Block:=[⟨192,15426658947804492255020974080000⟩,⟨113,8878305026084417790887854080000⟩,⟨79,6119748763909640411928330240000⟩,⟨82,6277000450568919740779069440000⟩,⟨7,532319484377637362616238080000⟩,⟨57,4314052124442378976816005120000⟩,⟨21,1580202532909964902166691840000⟩,⟨25,1874761684035476337855037440000⟩,⟨177,13075158003200036334930493440000⟩,⟨15,1092226002924671979025858560000⟩,⟨43,3117462414630872199124746240000⟩,⟨8,577774053939821864642150400000⟩,⟨7,504980268143882818470543360000⟩,⟨133,9494195347806715679995330560000⟩,⟨1,70663334417598928807526400000⟩,⟨67,4710324905963630166131343360000⟩,⟨120,8317679961590816677216911360000⟩,⟨5,343284927070901915560181760000⟩,⟨141,9573646572026166477056901120000⟩,⟨51,3412260681280917148296806400000⟩,⟨27,1795713143826801812750991360000⟩,⟨16,1060615495837572364715950080000⟩,⟨23,1520068411140295071207260160000⟩,⟨110,7195880668354980244598292480000⟩,⟨16,1036531036222031705265930240000⟩,⟨48,3094240068548154317891174400000⟩,⟨56,3580973014932494112215531520000⟩,⟨33,2095683489973901594198016000000⟩,⟨8,506426766220050130678579200000⟩,⟨8,505796846328615171037593600000⟩,⟨39,2456755915518092860973383680000⟩,⟨1,62799800919253018544701440000⟩,⟨8,502029491957883829766062080000⟩,⟨33,2064260318990888722067619840000⟩,⟨33,2053655400006047611669708800000⟩,⟨32,1981327896417798831829155840000⟩,⟨50,3076017035660411900225126400000⟩,⟨33,2016995302368420913081221120000⟩,⟨2,121906686352008072438743040000⟩,⟨15,913082081924574243575562240000⟩,⟨25,1517021161686462453952020480000⟩,⟨50,3016195403459715680462438400000⟩,⟨51,3052120887767488625710202880000⟩,⟨50,2968491568033226480969318400000⟩,⟨1,59128627185757761023508480000⟩,⟨8,472707948679249926849822720000⟩,⟨34,2002337239565327469694156800000⟩,⟨51,2983328377206538419398246400000⟩,⟨9,523962933291933698194145280000⟩,⟨26,1509470061202173696532807680000⟩,⟨35,2022139290097672755609600000000⟩,⟨29,1666957965127860768567459840000⟩,⟨14,801982515509324777190850560000⟩,⟨79,4491991507073422718565089280000⟩,⟨52,2925884588484290362579353600000⟩,⟨47,2623610738716762618755809280000⟩,⟨7,389058964017800992724090880000⟩,⟨36,1993953353313196785779343360000⟩,⟨18,992647334035075076637327360000⟩,⟨36,1976666882076731134889164800000⟩,⟨8,437700921153193620209664000000⟩,⟨73,3967962450319005754251018240000⟩,⟨14,755632431026427818315612160000⟩,⟨41,2203076399891743578335477760000⟩,⟨82,4362337925985858504747909120000⟩,⟨10,528017417462580172742983680000⟩,⟨59,3097817872623122906913177600000⟩,⟨52,2705613988954797516033884160000⟩,⟨140,7170624883488862811974533120000⟩,⟨2,101245383768055010269593600000⟩,⟨38,1917328405490789526963486720000⟩,⟨152,7549904838992471652866457600000⟩,⟨23,1125923492144683410330746880000⟩,⟨138,6665620946721918903425433600000⟩,⟨30,1428812018007056773247139840000⟩,⟨1,47501789656014773865676800000⟩,⟨192,8974267930696716052542259200000⟩,⟨29,1330401717973491528216084480000⟩,⟨163,7357197006471515549498081280000⟩,⟨3,133507185609610270510940160000⟩,⟨189,8274235326132082578837995520000⟩,⟨192,8134592016828500880780165120000⟩,⟨7,291499300658841256997683200000⟩,⟨185,7576541503562899028713144320000⟩,⟨15,603656697376831386581729280000⟩,⟨177,7004326581335470391631544320000⟩,⟨192,7354314685365657672729231360000⟩,⟨192,7106931109521861884069806080000⟩,⟨26,943718270545606443561123840000⟩,⟨166,5922011206249943483854356480000⟩,⟨159,5507445547908206417915412480000⟩,⟨33,1123162005167732500400701440000⟩,⟨17,575956990976615328472104960000⟩,⟨175,5825506953550212244218839040000⟩,⟨192,6178198097586596206828584960000⟩,⟨192,5960710298968206737387028480000⟩,⟨192,5748901675659202681393643520000⟩,⟨165,4775491603474378747084800000000⟩,⟨27,767182591447330409160376320000⟩,⟨192,5341930664292432879707750400000⟩,⟨192,5146574731582662169916866560000⟩,⟨192,4956510884878266945377402880000⟩,⟨192,4771644452539698724963614720000⟩,⟨71,1718718430044388412644392960000⟩,⟨121,2873163173157602215274741760000⟩,⟨192,4417129345774757373856972800000⟩,⟨192,4247295529442195282759516160000⟩,⟨192,4082288843663082274978529280000⟩,⟨192,3922018818170777871235153920000⟩,⟨192,3766395822973223192619909120000⟩,⟨192,3615331068352940960592691200000⟩,⟨192,3468736604867035496982773760000⟩,⟨192,3326525323347192723988807680000⟩,⟨192,3188610954899680164178821120000⟩,⟨192,3054908070905346940490219520000⟩,⟨192,2925332083019623776229785600000⟩,⟨192,2799799243172522995073679360000⟩,⟨192,2678226643568638521067438080000⟩,⟨187,2495313010917652544484802560000⟩,⟨5,65219205769493334141173760000⟩,⟨192,2446634735281802192533585920000⟩,⟨192,2336453812380946187943936000000⟩,⟨192,2229909901287498190380072960000⟩,⟨192,2126924295578960125734420480000⟩,⟨192,2027419129107415520268779520000⟩,⟨192,1931317375999529500614328320000⟩,⟨42,409994715314379195953971200000⟩,⟨150,1428548135342169597817651200000⟩,⟨192,1749020207754301727110594560000⟩,⟨192,1662674942243198228370554880000⟩,⟨192,1579433389348229825660190720000⟩,⟨192,1499222724568969647457566720000⟩,⟨192,1421970963679572422610124800000⟩,⟨192,1347606962728774480334684160000⟩,⟨192,1276060418039893750217441280000⟩,⟨192,1207261866210829762213969920000⟩,⟨192,1141142684114063646649221120000⟩,⟨192,1077635088896658134217523200000⟩,⟨192,1016672137980257555982581760000⟩,⟨192,958187729061087843377479680000⟩,⟨192,902116600109956528204677120000⟩,⟨192,848394329372252742636011520000⟩,⟨192,796957335367947219212697600000⟩,⟨192,747742876891592290845327360000⟩,⟨192,700689053012321890813870080000⟩,⟨192,655734803073851552767672320000⟩,⟨192,612819906694478410725457920000⟩,⟨192,571884983767081199075328000000⟩,⟨192,532871494459120252574760960000⟩,⟨192,495721739212637506350612480000⟩,⟨192,460378858744256495899115520000⟩,⟨192,426786834045182357085880320000⟩,⟨192,394890486381201826145894400000⟩,⟨192,364635477292683239683522560000⟩,⟨192,335968308594576534672506880000⟩,⟨192,308836322376413248455966720000⟩,⟨192,283187701002306518746398720000⟩,⟨192,258971467110951083625676800000⟩,⟨192,236137483615623281545052160000⟩,⟨192,214636453704181051325153280000⟩,⟨192,194419920839063932155985920000⟩,⟨192,175440268757293063596933120000⟩,⟨192,157650721470471185576755200000⟩,⟨192,141005343264782638393589760000⟩,⟨192,125459038700993362714951680000⟩,⟨192,110967552614450899577733120000⟩,⟨192,97487470115084390388203520000⟩,⟨192,84976216587404576922009600000⟩,⟨192,73392057690503801324175360000⟩,⟨192,62694099358056006109102080000⟩,⟨192,52842287798316734160568320000⟩,⟨192,57805481844960909758300160000⟩,⟨192,67535096025997917259038720000⟩,⟨192,50252906004547343745024000000⟩,⟨192,36306027480202506047324160000⟩,⟨192,25294809856724142768783360000⟩,⟨192,16834967558793684980858880000⟩,⟨192,10557580032013256223621120000⟩,⟨192,6109091742905672505753600000⟩,⟨192,3151312178914442304552960000⟩,⟨192,1361415848403766565928960000⟩,⟨192,431942280658538704404480000⟩,⟨192,70796025884344603115520000⟩,⟨117,1483489954269285580800000⟩]
theorem vnB:ovV.sound vnc=true :=Kq
theorem vkV:aEj ovV 3 qsV:=license vnB Kq
theorem vln:aEj ovV 3 qsW:=license vnB Kq
theorem vlP:aEj ovV 3 qsX:=license vnB Kq
theorem vmg:aEj ovV 3 qsY:=license vnB Kq
def ovW:Shape:=⟨2,2,0,0⟩
def vnd:List Block:=[⟨219,17548124487449533943906304000000⟩,⟨312,23996392131381026305867776000000⟩,⟨468,33848345149595768005853184000000⟩,⟨351,23753680233925831594868736000000⟩,⟨131,8517265294843450129121280000000⟩,⟨74,4729123845162809984286720000000⟩,⟨67,4231057630817264633118720000000⟩,⟨75,4679481038368056488755200000000⟩,⟨68,4191240786361362119393280000000⟩,⟨30,1833597023047087502131200000000⟩,⟨38,2309011243854789166497792000000⟩,⟨38,2293925262014390130966528000000⟩,⟨39,2338664205824334291271680000000⟩,⟨38,2263529260150918133317632000000⟩,⟨39,2307587000652988340502528000000⟩,⟨38,2233364417022501456445440000000⟩,⟨39,2276746753921676155551744000000⟩,⟨55,3184416655466587996815360000000⟩,⟨55,3153699736426952141045760000000⟩,⟨63,3574894387581651185565696000000⟩,⟨80,4482185585379828805140480000000⟩,⟨80,4418486148092422080430080000000⟩,⟨65,3543474159499125302231040000000⟩,⟨41,2213787653872295951204352000000⟩,⟨16,859460447149256073019392000000⟩,⟨16,856964725035364301930496000000⟩,⟨8,427547755711319849828352000000⟩,⟨25,1332077629292387264102400000000⟩,⟨25,1326015379081512773222400000000⟩,⟨8,423047139814202013646848000000⟩,⟨25,1318037257465978119782400000000⟩,⟨8,420498516546357883305984000000⟩,⟨8,419881985654734854291456000000⟩,⟨8,419265968515727370485760000000⟩,⟨17,888897158427724103024640000000⟩,⟨41,2132405693545504730775552000000⟩,⟨126,6452973375033528252628992000000⟩,⟨162,8076899662826458013761536000000⟩,⟨191,9210508598341201208279040000000⟩,⟨230,10652039969178871993466880000000⟩,⟨274,12079223609545889611776000000000⟩,⟨330,13693637661310869417492480000000⟩,⟨445,17045529494098639501393920000000⟩,⟨352,12378148692857385608282112000000⟩,⟨368,11945491941764757096235008000000⟩,⟨493,14488120198396509842571264000000⟩,⟨167,4531664573050335601360896000000⟩,⟨184,4780842597516134637895680000000⟩,⟨163,4053778797927052216369152000000⟩,⟨129,3090051439996504748064768000000⟩,⟨117,2714067123733292212813824000000⟩,⟨664,13876885152367854373306368000000⟩,⟨1500,22858742283253413249024000000000⟩,⟨1500,13372247923975648641024000000000⟩,⟨1500,6550795492332828033024000000000⟩,⟨1500,2233213515940951425024000000000⟩,⟨1343,257930460871299126263808000000⟩]
theorem vnC:ovW.sound vnd=true :=Kq
theorem vkW:aEj ovW 3 qsV:=license vnC Kq
theorem vlo:aEj ovW 3 qsW:=license vnC Kq
theorem vlQ:aEj ovW 3 qsX:=license vnC Kq
theorem vmh:aEj ovW 3 qsY:=license vnC Kq
def ovX:Shape:=⟨9,0,0,0⟩
def vne:List Block:=[⟨1500,111002998858880201588736000000000⟩,⟨1500,88576976027981722484736000000000⟩,⟨1500,66150953197083243380736000000000⟩,⟨1500,43724930366184764276736000000000⟩,⟨1500,29885202311289083248508928000000⟩,⟨1500,6442790463251044171776000000000⟩,⟨780,89452485993813017886720000000⟩]
theorem ovr:ovX.sound vne=true :=Kq
theorem vkX:aEj ovX 3 qsV:=license ovr Kq
theorem vlp:aEj ovX 3 qsW:=license ovr Kq
theorem vlR:aEj ovX 3 qsX:=license ovr Kq
theorem vmj:aEj ovX 3 qsY:=license ovr Kq
def ovY:Shape:=⟨0,0,0,31⟩
def vnf:List Block:=[⟨192,15475527982006704033906032640000⟩,⟨192,15139123733968736248355880960000⟩,⟨7,545591274405803411326894080000⟩,⟨185,14257128211524965051478835200000⟩,⟨15,1142295044607250113547468800000⟩,⟨9,684391467443926334381752320000⟩,⟨70,5297812603073393491397836800000⟩,⟨26,1956370281375379833826836480000⟩,⟨72,5385445841392850904101683200000⟩,⟨172,12673741206477628743674757120000⟩,⟨20,1456169783377204148030668800000⟩,⟨50,3624454747232440610291712000000⟩,⟨9,649979021172464297725132800000⟩,⟨8,577138592581182950804029440000⟩,⟨125,8941934380830777247334400000000⟩,⟨32,2266211821743563982986280960000⟩,⟨79,5554699464184998947696148480000⟩,⟨81,5636191207850334389922693120000⟩,⟨58,3999006146170967179823677440000⟩,⟨134,9121692099569962355231293440000⟩,⟨32,2154077072397574721136230400000⟩,⟨87,5809158634820040923645214720000⟩,⟨18,1193271245909059417366855680000⟩,⟨26,1718394207690100864871301120000⟩,⟨29,1909392836886185822485217280000⟩,⟨93,6071456063527043102244864000000⟩,⟨70,4517851907549166423500390400000⟩,⟨29,1858581778588784438209413120000⟩,⟨32,2041942323051585459286179840000⟩,⟨35,2222674709326589857038336000000⟩,⟨8,506470339087095968075612160000⟩,⟨9,569081026954349486014464000000⟩,⟨44,2771533519113726435805102080000⟩,⟨8,502017071046662800775577600000⟩,⟨35,2189457710008604756685619200000⟩,⟨21,1308308803038411414723624960000⟩,⟨14,869970109122794510112522240000⟩,⟨35,2167100114313807092986675200000⟩,⟨52,3199049605975765511503872000000⟩,⟨35,2139312816807415710960844800000⟩,⟨18,1095865133073847065398476800000⟩,⟨26,1577696489150349689805864960000⟩,⟨12,726086985145078812086108160000⟩,⟨40,2410799379249886011614822400000⟩,⟨53,3171819261346985152252477440000⟩,⟨52,3087060865417987173171855360000⟩,⟨9,531794032664984892596551680000⟩,⟨34,2002328902445223026023464960000⟩,⟨4,234874564426024351645040640000⟩,⟨49,2865363888500555545891307520000⟩,⟨9,523909558101595022622720000000⟩,⟨26,1509364376267637483365990400000⟩,⟨35,2022095136521833674139238400000⟩,⟨43,2468984764469609664137134080000⟩,⟨30,1712555033651891431597670400000⟩,⟨49,2779510721032532517287362560000⟩,⟨52,2925721154444916685744373760000⟩,⟨52,2901045669237270611196641280000⟩,⟨35,1938733244002659528061747200000⟩,⟨4,220857720757775693913784320000⟩,⟨14,771852203445053905993728000000⟩,⟨35,1921805350119455582689689600000⟩,⟨8,437700199839750991081635840000⟩,⟨70,3804963999109332346699776000000⟩,⟨52,2797598442789831298669608960000⟩,⟨13,695544066133763125519319040000⟩,⟨66,3507433413442295440378429440000⟩,⟨9,475206501683988846638530560000⟩,⟨104,5437653403100076121380618240000⟩,⟨13,672766695172859056706027520000⟩,⟨118,6036120170544658349709066240000⟩,⟨35,1765940968704294727188480000000⟩,⟨39,1954594626112298602655907840000⟩,⟨118,5829371726437990648173035520000⟩,⟨74,3590879790885293245830266880000⟩,⟨48,2302499715574888507008614400000⟩,⟨26,1238408567545216164774543360000⟩,⟨118,5542938986165211436669992960000⟩,⟨74,3411252479188804587769036800000⟩,⟨118,5336190542058543735133962240000⟩,⟨22,980829636552393206075228160000⟩,⟨170,7430209136656987331277619200000⟩,⟨143,6045891867570185781525872640000⟩,⟨49,2028742657601226970276823040000⟩,⟨108,4394148022345359610879672320000⟩,⟨84,3344082254788085355372871680000⟩,⟨192,7401826029095477180702392320000⟩,⟨160,5911212890328338925512294400000⟩,⟨32,1154208890729170469639946240000⟩,⟨192,6729017533019541609602088960000⟩,⟨3,102471675793949392085975040000⟩,⟨35,1189434394002726398951424000000⟩,⟨154,5100707215184898033014538240000⟩,⟨192,6056209036943606038501785600000⟩,⟨192,5719804788905638252951633920000⟩,⟨46,1320416640675313622828974080000⟩,⟨146,4062983900192356844572508160000⟩,⟨192,5046996292829702681851330560000⟩,⟨151,3732932506304348616366489600000⟩,⟨41,977659538487386279934689280000⟩,⟨192,4374187796753767110751027200000⟩,⟨192,4037783548715799325200875520000⟩,⟨192,3701379300677831539650723840000⟩,⟨192,3364975052639863754100572160000⟩,⟨192,3028570804601895968550420480000⟩,⟨192,2692166556563928183000268800000⟩,⟨10,131000203398556712455372800000⟩,⟨182,2224762105127403684994744320000⟩,⟨185,1951644424347278692378214400000⟩,⟨7,67713636140713919521751040000⟩,⟨192,1682953812450024826349813760000⟩,⟨192,1346549564412057040799662080000⟩,⟨192,1010145316374089255249510400000⟩,⟨192,673741068336121469699358720000⟩,⟨192,337336820298153684149207040000⟩,⟨97,42517111507395799355228160000⟩]
theorem ovs:ovY.sound vnf=true :=Kq
theorem vkY:aEj ovY 3 qsV:=license ovs Kq
theorem vlq:aEj ovY 3 qsW:=license ovs Kq
theorem vlS:aEj ovY 3 qsX:=license ovs Kq
theorem vmk:aEj ovY 3 qsY:=license ovs Kq
def ovZ:Shape:=⟨0,0,35001,0⟩
def vng:List Block:=[⟨3,238962427358725413495845683200⟩,⟨2,154737831679299663631928524800⟩,⟨1,75997779871694648206373683200⟩,⟨3,222508795743263210180758732800⟩,⟨1,72341417290480825247465472000⟩,⟨1,71427326645177369507738419200⟩,⟨1,70513235999873913768011366400⟩,⟨2,138284200063837460316841574400⟩,⟨1,67770964063963546548830208000⟩,⟨1,66856873418660090809103155200⟩,⟨2,130971474901409814399025152000⟩,⟨1,64114601482749723589921996800⟩,⟨1,63200510837446267850194944000⟩,⟨1,62286420192142812110467891200⟩,⟨1,61372329546839356370740838400⟩,⟨1,60458238901535900631013785600⟩,⟨1,59544148256232444891286732800⟩,⟨1,58630057610928989151559680000⟩,⟨1,57715966965625533411832627200⟩,⟨1,56801876320322077672105574400⟩,⟨1,55887785675018621932378521600⟩,⟨1,54973695029715166192651468800⟩,⟨1,54059604384411710452924416000⟩,⟨1,53145513739108254713197363200⟩,⟨1,52231423093804798973470310400⟩,⟨1,51317332448501343233743257600⟩,⟨1,50403241803197887494016204800⟩,⟨1,49489151157894431754289152000⟩,⟨1,48575060512590976014562099200⟩,⟨1,47660969867287520274835046400⟩,⟨2,92579667798664673330488934400⟩,⟨1,44918697931377153055653888000⟩,⟨3,129271549922310724728599347200⟩,⟨2,81610580055023204453764300800⟩,⟨4,152252072366404940030803968000⟩,⟨2,70641492311381735577039667200⟩,⟨1,33949610187735684178929254400⟩,⟨5,156036691259126584798740480000⟩,⟨5,133184425126540191305564160000⟩,⟨12,226405374482743973681194598400⟩,⟨4,46217557511204074222465843200⟩,⟨11,51685804918276105584299212800⟩]
theorem ovt:ovZ.sound vng=true :=Kq
theorem vkZ:aEj ovZ 3 qsV:=license ovt Kq
theorem vlr:aEj ovZ 3 qsW:=license ovt Kq
theorem vlT:aEj ovZ 3 qsX:=license ovt Kq
theorem vml:aEj ovZ 3 qsY:=license ovt Kq
def ov0:Shape:=⟨5,1,0,1⟩
def vni:List Block:=[⟨192,15443941564804287110593904640000⟩,⟨139,10933453385679270253724467200000⟩,⟨53,4114786427900022712637030400000⟩,⟨121,9283289332588321478092554240000⟩,⟨8,608366832329160009683435520000⟩,⟨62,4692245774019372087204741120000⟩,⟨1,75351663258408990938234880000⟩,⟨21,1580043302110085181485875200000⟩,⟨171,12696878190291734434338570240000⟩,⟨47,3437375568907703805939548160000⟩,⟨63,4572391564387444363556290560000⟩,⟨7,505569635066510599374766080000⟩,⟨8,577186179397967507509739520000⟩,⟨67,4808659233233090732029378560000⟩,⟨77,5470866764455077454404648960000⟩,⟨72,5062262026194843127063511040000⟩,⟨43,2998845709155916240312074240000⟩,⟨87,6011870467315350235258552320000⟩,⟨105,7157366948407840084556513280000⟩,⟨51,3437923194886058427558297600000⟩,⟨82,5475230616103890999216537600000⟩,⟨18,1193270936033389487004057600000⟩,⟨24,1586225556900482559179489280000⟩,⟨17,1120259726747096479208570880000⟩,⟨101,6599251896511787022172815360000⟩,⟨68,4388969267222098405832294400000⟩,⟨23,1474710417885403926257172480000⟩,⟨37,2362021734436663028530544640000⟩,⟨34,2159289967875573833308569600000⟩,⟨9,569781355083536081729617920000⟩,⟨9,569036093655815023121694720000⟩,⟨42,2645601458999612830091182080000⟩,⟨9,564797153094203421974200320000⟩,⟨35,2189365622618824797318512640000⟩,⟨17,1059348054818474331226767360000⟩,⟨17,1056706650618100907285053440000⟩,⟨36,2229013803778785840717987840000⟩,⟨52,3198858668150042611607961600000⟩,⟨36,2200232220905348672603258880000⟩,⟨17,1034925528782610843897692160000⟩,⟨27,1638356532184295004453765120000⟩,⟨7,423685710200504057691340800000⟩,⟨45,2713207150007476497792368640000⟩,⟨54,3231935496434822700947374080000⟩,⟨54,3205979608263125486439628800000⟩,⟨9,531813991386278530388459520000⟩,⟨30,1767547999741197104309698560000⟩,⟨6,352556174328991334828605440000⟩,⟨55,3217001569409184590946631680000⟩,⟨8,465714081579861864075755520000⟩,⟨28,1625586108877146419470172160000⟩,⟨36,2079975650850559840363315200000⟩,⟨46,2641329972626407833129615360000⟩,⟨13,743133053696974987869388800000⟩,⟨70,3976394096025875538518999040000⟩,⟨55,3094742338331767251110461440000⟩,⟨56,3124432192833193946162135040000⟩,⟨11,610587496228446419177963520000⟩,⟨27,1494365820428014506163077120000⟩,⟨19,1047884314760039252546519040000⟩,⟨37,2031867143258458695292846080000⟩,⟨10,547171129025707672073502720000⟩,⟨76,4131055268083201896401633280000⟩,⟨23,1240659153662991900326461440000⟩,⟨35,1879508710696602530545827840000⟩,⟨86,4575080626161400892898017280000⟩,⟨10,528024007164676441097502720000⟩,⟨61,3203163567023013245487513600000⟩,⟨55,2862019039239959438567669760000⟩,⟨137,7022399646984464399691939840000⟩,⟨11,557290269190484596728299520000⟩,⟨40,2018343337774267558430638080000⟩,⟨141,7013235000157286259726581760000⟩,⟨41,2009880734166951290441072640000⟩,⟨143,6907437004511997557523578880000⟩,⟨8,381749522471149485104824320000⟩,⟨23,1094785469484856368098181120000⟩,⟨169,7920169901279437903649832960000⟩,⟨61,2805568934816820021402009600000⟩,⟨131,5930904858647626074229309440000⟩,⟨41,1830053413282460347669708800000⟩,⟨151,6633510108512042507533516800000⟩,⟨192,8196165683342542786721218560000⟩,⟨53,2216120684550184160628572160000⟩,⟨139,5718100856190589151587860480000⟩,⟨67,2708057681151129544082227200000⟩,⟨125,4969614810514401495411425280000⟩,⟨192,7426460068837281762131312640000⟩,⟨192,7180525940020620459481497600000⟩,⟨85,3101700546735755572504166400000⟩,⟨107,3838111361288515724165775360000⟩,⟨192,6704259910701087624596029440000⟩,⟨27,924189322616324224269189120000⟩,⟨52,1767129757518995589786992640000⟩,⟨113,3782492940812732165876613120000⟩,⟨192,6248410446706276085126922240000⟩,⟨192,6027997530961000848398745600000⟩,⟨192,5812515751741596363742248960000⟩,⟨192,5601907722121561910925066240000⟩,⟨26,742664963989075328744325120000⟩,⟨166,4653451226229450626744156160000⟩,⟨192,5195084039194246148747427840000⟩,⟨192,4998754287254609327790489600000⟩,⟨192,4807070087649631515479900160000⟩,⟨101,2453334930993958690872360960000⟩,⟨91,2166639797679499229579182080000⟩,⟨192,4437411633664362937114951680000⟩,⟨192,4259324361004750145653309440000⟩,⟨192,4085656604121152312023449600000⟩,⟨192,3916352191484231387955855360000⟩,⟨192,3751355086608778510954659840000⟩,⟨192,3590609388053714004297646080000⟩,⟨192,3434059329422087377036247040000⟩,⟨192,3281649279361077323995545600000⟩,⟨192,3133323741561991725774274560000⟩,⟨192,2989027354760267648744816640000⟩,⟨192,2848704892735471345053204480000⟩,⟨192,2712301264311298252619120640000⟩,⟨192,2579761513355572995135897600000⟩,⟨13,169976311720049913460162560000⟩,⟨179,2281054507060199468610355200000⟩,⟨192,2326054494541410408663613440000⟩,⟨192,2204777989639268255929466880000⟩,⟨192,2087146888118164290656010240000⟩,⟨192,1973106909066569065404825600000⟩,⟨93,915782125253849420904529920000⟩,⟨99,946821781363232897606615040000⟩,⟨192,1755583869946432974083850240000⟩,⟨192,1651992923275479142005473280000⟩,⟨192,1551777325869208117932195840000⟩,⟨192,1454883472036736383293849600000⟩,⟨192,1361257891131309605293916160000⟩,⟨192,1270847247550302636909527040000⟩,⟨192,1183598340735219516891463680000⟩,⟨192,1099458105171693469764157440000⟩,⟨192,1018373610389486905825689600000⟩,⟨192,940292060962491421147791360000⟩,⟨192,865160796508727797575843840000⟩,⟨192,792927291690346002728878080000⟩,⟨192,723539156213625189999575040000⟩,⟨192,656944134828973698554265600000⟩,⟨192,593090107330929053332930560000⟩,⟨192,531925088558157965049200640000⟩,⟨192,473397228393456330190356480000⟩,⟨192,417454811763749231017328640000⟩,⟨192,367570167245310136815452160000⟩,⟨192,609843329137645695003525120000⟩,⟨192,489513257868897232339599360000⟩,⟨192,386207249163718935262003200000⟩,⟨192,298611688705832565882224640000⟩,⟨192,225416713404770602246471680000⟩,⟨192,165316211395876238335672320000⟩,⟨192,117007822040303384065474560000⟩,⟨192,79192935925016665286246400000⟩,⟨192,50576694862791423783075840000⟩,⟨192,29867991892213717275770880000⟩,⟨192,15779471277680319418859520000⟩,⟨192,7027528509398719801589760000⟩,⟨192,2332310303387123947929600000⟩,⟨192,417714601474453316567040000⟩,⟨132,11884562223561721774080000⟩]
theorem dF4:ov0.sound vni=true :=Kq
theorem vk1:aEj ov0 3 qsV:=license dF4 Kq
theorem vlu:aEj ov0 3 qsW:=license dF4 Kq
theorem vlV:aEj ov0 3 qsX:=license dF4 Kq
theorem vmn:aEj ov0 3 qsY:=license dF4 Kq
def ov1:Shape:=⟨4,1,326,0⟩
def vnj:List Block:=[⟨192,15314244568233919158355388006400⟩,⟨9,701870375101888722121850880000⟩,⟨105,8084303549598653964621014630400⟩,⟨5,380212668855450427124809728000⟩,⟨37,2800214569261303968465027072000⟩,⟨14,1053430367253372491445986918400⟩,⟨22,1648637130569534187337403596800⟩,⟨110,8120297866077459502063445606400⟩,⟨38,2758011453498373550600984985600⟩,⟨5,361109037946825676116367769600⟩,⟨5,360689322469551108387884236800⟩,⟨34,2441718895666893853335434035200⟩,⟨53,3768197382100851661238737305600⟩,⟨44,3093366113697618818691327590400⟩,⟨78,5406485337638810666605530316800⟩,⟨17,1165325973397097785386939187200⟩,⟨78,5287654516989143266571766988800⟩,⟨51,3405204806686163829129845145600⟩,⟨10,662890600042762172086576742400⟩,⟨15,991397148565535971770315571200⟩,⟨38,2495825813234251737474387148800⟩,⟨34,2214089072424834936542724096000⟩,⟨41,2646186989220169788757023129600⟩,⟨36,2302199669659151131971040051200⟩,⟨22,1397156088954104036656821043200⟩,⟨5,316506021172609797885159014400⟩,⟨5,316130251810467737235161088000⟩,⟨26,1637755000339880872961468006400⟩,⟨6,376490473414299658642902220800⟩,⟨17,1063769813873914863102905548800⟩,⟨3,187274237141550103306960896000⟩,⟨22,1369193446611217445410661990400⟩,⟨21,1300181456102010307082492313600⟩,⟨32,1968560651850286627767346790400⟩,⟨21,1283587541979016508235133747200⟩,⟨11,669742006134239748927966412800⟩,⟨16,970977786956939502635109580800⟩,⟨33,1990722328543671783917145292800⟩,⟨32,1915127998264158361832757657600⟩,⟨1,59604446273978587152384000000⟩,⟨32,1899708469178290384120263475200⟩,⟨6,354537202700829483856782950400⟩,⟨21,1236771866676751522697104588800⟩,⟨34,1988878607282331302163893452800⟩,⟨5,291075976788520472952097996800⟩,⟨17,986981654286218258520735744000⟩,⟨22,1271122908818497527460803379200⟩,⟨28,1607802790509113380212886732800⟩,⟨27,1539827611016243113023543705600⟩,⟨24,1360077849777378375069165158400⟩,⟨34,1912890827518186280833253376000⟩,⟨34,1896693090760470441423509913600⟩,⟨23,1273920288710401209249261158400⟩,⟨11,606666291847800851731238092800⟩,⟨23,1263076263028573460066716876800⟩,⟨6,328295834841840968503001088000⟩,⟨37,2013540179168058159794946048000⟩,⟨9,486941434190976808925960601600⟩,⟨36,1936692986686927361633746944000⟩,⟨52,2766357574700610383657828352000⟩,⟨6,316843327059323692972179456000⟩,⟨72,3764443116310022232327861043200⟩,⟨17,878728796489116424693219328000⟩,⟨73,3729931068525832052349507993600⟩,⟨24,1210983721325482182716384870400⟩,⟨95,4720009884958515211773699686400⟩,⟨16,783496449990888854289304780800⟩,⟨88,4250880369587206821801767731200⟩,⟨19,904934812849711976525384908800⟩,⟨69,3248282107351759757411863756800⟩,⟨72,3326477439535508324002155724800⟩,⟨105,4737353017570144939295834112000⟩,⟨15,665867807056905072208301260800⟩,⟨192,8286925119583237271261282304000⟩,⟨35,1464091210117051373483930419200⟩,⟨126,5154344393265389402617046630400⟩,⟨31,1240528612091665995438568243200⟩,⟨192,7445508499075736896845801062400⟩,⟨142,5248958704273395550614690201600⟩,⟨50,1797295251163369663328550912000⟩,⟨150,5236061349794433938289524736000⟩,⟨31,1053392537649869028076761907200⟩,⟨11,371445719969593829487240806400⟩,⟨192,6289147515671904221856792576000⟩,⟨192,5930702778683627577491639500800⟩,⟨161,4706337911381452982763572428800⟩,⟨31,878935621348521471791569305600⟩,⟨192,5252570951899919951102843289600⟩,⟨192,4932309248090506671448758681600⟩,⟨102,2494210370072395925902550630400⟩,⟨90,2129995300934448800262822297600⟩,⟨192,4327980508162111732083641548800⟩,⟨192,4043357084877552812292990566400⟩,⟨192,3770061764282480596141316505600⟩,⟨192,3507823947314275219234986393600⟩,⟨192,3256376072718384323438837760000⟩,⟨192,3015453617048323056876178636800⟩,⟨192,2784795094665674073928787558400⟩,⟨148,1995502876719189481228153651200⟩,⟨44,568639181020898054008759910400⟩,⟨192,2353239096249281107699276185600⟩,⟨192,2151833837979039964473065472000⟩,⟨192,1959676948523216784973941964800⟩,⟨3,29143970428266747795131596800⟩,⟨189,1747378160855465007080905113600⟩,⟨192,1602126127470572566111951257600⟩,⟨192,1436248716101794416872757657600⟩,⟨192,1278652714003520011607998464000⟩,⟨192,1129103975809939561025686732800⟩,⟨192,987371393963310782092306022400⟩,⟨192,853226898713958898032810393600⟩,⟨192,726445458120276638330624409600⟩,⟨192,606805078048724238727643136000⟩,⟨192,494086802173829441224232140800⟩,⟨192,388074711978187494079227494400⟩,⟨192,288555926752461151809935769600⟩,⟨192,195320603595380675192134041600⟩,⟨192,108161937413743831260069888000⟩,⟨162,27802832601819339174680985600⟩]
theorem ovu:ov1.sound vnj=true :=Kq
theorem vk2:aEj ov1 3 qsV:=license ovu Kq
theorem vlv:aEj ov1 3 qsW:=license ovu Kq
theorem vlW:aEj ov1 3 qsX:=license ovu Kq
theorem vmo:aEj ov1 3 qsY:=license ovu Kq
def ov2:Shape:=⟨1,2,43,0⟩
def vnk:List Block:=[⟨219,17547757772135817598112366592000⟩,⟨312,23994670652765531349581719142400⟩,⟨467,33773739576576532244384396083200⟩,⟨350,23686460315051806948082319360000⟩,⟨445,28182690433190171317701967872000⟩,⟨442,25934677497344627594623608422400⟩,⟨388,21145987690738403063582529945600⟩,⟨370,18810849823916624320727089152000⟩,⟨421,19861315960250445698385208934400⟩,⟨273,12034905264803117605783496294400⟩,⟨330,13694151184160893423687041024000⟩,⟨445,17045256032173708293972688896000⟩,⟨352,12377280084184282526232713625600⟩,⟨368,11944089498890442279889561190400⟩,⟨659,18989761046233893994957897728000⟩,⟨347,8834718107253889009433129779200⟩,⟨246,5804042663589277375738046054400⟩,⟨664,13876285264708672021462096281600⟩,⟨1500,22856958217832155154212454400000⟩,⟨1500,13372238226651972355876454400000⟩,⟨1500,6553523715366767298340454400000⟩,⟨1500,2237382265117122381604454400000⟩,⟨1348,260019761442567173932371148800⟩]
theorem vnE:ov2.sound vnk=true :=Kq
theorem vk3:aEj ov2 3 qsV:=license vnE Kq
theorem vlw:aEj ov2 3 qsW:=license vnE Kq
theorem vlX:aEj ov2 3 qsX:=license vnE Kq
theorem vmp:aEj ov2 3 qsY:=license vnE Kq
def ov3:Shape:=⟨1,2,32,1⟩
def vnl:List Block:=[⟨219,17547600695296995542733944782848⟩,⟨311,23918970297439301010038093512704⟩,⟨468,33847278452753998673463597858816⟩,⟨350,23685237806778671005666262384640⟩,⟨205,13246444541543675156985840402432⟩,⟨240,14934955120193517705911542480896⟩,⟨114,6881477031957746571430324076544⟩,⟨116,6863800292848633799676839067648⟩,⟨212,12188743910532257588103239172096⟩,⟨224,12388660183515178151947209277440⟩,⟨164,8757490005450748975320561352704⟩,⟨208,10734502293031467986616091410432⟩,⟨162,8077284808242727424815704047616⟩,⟨191,9210917674756859211091267289088⟩,⟨231,10697791663450945309078330540032⟩,⟨273,12034523950248160048110064631808⟩,⟨331,13734583328978460610005276033024⟩,⟨444,17006931189087900423071031361536⟩,⟨353,12413599728286301031626409246720⟩,⟨368,11944974362173435551256600903680⟩,⟨493,14488474768435434473406955782144⟩,⟨168,4558646561557699836982906060800⟩,⟨184,4780253955528637143970222178304⟩,⟨163,4053425172683182402038159900672⟩,⟨64,1545861259773863287476606468096⟩,⟨65,1544020695177324174895843639296⟩,⟨117,2713996532011786928115394019328⟩,⟨665,13896935039026014057695664930816⟩,⟨1387,21503327672880950356183829446656⟩,⟨1500,14001259722196239154620766617600⟩,⟨1500,6985624998489917718997342617600⟩,⟨1500,2480953311320179639789918617600⟩,⟨1456,330270593042532553177065062400⟩]
theorem vnF:ov3.sound vnl=true :=Kq
theorem vk4:aEj ov3 3 qsV:=license vnF Kq
theorem vlx:aEj ov3 3 qsW:=license vnF Kq
theorem vlY:aEj ov3 3 qsX:=license vnF Kq
theorem vmq:aEj ov3 3 qsY:=license vnF Kq
def ov4:Shape:=⟨1,2,21,2⟩
def vnm:List Block:=[⟨219,17547436466995291832109610303488⟩,⟨311,23918228748965936017345477607424⟩,⟨467,33775612870946201582487195746304⟩,⟨350,23687068356991131035965554032640⟩,⟨205,13247292277024127887032582930432⟩,⟨240,14935773581906877804055385604096⟩,⟨230,13745914517742014057015834836992⟩,⟨212,12189227158161246467646278074368⟩,⟨224,12389084326310420319543459053568⟩,⟨164,8757756145732209011967627362304⟩,⟨209,10785415441894867679601868406784⟩,⟨161,8026876725751467976536530878464⟩,⟨191,9211146569865248588330264690688⟩,⟨231,10698057249983961652499763953664⟩,⟨273,12034841162631807554773740158976⟩,⟨331,13735001944442336639377599627264⟩,⟨444,17007603083169638732479072567296⟩,⟨353,12414259661708959909090085044224⟩,⟨369,11976923444372924047839433064448⟩,⟨492,14458725139500895292435931070464⟩,⟨168,4559182005743501338972952985600⟩,⟨184,4780881005721907588612467720192⟩,⟨164,4078370109707852477484507070464⟩,⟨64,1545703526668028122034262245376⟩,⟨64,1520314594408506721318320734208⟩,⟨39,914091198166331609694368956416⟩,⟨79,1823209686580384216331892817920⟩,⟨664,13877012231106105674174647762944⟩,⟨1389,21535142141477586164498720096256⟩,⟨1500,13998544076320283747227867545600⟩,⟨1500,6984955135100364815276251545600⟩,⟨1500,2480644018081791996860635545600⟩,⟨1455,329949381671511623377886380032⟩]
theorem vnG:ov4.sound vnm=true :=Kq
theorem vk5:aEj ov4 3 qsV:=license vnG Kq
theorem vly:aEj ov4 3 qsW:=license vnG Kq
theorem vlZ:aEj ov4 3 qsX:=license vnG Kq
theorem vmr:aEj ov4 3 qsY:=license vnG Kq
def ov5:Shape:=⟨1,2,10,3⟩
def vnn:List Block:=[⟨530,41464661745525976874757638062080⟩,⟨467,33773066183249669823190336143360⟩,⟨349,23618417860913613295727434137600⟩,⟨445,28182921280024312162592477675520⟩,⟨441,25877082640112946496070906019840⟩,⟨388,21148066662471425225363372113920⟩,⟨370,18812372257830218600357273272320⟩,⟨421,19862803528039237350263445258240⟩,⟨274,12078758841617941780010023649280⟩,⟨330,13692623866328983985358787706880⟩,⟨444,17007166521166713895835849195520⟩,⟨352,12379256546734300425555510558720⟩,⟨369,11977703235549769332175287091200⟩,⟨660,19017505463958332560869599477760⟩,⟨347,8833914520982545204608443351040⟩,⟨246,5803870961822515999761835622400⟩,⟨664,13877382369127283788474794639360⟩,⟨1500,22866249641826982107807842304000⟩,⟨1500,13386422712234783148376162304000⟩,⟨1500,6566530205420813785104482304000⟩,⟨1500,2244777541862391137992802304000⟩,⟨1349,261485566060894089147275673600⟩]
theorem vnH:ov5.sound vnn=true :=Kq
theorem vk6:aEj ov5 3 qsV:=license vnH Kq
theorem vlz:aEj ov5 3 qsW:=license vnH Kq
theorem vl0:aEj ov5 3 qsX:=license vnH Kq
theorem vms:aEj ov5 3 qsY:=license vnH Kq
def ov6:Shape:=⟨1,2,0,4⟩
def vno:List Block:=[⟨528,41310000236106609378585477120000⟩,⟨815,57320513310104478914759884800000⟩,⟨883,53872344483325489338290012160000⟩,⟨756,39852477935401815871900876800000⟩,⟨692,31804274374938711997934469120000⟩,⟨773,30660801927956903631551201280000⟩,⟨719,24287628597701084566467379200000⟩,⟨658,18960074477766439955091947520000⟩,⟨592,14613965185573610440863252480000⟩,⟨663,13856862731245292556512133120000⟩,⟨1500,22861011672278734024212480000000⟩,⟨1500,13379735772476362665492480000000⟩,⟨1500,6568131400648821386772480000000⟩,⟨1500,2254835084944590188052480000000⟩,⟨1367,268244274669158582640967680000⟩]
theorem vnI:ov6.sound vno=true :=Kq
theorem vk7:aEj ov6 3 qsV:=license vnI Kq
theorem vlA:aEj ov6 3 qsW:=license vnI Kq
theorem vl1:aEj ov6 3 qsX:=license vnI Kq
theorem vmt:aEj ov6 3 qsY:=license vnI Kq
end
section
theorem ou0{M f:ℕ}{L:aeP (value M)}{r:Bin}{l:List Bin}
  {ajC:List (ℕ×ℕ)}{s:ℕ}
  (h₀:(1024,f)∈ajC)
  (h:(r::l).all (fun i=>decide (i.k=0∨(i.k,i.fee)∈ajC))=true)
  (ht:j3L L (ahk.Geo.aND f (r::l)) s):j3L L (aNJ ajC) s:=by
 obtain⟨k,b,h₁,h₂⟩:=ht
 refine⟨k,b,?_,h₂⟩
 rcases h₁ with ⟨rfl,rfl⟩|⟨a,ha,hk,rfl,rfl⟩
 · exact h₀
 exact(of_decide_eq_true (List.all_eq_true.mp h a ha)).resolve_left hk.ne'
theorem pPc{L:aeP (value 12176043)}{s:ℕ}
  (h:j3L L (ahk.Geo.aND 6292167 (j1N::j11)) s):
  j3L L (aNJ qsV) s:=
 ou0 Kq Kq h
theorem pPd{L:aeP (value 12559854)}{s:ℕ}
  (h:j3L L (ahk.Geo.aND 6413170 (j2s::j2E)) s):
  j3L L (aNJ qsW) s:=
 ou0 Kq Kq h
theorem pPe{L:aeP (value 12113000)}{s:ℕ}
  (h:j3L L (ahk.Geo.aND 6199157 (j21::j3f)) s):
  j3L L (aNJ qsX) s:=
 ou0 Kq Kq h
theorem pPf{L:aeP (value 13706000)}{s:ℕ}
  (h:j3L L (ahk.Geo.aND 6199157 (j3G::f9B)) s):
  j3L L (aNJ qsY) s:=
 ou0 Kq Kq h
end
end ahk.Certificate.a9e
noncomputable section
namespace ahk.Certificate.a9e
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Geo ahk.Geo.f2k
open scoped Classical
section
def vn1:Fin 2→ℕ:= ![3119999,276799]
variable{N:Net Ω (Fin 5)}{G C s w M h j n D b₀ u v α β:ℕ}{t:ℚ}
variable{rows:aeP (value M)}{H F:R}{V:System}
variable{ajC:List (ℕ×ℕ)}{p:Shape}
local notation "unitC" => baw.avW.factor
/-- Information needed from the raw layer inequality. The clock and the
    two tag directions are fixed across the entire pressure search. -/
structure aKn(N:Net Ω (Fin 5)) (h b₀:ℕ) {M:ℕ}
  (rows:aeP (value M)):Prop where
 pos:0<h
 step:0<b₀
 scale:rows.scale=(3*h*88024:ℕ)
 box:∀i,N.V i≤ba8 slots Ω 88021 28892 vn1
 af6:∀i<rows.n,b₀*(i+1)≤N.T
 rank:∀i<rows.n,rows.R i≤allowed (finrank Ω (N.V (b₀*(i+1))))
theorem vod(hh:afQ H u v α β)(hn:H≠0)
  (hs:V≤ba8 slots Ω 88021 28892 vn1)
  (hd:∀f∈V,H^n∣f)(hv:V≠ ⊥):
  Shape.fits ⟨u,v,α,β⟩ n=true∧finrank Ω V≤Shape.agE ⟨u,v,α,β⟩ n:=by
 obtain⟨f,hf,hf0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hv
 obtain⟨hx,hy,hz⟩:=(ba9 slots).mp (bb1 (hd _ hf) hf0 (hs hf))
 obtain⟨hd₁,hd₂,hd₃⟩:=hh.lower hn n
 refine⟨decide_eq_true ⟨hd₁.trans hx,hd₂.trans hy,(hd₃ 0).trans (hz 0),(hd₃ 1).trans (hz 1)⟩,?_⟩
 let A₀:=fun i=>vn1 i-n*(![α,β] i)
 let W:=ba8 slots Ω (88021-n*u) (28892-n*v) A₀
 have hw:Module.Finite Ω W:=(fyC slots Ω _ _ A₀).2
 have le:V≤W.map (LinearMap.mulLeft Ω (H^n)):=by
  intro p hp
  obtain⟨q,rfl⟩:=hd p hp
  have hq:=(shrink slots (pow_ne_zero _ hn) hx hy hz).mp (hs hp)
  exact⟨q,hJf slots (Nat.sub_le_sub_left hd₁ _) (Nat.sub_le_sub_left hd₂ _)
   (fun i=>Nat.sub_le_sub_left (hd₃ i) _) hq,rfl⟩
 refine(Submodule.finrank_mono le).trans ((Submodule.finrank_map_le _ _).trans ?_)
 have ht:=pvs slots Ω (88021-n*u) (28892-n*v) A₀
 rw[Fin.prod_univ_two] at ht
 exact ht
theorem aKn.lKc(m:aKn N h b₀ rows)
  (hf:f2l N (value (s+215100)*unitC (3*h*b₀)) D H)
  (hd:D≤b₀*(w*h))(hh:afQ H p.u p.v p.a p.b):
  vkf rows s h w p:=by
 intro i hi hr j hj
 have hd₁:(j:ℚ)*D≤j*(b₀*(w*h:ℕ):ℕ):=
  mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (Nat.cast_nonneg _)
 have hd₂:value (s+215100)*unitC (3*h*b₀)+(j:ℚ)*D<(↑(b₀*(i+1):ℕ):ℚ):=by
  refine(add_le_add le_rfl hd₁).trans_lt ?_
  rw[m.scale] at hj
  have hh':=mul_lt_mul_of_pos_left hj (show 0<(b₀:ℚ) by exact_mod_cast m.step)
  unfold baw.avW.factor
  push_cast at hh' ⊢
  linarith only[hh']
 have hrank:=m.rank i hi
 have hn:N.V (b₀*(i+1))≠ ⊥ := by
  intro he
  rw[he,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at hrank
  exact hr.not_ge hrank
 obtain⟨he,hb⟩:=vod hh hf.1 (m.box _) (hf.2 _ (m.af6 i hi) j hd₂) hn
 exact⟨he,hrank.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
  (Nat.cast_le.mpr hb) (by norm_num)) (Nat.cast_nonneg _))⟩
theorem aKn.j4q(m:aKn N h b₀ rows)(ht:j3L rows (aNJ ajC) s)
  (hd:D≤b₀*(w*h))(hf:f2l N (value (s+215100)*unitC (3*h*b₀)) D H)
  (hp:aEj p w ajC):¬ afQ H p.u p.v p.a p.b:=
 fun hh=>hp.nl8 m.pos m.scale ht (m.lKc hf hd hh)
theorem aKn.pvr(m:aKn N h b₀ rows)
  (pr:f2m N (3*h*b₀))(hs:value (s+215100)*88024<6499)
  (hf:f2l N (value (s+215100)*unitC (3*h*b₀)) (3*h*b₀) H)
  (hy:wt (fsP slots) H=1)(hh:afQ H p.u p.v p.a p.b):
  vke rows s h 3 p:=by
 intro i hi hr j hj
 rw[m.scale] at hj
 have hstep:0<(b₀:ℚ):=by exact_mod_cast m.step
 have hd:value (s+215100)*unitC (3*h*b₀)+(j:ℚ)*(3*h*b₀:ℕ)<(↑(b₀*(i+1):ℕ):ℚ):=by
  have hh':=mul_lt_mul_of_pos_left hj hstep
  unfold baw.avW.factor
  push_cast at hh' ⊢
  linarith only[hh']
 have hl:Shape.j95 (j+1)≤j:=by
  unfold Shape.j95
  split<;>omega
 have hg:0<Shape.j95 (j+1)→value (s+215100)*unitC (3*h*b₀)<(j:ℚ)*(3*h*b₀:ℕ):=by
  intro hj'
  have he:6499≤(j:ℚ):=by
   exact_mod_cast (show 6499≤j by unfold Shape.j95 at hj';split at hj'<;>omega)
  have hC:0<((3*h*b₀:ℕ):ℚ):=by
   have:=m.pos
   have:=m.step
   positivity
  have hu:=mul_lt_mul_of_pos_right (hs.trans_le he) hC
  unfold baw.avW.factor
  push_cast at hu ⊢
  linarith only[hu]
 obtain⟨W,hw,hdW,hx,hy',hz⟩:=pr.av2 hf hy hl hg (m.af6 i hi) hd
 let q:Shape:=⟨(j+1)*p.u+Shape.j95 (j+1),(j+1)*p.v+Shape.j95 (j+1),
  (j+1)*p.a,(j+1)*p.b⟩
 have hh':afQ W q.u q.v q.a q.b:=by
  refine⟨(Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.1) _).trans hx,
   (Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.2.1) _).trans hy',?_,?_⟩
  · exact(Nat.mul_le_mul_left _ hh.2.2.1).trans (hz 0)
  exact(Nat.mul_le_mul_left _ hh.2.2.2).trans (hz 1)
 have hrank:=m.rank i hi
 have hn:N.V (b₀*(i+1))≠ ⊥ := by
  intro he
  rw[he,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at hrank
  exact hr.not_ge hrank
 obtain⟨he,hb⟩:=vod (n:=1) hh' hw (m.box _)
  (fun f h=>by rw[pow_one];exact hdW f h) hn
 constructor
 · simpa only[Shape.fits,Shape.pvn,q,one_mul] using he
 have hb':finrank Ω (N.V (b₀*(i+1)))≤p.pvo (j+1):=by
  simpa only[Shape.agE,Shape.pvo,q,one_mul,Nat.sub_sub] using hb
 exact hrank.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
  (Nat.cast_le.mpr hb') (by norm_num)) (Nat.cast_nonneg _))
theorem aKn.ouW(m:aKn N h b₀ rows)(pr:f2m N (3*h*b₀))
  (hs:value (s+215100)*88024<6499)(ht:j3L rows (aNJ ajC) s)
  (hf:f2l N (value (s+215100)*unitC (3*h*b₀)) (3*h*b₀) H)
  (hp:otZ p 3 ajC)
  (cut:¬ afQ H ovW.u ovW.v ovW.a ovW.b)
  (hu:ovW.u≤p.u)(hv:1≤p.v):¬ afQ H p.u p.v p.a p.b:=by
 intro hh
 have hy:wt (fsP slots) H=1:=by
  simp only[ovW] at cut hu
  unfold afQ at hh cut
  omega
 exact hp.nl8 m.pos m.scale ht (m.pvr (p:=p) pr hs hf hy hh)
end
section
variable{N:Net Ω (Fin 5)}{G C s w M h j n D b₀:ℕ}{t:ℚ}
variable{rows:aeP (value M)}{H F:R}
variable{ajC:List (ℕ×ℕ)}{p:Shape}
local notation "unitC" => baw.avW.factor
structure hJJ(w:ℕ) (ajC:List (ℕ×ℕ)):Prop where
 ouv:aEj hKK w ajC
 ouw:aEj a9q w ajC
 ouG:aEj a9x w ajC
 ouO:aEj ov7 w ajC
 ouP:aEj ov8 w ajC
 ouQ:aEj ov9 w ajC
 ouR:aEj owa w ajC
 ouS:aEj owb w ajC
 ouT:aEj owc w ajC
 ouU:aEj owd w ajC
 oux:aEj ovQ w ajC
 ouy:aEj ovR w ajC
 ouz:aEj ovS w ajC
 ouA:aEj ovT w ajC
 ouB:aEj ovU 3 ajC
 ouC:aEj ovV 3 ajC
 ouD:aEj ovW 3 ajC
 ouE:aEj ovX 3 ajC
 ouF:aEj ovY 3 ajC
 ndB:aEj ovZ 3 ajC
 ouH:aEj ov0 3 ajC
 ouI:aEj ov1 3 ajC
 ouJ:aEj ov2 3 ajC
 ouK:aEj ov3 3 ajC
 ouL:aEj ov4 3 ajC
 ouM:aEj ov5 3 ajC
 ouN:aEj ov6 3 ajC
/-- After the window is fixed, all early divisors satisfy the same
    estimates even when the gate differs from the motion cutoff. -/
structure Bounded(N:Net Ω (Fin 5)) (t:ℚ) (G C:ℕ):Prop where
 weights:bbV N G C
 apE:∃i≤N.T,t<(i:ℚ)∧ ∃f∈N.V i,f≠0∧baF f
 stationary:∀{F},f2l N t G F→ owe slots F<110/10
 agu:∀{F},f2l N t C F→ reh F
theorem aKn.bounded(m:aKn N h b₀ rows)(ht:j3L rows (aNJ ajC) s)
  (hd:G≤b₀*(w*h))(rate:hJJ w ajC)(hq:bbV N G (3*h*b₀)):
  Bounded N (value (s+215100)*unitC (3*h*b₀)) G (3*h*b₀):=by
 refine⟨hq,?_,?_,?_⟩
 · by_contra he
   apply rate.ouv.nl8 m.pos m.scale ht
   intro i hi hr j hj
   rw[m.scale] at hj
   have ht':value (s+215100)*unitC (3*h*b₀)<(↑(b₀*(i+1):ℕ):ℚ):=by
    have hj':=(le_add_of_nonneg_right (show 0≤(j:ℚ)*(w*h:ℕ) by positivity)).trans_lt hj
    have hh':=mul_lt_mul_of_pos_left hj' (show 0<(b₀:ℚ) by exact_mod_cast m.step)
    unfold baw.avW.factor
    push_cast at hh' ⊢
    linarith only[hh']
   have hn:N.V (b₀*(i+1))≠ ⊥ := by
    intro h₁
    have he':=m.rank i hi
    rw[h₁,finrank_bot,allowed,Nat.cast_zero,mul_zero,zero_div] at he'
    exact hr.not_ge he'
   obtain⟨f,hf,hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hn
   exfalso
   apply he
   refine⟨_,m.af6 i hi,ht',f,hf,hne,?_⟩
   obtain⟨a,b,c⟩:=(ba9 slots).mp (m.box _ hf)
   apply(ba9 slots).mpr
   refine⟨a,b,fun k=>(c k).trans ?_⟩
   fin_cases k<;>decide
 · intro F hf
   have ouv:=m.j4q ht hd hf rate.ouv
   have ouw:=m.j4q ht hd hf rate.ouw
   have ouG:=m.j4q ht hd hf rate.ouG
   have ouO:=m.j4q ht hd hf rate.ouO
   have ouP:=m.j4q ht hd hf rate.ouP
   have ouQ:=m.j4q ht hd hf rate.ouQ
   have ouR:=m.j4q ht hd hf rate.ouR
   have ouS:=m.j4q ht hd hf rate.ouS
   have ouT:=m.j4q ht hd hf rate.ouT
   have ouU:=m.j4q ht hd hf rate.ouU
   have oux:=m.j4q ht hd hf rate.oux
   have ouy:=m.j4q ht hd hf rate.ouy
   have ouz:=m.j4q ht hd hf rate.ouz
   have ouA:=m.j4q ht hd hf rate.ouA
   simp only[hKK,a9q,a9x,ov7,ov8,ov9,owa,owb,owc,owd,ovQ,ovR,ovS,ovT] at ouv ouw ouG ouO ouP ouQ ouR ouS ouT ouU oux ouy ouz ouA
   rw[owe,ou2,div_lt_iff₀ (by norm_num)]
   suffices 10*ou3 (wt (fsQ slots) F) (wt (fsP slots) F)<110*88024^2 by
    rw[div_mul_eq_mul_div,lt_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast this
   unfold ou3
   unfold afQ at *
   norm_num
   omega
 intro F hf
 have he:3*h*b₀≤b₀*(3*h):=by rw[Nat.mul_comm b₀]
 have ouB:=m.j4q ht he hf rate.ouB
 have ouC:=m.j4q ht he hf rate.ouC
 have ouD:=m.j4q ht he hf rate.ouD
 have ouE:=m.j4q ht he hf rate.ouE
 have ouF:=m.j4q ht he hf rate.ouF
 have ndB:=m.j4q ht he hf rate.ndB
 have ouH:=m.j4q ht he hf rate.ouH
 have ouI:=m.j4q ht he hf rate.ouI
 have ouJ:=m.j4q ht he hf rate.ouJ
 have ouK:=m.j4q ht he hf rate.ouK
 have ouL:=m.j4q ht he hf rate.ouL
 have ouM:=m.j4q ht he hf rate.ouM
 have ouN:=m.j4q ht he hf rate.ouN
 simp only[ovU,ovV,ovW,ovX,ovY,ovZ,ov0,ov1,ov2,ov3,ov4,ov5,ov6] at ouB ouC ouD ouE ouF ndB ouH ouI ouJ ouK ouL ouM ouN
 have hindex:wt (fsP slots) F≤2*wt (fsQ slots) F:=by
  apply Finset.sup_le
  intro e he
  have hle:fsQ slots e≤wt (fsQ slots) F:=Finset.le_sup (f:=fsQ slots) he
  refine le_trans ?_ (Nat.mul_le_mul_left 2 hle)
  unfold fsP fsQ
  omega
 unfold afQ at *
 constructor<;>omega
variable{P:Ideal R}{A₀:Finset (Ideal R)}{φ:Ideal R→R}
theorem rS4(he:lGN N t P)(th:Bounded N t G C)
  (h:P=Ideal.span {F}):baF F:=by
 obtain⟨i,hi,hb,f,hf,hn,hs⟩:=th.apE
 have hm:=N.acv (I:=P) hi (Nat.cast_lt.mp (he.2.2.trans_lt hb)) hf
 rw[h,Ideal.mem_span_singleton] at hm
 exact bb1 hm hn hs
theorem sj2(hs:ahk.Geo.f2k.Roots A₀ φ)(he:∀P∈A₀,lGN N t P)(th:Bounded N t G C):
  owe slots (∏P∈A₀,φ P)<110/10:=by
 apply th.stationary
 apply hs.force
 intro P hP
 have hp:=hs.prime P hP
 have hx:=hs.span P hP
 have hl:=he P hP
 obtain⟨i,hi⟩:=bb2 (rS4 hl th hx) hp
 exact pqR th.weights.valid hl.1 hp hx hl.2.2 ⟨i,hi,th.weights.high i⟩
theorem vn0(hs:ahk.Geo.f2k.Roots A₀ φ)(he:∀P∈A₀,lGN N t P)(th:Bounded N t G C)
  (hm:∀P∈A₀, ¬ Fixed (φ P)):reh (∏P∈A₀,φ P):=by
 apply th.agu
 apply hs.force
 intro P hP
 have hx:=hs.span P hP
 have hl:=he P hP
 obtain⟨i,hi,hw⟩:=rqf th.weights (rS4 hl th hx) (hm _ hP)
 exact pqR th.weights.valid hl.1 (hs.prime P hP) hx hl.2.2 ⟨i,hi,hw.le⟩
theorem vmE:hJJ 52 qsV:=⟨
 vkO,vkP,vk0,vk8,vk9,
 vla,vlb,vlc,vld,vlf,
 vkQ,vkR,vkS,vkT,vkU,
 vkV,vkW,vkX,vkY,vkZ,
 vk1,vk2,
 vk3,vk4,vk5,vk6,vk7⟩
theorem rrc{L:aeP (value 12176043)}
  (m:aKn N h b₀ L)(hd:G≤b₀*(52*h))(q:bbV N G (3*h*b₀))
  (hL:Focus N hHf.π fyS (adu hHf.o baw.avW.baD.aEO) (unitC (3*h*b₀)) 4 L)
  (hR:Focus N idy.π fyS (adu idy.o baw.avW.baD.aEO) (unitC (3*h*b₀)) 4 L):
  ∃i j,nXC N (3*h*b₀) L (aND 6292167 (j1N::j11)) (j1N::j11) i j ∧
   Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀):=by
 obtain⟨i,j,a⟩:=n9Y j10 ies hL hR
 exact⟨i,j,a,m.bounded (pPc a.good) hd vmE q⟩
theorem vmF:hJJ 53 qsW:=⟨
 vlg,vlh,vls,vlB,vlC,
 vlD,vlE,vlF,vlG,vlH,
 vli,vlj,vlk,vll,vlm,
 vln,vlo,vlp,vlq,vlr,
 vlu,vlv,
 vlw,vlx,vly,vlz,vlA⟩
theorem rrd{L:aeP (value 12559854)}
  (m:aKn N h b₀ L)(hd:G≤b₀*(53*h))(q:bbV N G (3*h*b₀))
  (hL:Focus N hHf.π fyS (adu hHf.o baw.avW.baD.aEO) (unitC (3*h*b₀)) 4 L)
  (hR:Focus N idy.π fyS (adu idy.o baw.avW.baD.aEO) (unitC (3*h*b₀)) 4 L):
  ∃i j,nXC N (3*h*b₀) L (aND 6413170 (j2s::j2E)) (j2s::j2E) i j ∧
   Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀):=by
 obtain⟨i,j,a⟩:=n9Y j2D iey hL hR
 exact⟨i,j,a,m.bounded (pPd a.good) hd vmF q⟩
theorem vmG:hJJ 49 qsX:=⟨
 vlI,vlJ,vlU,vl2,vl3,
 vl4,vl5,vl6,vl7,vl8,
 vlK,vlL,vlM,vlN,vlO,
 vlP,vlQ,vlR,vlS,vlT,
 vlV,vlW,
 vlX,vlY,vlZ,vl0,vl1⟩
theorem rre{L:aeP (value 12113000)}
  (m:aKn N h b₀ L)(hd:G≤b₀*(49*h))(q:bbV N G (3*h*b₀))
  (hL:Focus N hHf.π fyS (adu hHf.o baw.avW.baD.aEO) (unitC (3*h*b₀)) 4 L)
  (hR:Focus N idy.π fyS (adu idy.o baw.avW.baD.aEO) (unitC (3*h*b₀)) 4 L):
  ∃i j,nXC N (3*h*b₀) L (aND 6199157 (j21::j3f)) (j21::j3f) i j ∧
   Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀):=by
 obtain⟨i,j,a⟩:=n9Y j3e iez hL hR
 exact⟨i,j,a,m.bounded (pPe a.good) hd vmG q⟩
theorem vmH:hJJ 34 qsY:=⟨
 vl9,vma,vmm,vmu,vmv,
 vmw,vmx,vmy,vmz,vmA,
 vmb,vmc,vmd,vme,vmf,
 vmg,vmh,vmj,vmk,vml,
 vmn,vmo,
 vmp,vmq,vmr,vms,vmt⟩
theorem rrf{L:aeP (value 13706000)}
  (m:aKn N h b₀ L)(hd:G≤b₀*(34*h))(q:bbV N G (3*h*b₀))
  (hL:Focus N hHf.π fyS (adu hHf.o baw.avW.baD.aEO) (unitC (3*h*b₀)) 4 L)
  (hR:Focus N idy.π fyS (adu idy.o baw.avW.baD.aEO) (unitC (3*h*b₀)) 4 L):
  ∃i j,nXC N (3*h*b₀) L (aND 6199157 (j3G::f9B)) (j3G::f9B) i j ∧
   Bounded N (value (j.gap+215100)*unitC (3*h*b₀)) G (3*h*b₀):=by
 obtain⟨i,j,a⟩:=n9Y j3H ieA hL hR
 exact⟨i,j,a,m.bounded (pPf a.good) hd vmH q⟩
end
end ahk.Certificate.a9e
end
namespace ahk.Certificate
open Finset
namespace a4x
def vmR(n S T₀ d mode s δ b v denom z a T u c D:ℕ)(P:ℕ→ℕ)
  (l r t q:ℕ):Bool:=
 if t=3 then
  let h:=decode s mode a T z l q
  vnZ mode n S T₀ s δ b v denom z (a+h.extra) T (width q) h.p h.p₂ h.p₃ h.u h.v h.f l
 else ub4 d S a T u c D P l r t q
def vmO (S z a T D : ℕ) (R P «X» : ℕ → ℕ) (l r t q : ℕ) : ℕ :=
 if t = 3 then min (diff «X» l r) ((r-l)*width q)
 else ub3 S z a T D R P «X» l r t q
def vmN (n S M T₀ d mode s δ b v denom z a T u c D aXv : ℕ) (R P «X» : ℕ → ℕ) : Bool :=
 uci n M aXv (vmR n S T₀ d mode s δ b v denom z a T u c D P) (vmO S z a T D R P «X»)
variable{ι:Type}{I:Finset ι}{weight t N:ι→ℚ}
variable {n S M T₀ mode s δ b v denom z a T u c D aXv : ℕ} {R P «X» : ℕ → ℕ}
variable{F:aeH}{Q W:ℚ}{L:aeP (rat S M)}
theorem vmN.sound
  (H:F.qrH mode L I weight t N (rat S T₀) (rat S s) (rat S δ) (rat S b) Q)
  (hX : hJ7 L n S «X») (hR : Roots n S F.dim R P)
  (hS:S=100000000)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0<b)(hr:0<denom)
  (hQ:rat denom v≤Q)(hRate:kCo F W (rat S a) (rat S T))
  (h : vmN n S M T₀ F.dim mode s δ b v denom z a T u c D aXv R P «X» = true) :
  kC4 I weight t W (rat S z):=by
 intro J hJ hp hw
 by_contra! hz
 have h₁:=fun i hi=>H.nonneg i (hJ hi)
 have h₂:=fun i hi=>H.agx i (hJ hi)
 have hv:azm L F.dim (mean J weight t) (rat S a) (rat S T):=
  fun i hi hiR=>(H.source.axa J hJ hp i hi hiR).agu hRate h₁ hw h₂
 have hm:=slg hv hz.le
 apply(L.skS (hG6 _ _) hR.count).not_gt
 apply uci.sound hR.scale _ h
 intro l r k q hlr hbound ht
 unfold vmR at ht
 unfold vmO
 by_cases hk:k=3
 · rw[ite_eq_left hk] at ht ⊢
   rw[hKn hR.scale]
   refine le_min (hX.segment hlr.le hbound) ?_
   calc
    _≤ segment l r (fun _=>rat S (width q)):=by
     apply slM hlr.le
     intro j hlj _
     apply L.skH
     refine⟨hG6 _ _,?_⟩
     intro i hi hji
     have hli:aha n l<L.R i:=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlj) (Nat.cast_nonneg n)) hji
     have hiR:=(hKq n l).trans_lt hli
     obtain⟨U,V,hP,hal,hfixed⟩:=H.axa J hJ hp i hi hiR
     have hc:=hfixed.agu hRate h₁ hw h₂
     exact vnZ.sound hR.count hS hs hδ hδs hb hr ht hP hQ hli hal
      ((hKl hR.scale).mpr (Nat.le_add_right ..)) hz.le hc
    _=_:=by rw[slK,rat,rat,Nat.cast_mul,Nat.cast_sub hlr.le,mul_div_assoc]
 rw[ite_eq_right hk] at ht ⊢
  -- [ag1 esp_quinticrows_nat: twoPaneMove]
 unfold ub4 at ht
 unfold ub3
 rcases k with _ | _ | k
 · exact hX.segment hlr.le hbound
 · exact(ubW hR hm F.good hRate.scale (hG6 _ _) hlr hbound
    (skK.sound F.good hR.scale ht)).trans (skJ.sound hR.scale hlr.le)
 · exact(ubN hR hm F.good hRate.scale (hG6 _ _) hlr hbound
    (skt.sound F.good hR.scale ht)).trans (nyR.sound hR.scale hlr.le)
end a4x
def rqU.vmN(J:rqU)(n S M T₀ TE d mode s δ b v denom:ℕ)(C:hJJ)
  (R P «X» : ℕ → ℕ) : Bool :=
 J.toRows.check T₀ TE fun i=>
  C.check S (J.w i) (J.a i) (J.T i) &&
  a4x.vmN n S M T₀ d mode s δ b v denom (J.z (i+1)) (J.a i) (J.T i)
   (J.u i) (J.c i) (J.D i) (J.aXv i) R P «X»
theorem rqU.vmQ{ι:Type}{I:Finset ι}{weight t N:ι→ℚ}
  {J:rqU}{n S M T₀ TE mode s δ b v denom:ℕ}{L:aeP (rat S M)}
  {F : aeH} {Q : ℚ} {C : hJJ} {R P «X» : ℕ → ℕ}
  (H:F.qrH mode L I weight t N (rat S T₀) (rat S s) (rat S δ) (rat S b) Q)
  (hX : hJ7 L n S «X») (hR : Roots n S F.dim R P) (hC : C.Valid F)
  (hS:S=100000000)(hs:0<s)(hδ:0<δ)(hδs:δ≤ s)(hb:0<b)(hr:0<denom)(hQ:rat denom v≤Q)
  (h : J.vmN n S M T₀ TE F.dim mode s δ b v denom C R P «X» = true) :
  J.toRows.dcu S T₀ TE I weight t:=by
 apply Rows.ready hR.scale h
 intro j _ hj
 rw[Bool.and_eq_true] at hj
 exact a4x.vmN.sound H hX hR hS hs hδ hδs hb hr hQ (hJJ.check.sound hR.scale hC hj.1) hj.2
end ahk.Certificate
noncomputable section
namespace ahk.Certificate.a9e
open baw baw.baA baw.avW.baD abk.Geometry Finset Module
open dZX.dZY (dZ1)
open abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L)
open ahk.Geo
open scoped Classical
variable{g F:a5j}{t:Finset K}{w:K}{r:I→K}{B V:Polynomial K}{a h:ℕ}
local notation "unitC" => baw.avW.factor
/-- A complete choice of layers, disjoint pressure window and divisor gate. -/
structure idp(N:Net Ω (Fin 5)) (G C:ℕ) (E:ℚ) {M:ℕ}
  (L:aeP (value M))(f:ℕ)(l:List Bin)(i j:Bin):Prop where
 hFy:baH N G C E L
 hFQ:nXC N C L (aND f l) l i j
 bounded:Bounded N (value (j.gap+215100)*unitC C) G C
end ahk.Certificate.a9e
end
