import ProximityPrize.SubmissionLower.ShiftEnds20
import ProximityPrize.SubmissionLower.FlatCount20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000
section
/-! Concavity reduces the whole support triangle to three endpoint tests. -/
noncomputable section
namespace ahk.Shift
variable{b r s p:dZS}{m n x y stop t a z:ℚ}
private def Chord(a x z u v w:ℚ):Prop:=
 (z-x)*u+(x-a)*w≤(z-a)*v
private theorem gez(h:a≤x)(h':x≤z)(p:dZS):
  Chord a x z (p.size a y) (p.size x y) (p.size z y):=by
 unfold Chord dZS.size
 have hu:=sub_nonneg.mpr h
 have hv:=sub_nonneg.mpr h'
 have hw:=sub_nonneg.mpr (h.trans h')
 rw[mul_min_of_nonneg _ _ hw]
 apply le_min
 · apply(add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hv)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)).trans
   linarith only[mul_nonneg (mul_nonneg hv hu) hw]
 apply(add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)
   (mul_le_mul_of_nonneg_left (min_le_right _ _) hu)).trans
 exact le_of_eq (by ring)
private theorem diagonal(p:dZS)(x:ℚ):p.size x x=x*(p.d+3-x):=by
 unfold dZS.size
 exact min_eq_left (le_of_eq (by ring))
private theorem gey(h:a≤x)(h':x≤z)(p:dZS):
  Chord a x z (p.size a a) (p.size x x) (p.size z z):=by
 unfold Chord
 simp only[diagonal]
 linarith only[mul_nonneg (mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h))
  (sub_nonneg.mpr (h.trans h'))]
theorem geB(hx:x≤ m)(hy:y≤n)(hn:0≤n)(hm:n≤ m):
  count m n x y≤count m n m n:=by
 unfold count
 linarith only[mul_le_mul_of_nonneg_right hx hn,
  mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hm)]
private theorem antitone(hp:p.OK m n t)(hy:y≤n):
  p.size m n≤p.size m y:=by
 apply min_le_min le_rfl
 linarith only[mul_nonneg (sub_nonneg.mpr hy)
  (show 0≤2*m-((p.d:ℚ)-p.v+1)-y-n by linarith only[hp.slope,hy])]
private theorem interpolate{u v w i j k:ℚ}
  (hu:gex b r s m n stop u i)(hw:gex b r s m n stop w k)
  (h:a≤x)(h':x≤z)(hz:a<z)
  (hj:(z-a)*count m n v j=(z-x)*count m n u i+(x-a)*count m n w k)
  (hc:∀p:dZS,Chord a x z (p.size u i) (p.size v j) (p.size w k)):
  gex b r s m n stop v j:=by
 have h₁:=hc b
 have h₂:=hc r
 have h₃:=hc s
 unfold Chord at h₁ h₂ h₃
 have hx:=sub_nonneg.mpr h
 have hy:=sub_nonneg.mpr h'
 constructor
 · apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hz.le)
   rcases lt_or_eq_of_le h' with h'|h'
   · linarith only[hj,h₁,h₂,mul_lt_mul_of_pos_left hu.1 (sub_pos.mpr h'),
      mul_le_mul_of_nonneg_left hw.1.le hx]
   have hz':a<x:=h' ▸ hz
   linarith only[hj,h₁,h₂,mul_lt_mul_of_pos_left hw.1 (sub_pos.mpr hz'),
    mul_le_mul_of_nonneg_left hu.1.le hy]
 apply le_of_mul_le_mul_left _ (sub_pos.mpr hz)
 linarith only[hj,h₃,mul_le_mul_of_nonneg_left hu.2 hy,mul_le_mul_of_nonneg_left hw.2 hx]
theorem gUz(hb:b.OK m n (900/1000))(hr:r.OK m n (600/1000))
  (hs:s.OK m n (540/1000))(h₁:gex b r s m n stop 1 1)
  (h₂:gex b r s m n stop n n)(h₃:gex b r s m n stop m n)
  (hY:1≤y)(hX:y≤x)(hx:x≤ m)(hy:y≤n)(hm:n≤ m):
  gex b r s m n stop x y:=by
 have hdiag:gex b r s m n stop y y:=by
  rcases lt_or_eq_of_le (hY.trans hy) with h|h
  · exact interpolate h₁ h₂ hY hy h (by unfold count;ring) (gey hY hy)
  rwa[show y=1 by linarith only[hY,hy,h]]
 have htop:gex b r s m n stop m y:=by
  have h:=geB le_rfl hy (show 0≤n by linarith only[hY,hy]) hm
  exact⟨h.trans_lt (h₃.1.trans_le (add_le_add (antitone hb hy) (antitone hr hy))),
   h.trans (h₃.2.trans (add_le_add le_rfl (antitone hs hy)))⟩
 rcases lt_or_eq_of_le (hX.trans hx) with h|h
 · exact interpolate hdiag htop hX hx h (by unfold count;ring) (gez hX hx)
 exact(show x=y by linarith only[hX,hx,h]) ▸ hdiag
end ahk.Shift
end
end
section
/-! Crop a plane window at the horizontal face and charge the resulting slab. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Geo Geo.Flow baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{m n δ:ℚ}{p:dZS}{x y j l w h:ℕ}
theorem dZS.aQI(hp:p.OK m n δ)
  (hx:(x:ℚ)≤ m)(hy:(y:ℚ)≤n)(hxy:y≤x)(h₁:1≤y)
  (hj:(j:ℚ)<p.size x y):
  ∃w≤p.v,Plane.ajh x y j p.d w:=by
 have hx':x≤p.d+2:=by exact_mod_cast hx.trans hp.agE
 have hy':y≤p.v+1:=by exact_mod_cast hy.trans hp.full
 let w:=min p.v (p.d+y+1-x)
 have hw:w≤p.v:=min_le_left _ _
 have hv:w≤p.d+y+1-x:=min_le_right _ _
 refine⟨w,hw,by unfold w;omega ,by omega,?_⟩
 apply(Nat.cast_lt (α:=ℚ)).mp
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hxy,Nat.cast_ofNat]
 rcases lt_min_iff.mp hj with ⟨h,h'⟩
 by_cases h₀:w=p.v
 · rw[h₀]
   linarith only[h']
 have he:(w:ℚ)+x=p.d+(y:ℚ)+1:=by
  exact_mod_cast (show w+x=p.d+y+1 by unfold w at *;omega)
 linarith only[h,congrArg (· *((x:ℚ)-y)) he]
theorem t7T:a5d 16000000=10/89:=by norm_num[a5d]
theorem t7R(hd:(l:ℚ)≤2*m)(hv:(w:ℚ)≤2*n)
  (hm:m≤153)(hn:n≤50):
  ((hEw h:ℚ)+513)*l+59370*w≤16000000:=by
 have hj:(hEw h:ℚ)≤15488:=by
  exact_mod_cast (show hEw h≤15488 by unfold hEw;split_ifs<;>decide)
 linarith only[hd,hv,hm,hn,mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg l)]
variable{C J:Ideal R}{H P:R}{G:a5j}{s:K}
 {Γ t:Finset K}{Φ:Phase}
theorem gia(hd:dim J=1)(hn:1≤n)(hm:n≤ m):0≤gdI J m n:=
 add_nonneg (mul_nonneg (by linarith only[hm]) (gdM (gdW gdi) hd.le))
  (mul_nonneg (by linarith only[hn]) (gdM (gdW (gdo ..)) hd.le))
/-- Uses the lifted-plane argument of Branch.line_bill72 with an arbitrary cropped window. -/
theorem t7S(b:gc5 C H P m n)(hv:0<bbi H)
  (hl:C≤J)(hq:P∈J)(hj:J.IsPrime)(hd:dim J=1)
  (hs:gdy J 3)(hu:gdy J 0)
  (hz:On G s J Γ)(pk:gc8 G s t h)(ht:gdb Φ h)(hΓ:Γ⊆t)
  (hm:m≤153)(hn:n≤50)
  (hδ:δ≤1)(ht₁:(l:ℚ)≤δ*(2*m-1))(ht₂:(w:ℚ)≤δ*(2*n-1))
  (hp:1≤l)(hw:w≤l)
  (hfitted:∀j:ℕ,(j:ℚ)≤gdJ J→Plane.ajh (bbh H) (bbi H) j l w):
  10/89*(Γ.card:ℚ)≤δ*gdI J m n:=by
 obtain⟨A,hA,hY,hX,ha⟩:=b.branch.over b.prime b.seed
 apply gd4 hj hd hs
 intro E _ _ _ _ _ f hf
 apply gd4 (show(apx true J).IsPrime from hj.comap _)
  (gdT hj hd hs true) (gdV hs true)
 intro E' _ _ _ _ _ f' hf'
 have hfit:Plane.ajh (Plane.total A) A.natDegree (finrank (Generic 1) E') l w:=by
  rw[hX,hY]
  apply hfitted
  rw[←hf'.degree]
  exact gdK hj hd hs true
 have hr:=hfit.span hA (hf'.mMP (hl b.branch.mem) b.branch.free ha)
  (hY.symm ▸ hv) (hf'.m7E (hl b.graph))
 have htop:afd f' l w= ⊤ := top_unique (hr.ge.trans (m7M f'))
 have hs₀:=hf.m7I (d:=l) (w:=w) hf' htop
 simp only[gdD,ite_true] at hs₀
 have hny:1≤n:=le_trans (by exact_mod_cast hv) b.height
 have h₁:(l:ℚ)≤2*m:=by
  linarith only[ht₁,mul_le_mul_of_nonneg_right hδ (show 0≤2*m-1 by linarith only[b.order,hny])]
 have h₂:(w:ℚ)≤2*n:=by
  linarith only[ht₂,mul_le_mul_of_nonneg_right hδ (show 0≤2*n-1 by linarith only[hny])]
 have aav:=hf.m7J (w:=w) (d:=l) hd.le hu hz pk ht hΓ (b.small hj hd hl hq) hw hp
  (t7R h₁ h₂ hm hn) hs₀
 rw[t7T] at aav
 apply aav.trans
 unfold gdI
 linarith only[mul_le_mul_of_nonneg_right ht₁ (gdM (gdW gdi) hd.le),
  mul_le_mul_of_nonneg_right ht₂ (sub_nonneg.mpr (m7O hd.le))]
end ahk.Shift
end
end
section
/-! Line bills on a polar divisor. Multiplicities in the divisor list are retained. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Geo Geo.Flow baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
def due(G:a5j)(s:K)(Γ:Finset K)(J:Ideal R):=
 10/89*((sxz G s Γ J).card-gdJ J)
structure gda(C:Ideal R) (H P:R) (m n:ℚ) (G:a5j) (s:K) (Γ t:Finset K)
  (h:ℕ)(Φ:Phase)(L:List (Ideal R)):Prop where
 law:gc5 C H P m n
 full:gc9 C
 aqR:gc8 G s t h
 arY:gdb Φ h
 sub:Γ⊆t
 clear:Clear C G s Γ
 maxM:m≤153
 maxN:n≤50
 div:Divisor C P 1 L
variable{C J:Ideal R}{H P:R}{m n δ:ℚ}{G:a5j}{s:K}
  {Γ t:Finset K}{h:ℕ}{Φ:Phase}{L:List (Ideal R)}
  {b:dZS}{M N d v:ℕ}
theorem gda.agv(a:gda C H P m n G s Γ t h Φ L)(hJ:J∈L):
  due G s Γ J≤(1/8)*mixed J [frame 1 1] ∨
  (gdy J 3∧gdy J 0):=by
 obtain⟨hp,hl,_,hd⟩:=a.div.has J hJ
 have hv:=gdM (I:=J) (gdW (gdo 1 1)) hd.le
 by_cases hs:gdy J 3
 · by_cases hu:gdy J 0
   · exact .inr ⟨hs,hu⟩
   have h₁:=m7G (gic G s Γ J) hu a.aqR a.arY ((gie ..).trans a.sub)
   left;unfold due
   linarith only[hv,h₁,hGK hp hd hs]
 have hh:=(a.clear.weaken le_rfl (gie G s Γ J)).vertical hp hd hl (hl a.law.graph)
  hs (gic G s Γ J)
 left;unfold due
 linarith only[hv,hh,ggN hd.le]
theorem gda.agu(a:gda C H P m n G s Γ t h Φ L)(hJ:J∈L)
  (hy:0<bbi H)(hδ:1/8≤δ)
  (he:δ*gdI J m n<due G s Γ J):
  gdy J 3∧gdy J 0:=by
 refine(a.agv hJ).resolve_left (fun h=> ?_)
 have hd:=(a.div.has J hJ).2.2.2
 have hn:1≤n:=le_trans (by exact_mod_cast hy) a.law.height
 have hm:=a.law.order
 have hs:mixed J [frame 1 1]≤gdI J m n:=by
  unfold gdI
  linarith only[
   mul_nonneg (show 0≤2*m-2*n by linarith) (gdM (gdW gdi) hd.le),
   mul_nonneg (show 0≤2*n-2 by linarith)
    (gdM (gdW (gdo 1 1)) hd.le)]
 exact he.not_ge ((h.trans (mul_le_mul_of_nonneg_left hs (by norm_num))).trans
  (mul_le_mul_of_nonneg_right hδ (gia hd hn hm)))
private theorem t8r(hfit:Plane.ajh (bbh H) (bbi H) ⌊gdJ J⌋₊ d v):
  ∀j:ℕ,(j:ℚ)≤gdJ J→Plane.ajh (bbh H) (bbi H) j d v:=
 fun _ hj=>⟨hfit.vertical,hfit.horizontal,
  lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_floor hj) _) hfit.size⟩
theorem gda.cropped(a:gda C H P m n G s Γ t h Φ L)(hJ:J∈L)
  (hy:0<bbi H)(hδ:1/8≤δ)(hδ':δ≤1)(hb:b.OK m n δ)
  (hj:gdJ J<b.size (bbh H) (bbi H)):
  due G s Γ J≤δ*gdI J m n:=by
 by_contra! he
 obtain⟨hs,hu⟩:=a.agu hJ hy hδ he
 obtain⟨hp,hl,hq,hd⟩:=a.div.has J hJ
 obtain⟨w,hw,hfit⟩:=dZS.aQI hb a.law.width a.law.height a.law.branch.xy hy
  ((Nat.floor_le (ggN hd.le)).trans_lt hj)
 have hh:=t7S a.law hy hl hq hp hd hs hu (gic G s Γ J)
  a.aqR a.arY ((gie ..).trans a.sub) a.maxM a.maxN hδ' hb.azV
  ((Nat.cast_le.mpr hw).trans hb.vert) hb.pos (hw.trans hb.order) (t8r hfit)
 unfold due at he
 linarith only[he,hh,ggN hd.le]
theorem gda.ggS(a:gda C H P m n G s Γ t h Φ L)(hJ:J∈L)
  (hy:0<bbi H)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=2*n):
  due G s Γ J≤gdI J m n:=by
 by_contra! he
 obtain⟨hs,hu⟩:=a.agu hJ hy (δ:=1) (by norm_num) (by simpa only[one_mul] using he)
 obtain⟨hp,hl,hq,hd⟩:=a.div.has J hJ
 have hD:Plane.srL (bbh H) (bbi H) (⌊gdJ J⌋₊:ℕ) m n:=by
  have hprice:=(m7F a.law.prime a.law.size a.law.cut.proper hp hd hl hq
   (gdW geD) rfl (m6V P) (Submodule.subset_span (by simp))).trans (t8h a.law hy)
  exact⟨by exact_mod_cast hy,by exact_mod_cast a.law.branch.xy,a.law.width,a.law.height,
   a.law.order,(Nat.floor_le (ggN hd.le)).trans hprice⟩
 obtain⟨l,w,hl₀,hw₀,hl₁,hw₁,hfit⟩:=hD.bio hM hN
 have hh:=t7S a.law hy hl hq hp hd hs hu (gic G s Γ J)
  a.aqR a.arY ((gie ..).trans a.sub) a.maxM a.maxN (δ:=1) le_rfl
  (by linarith only[hl₁]) (by linarith only[hw₁]) hl₀ hw₀ (t8r hfit)
 unfold due at he
 linarith only[he,hh,ggN hd.le]
end ahk.Shift
end
end
section
/-! A list accounting lemma for the polar curves with multiplicity. -/
noncomputable section
namespace ahk.Shift
variable{ι:Type*}{L:List ι}{f c j:ι→ℚ}{p g B H T W Z₁:ℚ}
theorem ggQ(h:∀i∈L,f i≤p*c i):
  (L.map f).sum≤p*(L.map c).sum:=by
 induction L with
 | nil=>simp
 | cons i L ih=>
  rw[List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add]
  exact add_le_add (h i List.mem_cons_self) (ih (fun q hq=>h q (List.mem_cons_of_mem _ hq)))
theorem dXb(L:List ι)(f c:ι→ℚ)(p g:ℚ):
  (L.map fun i=>p*f i+g*c i).sum=p*(L.map f).sum+g*(L.map c).sum:=by
 induction L with
 | nil=>simp
 | cons i L ih=>rw[List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
   List.sum_cons,ih];ring
private theorem t8q(hj:∀i∈L,0≤j i){i:ι}(hi:i∈L):
  j i≤(L.map j).sum:=by
 induction L with
 | nil=>simp at hi
 | cons w L ih=>
  have h:=hj w List.mem_cons_self
  have ht:∀i∈L,0≤j i:=fun k hk=>hj k (List.mem_cons_of_mem _ hk)
  rw[List.map_cons,List.sum_cons]
  rcases List.mem_cons.mp hi with rfl|hi
  · apply le_add_of_nonneg_right
    apply List.sum_nonneg
    intro a ha
    obtain⟨k,hk,rfl⟩:=List.mem_map.mp ha
    exact ht _ hk
  exact(ih ht hi).trans (le_add_of_nonneg_left h)
private theorem t8p{i:ι}(hi:i∈L):
  ∃S:List ι,(∀k∈S,k∈L) ∧
   ∀f:ι→ℚ,(L.map f).sum=f i+(S.map f).sum:=by
 obtain⟨A,B,rfl⟩:=List.append_of_mem hi
 refine⟨A++B,?_,?_⟩
 · intro k hk
   simp only[List.mem_append,List.mem_cons] at *
   tauto
 intro f
 rw[List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_append,List.sum_append]
 ring
/-- A line whose bill is too large for the 90% window leaves one of two
    smaller windows for every other line. No uniqueness assumption is needed. -/
theorem gjz(hf:∀i∈L,0≤j i)(hc:(L.map c).sum≤T)
  (hj:(L.map j).sum≤H)
  (hlo:H<B+W)(hhi:H≤p+Z₁)
  (h₀:∀i∈L,j i<B→f i≤900/1000*c i)
  (h₁:∀i∈L,j i<W→f i≤600/1000*c i)
  (h₂:∀i∈L,j i<Z₁→f i≤540/1000*c i)
  (h₃:∀i∈L,900/1000*c i<f i→j i≤p →
   f i+600/1000*(T-c i)≤g)
  (h₄:∀i∈L,900/1000*c i<f i→j i≤H →
   f i+540/1000*(T-c i)≤g)
  (hdisc:900/1000*T≤g):
  (L.map f).sum≤g:=by
 by_cases h:∀i∈L,f i≤900/1000*c i
 · exact(ggQ h).trans ((mul_le_mul_of_nonneg_left hc (by norm_num)).trans hdisc)
 push Not at h
 obtain⟨i,hi,he⟩:=h
 obtain⟨S,hS,hcut⟩:=t8p hi
 have hbig:B≤j i:=le_of_not_gt (fun h=>he.not_ge (h₀ _ hi h))
 have htail:∀k∈S,j i+j k≤H:=by
  intro k hk
  rw[hcut j] at hj
  exact(add_le_add le_rfl (t8q (fun w hw=>hf _ (hS w hw)) hk)).trans hj
 rw[hcut c] at hc
 rw[hcut f]
 rcases le_or_gt (j i) p with hl|hr
 · have ho:∀k∈S,f k≤600/1000*c k:=fun k hk=>
    h₁ k (hS _ hk) (by linarith only[htail k hk,hlo,hbig])
   linarith only[ggQ ho,h₃ i hi he hl,hc]
 have ho:∀k∈S,f k≤540/1000*c k:=fun k hk=>
  h₂ k (hS _ hk) (by linarith only[htail k hk,hhi,hr])
 linarith only[ggQ ho,h₄ i hi he ((t8q hf hi).trans hj),hc]
end ahk.Shift
end
end
section
/-! Apply a rank ticket to one expensive curve and price the rest by a cropped slab. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Shift
open Module Geo Geo.Flow baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C J:Ideal R}{H P:R}{m n δ A B ρ j:ℚ}{G:a5j}{s:K}
  {Γ t:Finset K}{h:ℕ}{Φ:Phase}{L:List (Ideal R)}
  {b:dZS}{M N l w:ℕ}
theorem gda.capacity(a:gda C H P m n G s Γ t h Φ L)(hn:1≤n):
  (L.map fun J=>gdI J m n).sum≤total C H m n m n:=by
 unfold gdI total
 rw[dXb]
 exact add_le_add (mul_le_mul_of_nonneg_left
   ((tTP a.law a.div).trans (t7I a.law a.full a.law.height))
    (by linarith only[a.law.order]))
  (mul_le_mul_of_nonneg_left
   ((t7L a.law a.full a.div).trans (t7J a.law a.full a.law.width))
    (by linarith only[hn]))
def residual(C:Ideal R)(H:R)(m n A:ℚ):=
 total C H m n m n-(gdp m n m n-A)*bbf H/2
theorem gda.minimum(a:gda C H P m n G s Γ t h Φ L)(hn:1≤n)
  (hr:δ≤1)(hA:δ*gdp m n m n≤A):
  δ*total C H m n m n≤residual C H m n A:=by
 have hu:=t7H a.law a.full (show 0≤n by linarith)
 have hv:=dXU a.law a.full (show 0≤ m by linarith only[hn,a.law.order])
 have hx:gdp m n m n*bbf H≤2*total C H m n m n:=by
  unfold gdp total
  linarith only[mul_le_mul_of_nonneg_left hu (show 0≤2*m-2*n by linarith only[a.law.order]),
   mul_le_mul_of_nonneg_left hv (show 0≤2*n-1 by linarith)]
 unfold residual
 linarith only[mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr),
  mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (bbf H))]
theorem gda.ticket(a:gda C H P m n G s Γ t h Φ L)(hy:0<bbi H)
  (hl:(l:ℚ)+1=2*m)(hw:(w:ℚ)+1=2*n)(h₀:1≤w)(h₁:w≤l)(h₂:2≤l)
  (heps:t5J h l w)(ht:atH m n A ρ j)
  (hJ:J∈L)(he:900/1000*gdI J m n<due G s Γ J)(hj:gdJ J≤j):
  due G s Γ J+ρ*(total C H m n m n-gdI J m n)≤residual C H m n A:=by
 obtain⟨hp,hle,hP,hd⟩:=a.div.has J hJ
 obtain⟨hs,hu⟩:=a.agu hJ hy (by norm_num) he
 obtain⟨z,r,d₂,hz,hz',ep⟩:=ht
 have hny:1≤n:=le_trans (by exact_mod_cast hy) a.law.height
 have hpc:=gib hp hd hs a.law.order (by linarith only[hny])
 have nn:=ggN hd.le
 rcases t6Y a.law a.full hy hle hP hp hd hu hs (gic G s Γ J)
  a.aqR a.arY.low a.arY.high ((gie ..).trans a.sub)
  ((gdK hp hd hs true).trans hj) a.law.width a.law.height hl hw h₀ h₁ h₂ heps
  ep hz hz' le_rfl le_rfl with hc|hc
 · unfold due at he
   linarith only[hc,hpc,he,nn,gia hd hny a.law.order]
 unfold due residual
 linarith only[hc,nn,mul_le_mul_of_nonneg_left hpc ep.r0]
theorem gda.mQC(a:gda C H P m n G s Γ t h Φ L)(hy:0<bbi H)
  (hM:(M:ℚ)=2*m)(hN:(N:ℚ)=2*n)(heps:t5J h (M-1) (N-1))
  (hchecks:dZu m n A B):
  (L.map (due G s Γ)).sum≤residual C H m n A:=by
 have hny:1≤n:=le_trans (by exact_mod_cast hy) a.law.height
 rcases hchecks.afn with h|h
 · have hs:=ggQ (c:=fun J=>gdI J m n) (L:=L) (f:=due G s Γ) (p:=1)
    (fun _ hJ=>by rw[one_mul];exact a.ggS hJ hy hM hN)
   rw[one_mul] at hs
   exact(hs.trans (a.capacity hny)).trans
    (by simpa only[one_mul] using a.minimum hny (δ:=1) le_rfl (by simpa using h))
 obtain⟨h₃,h₄,b,r,v,stop,top,hb,hr,hv,hx,hy',hz,hu,hfirst,hlast⟩:=h
 have hM':3≤M:=by exact_mod_cast h₃.trans_eq hM.symm
 have hN':2≤N:=by exact_mod_cast (show(2:ℚ)≤N by linarith only[hny,hN])
 have hNM:N≤M:=by exact_mod_cast (show(N:ℚ)≤M by linarith only[a.law.order,hM,hN])
 have hl:((M-1:ℕ):ℚ)+1=2*m:=by rw[←hM];exact_mod_cast Nat.sub_add_cancel (by omega:1≤M)
 have hw:((N-1:ℕ):ℚ)+1=2*n:=by rw[←hN];exact_mod_cast Nat.sub_add_cancel (by omega:1≤N)
 obtain⟨hlo,hhi⟩:=gUz hb hr hv hx hy' hz
  (show 1≤(bbi H:ℚ) by exact_mod_cast hy)
  (Nat.cast_le.mpr a.law.branch.xy) a.law.width a.law.height a.law.order
 have htop:t7K H m n≤top:=
  (geB a.law.width a.law.height (by linarith only[hny]) a.law.order).trans hu
 exact gjz (fun J hJ=>ggN (a.div.has J hJ).2.2.2.le)
  (a.capacity hny) (ggM a.law hy a.div) hlo hhi
  (fun _ hJ=>a.cropped hJ hy (by norm_num) (by norm_num) hb)
  (fun _ hJ=>a.cropped hJ hy (by norm_num) (by norm_num) hr)
  (fun _ hJ=>a.cropped hJ hy (by norm_num) (by norm_num) hv)
  (fun _ hJ he hj=>a.ticket hy hl hw (by omega) (by omega) (by omega) heps hfirst hJ he hj)
  (fun _ hJ he hj=>a.ticket hy hl hw (by omega) (by omega) (by omega) heps hlast hJ he (hj.trans htop))
  (a.minimum hny (by norm_num) h₄)
end ahk.Shift
end
end
