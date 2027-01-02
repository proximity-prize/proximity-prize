import ProximityPrize.SubmissionLower.PeakCoast7117
import ProximityPrize.SubmissionLower.Axis52
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 300000000
set_option maxRecDepth 72000
set_option synthInstance.maxHeartbeats 180000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
/- AtlasPowerGrowth71 -/
noncomputable section
namespace baw.baA
open Module MvPolynomial abk.Geometry
open scoped Classical
variable{σ K L:Type} [Field K][Field L][Algebra K L]
local notation "R" => MvPolynomial σ K
variable{A B:Submodule K (MvPolynomial σ K)}{φ:MvPolynomial σ K →ₐ[K] L}
variable{P:Ideal (MvPolynomial σ K)}{n:ℕ}
section
theorem suW(n a:ℕ):
  Coeff (fun i:ℕ=>(↑(a*i^n):ℤ)) n ((n.factorial:ℤ)*a):=by
 induction n with
 | zero=>exact⟨0,by simp⟩
 | succ n ih=>
  have h:=ssE ih 1 0
  convert h using 1
  · ext m;simp[pow_succ];ring
  · simp[Nat.factorial_succ];ring
theorem suw{f:ℕ→ℕ}{r:ℤ}
  (hc:Coeff (fun i=> ↑(f i)) n r)(hr:0<r):Growth f n:=by
 constructor
 · let a:=r.toNat+1
   have ha:r<(n.factorial:ℤ)*a:=by
    have hp:(1:ℤ)≤n.factorial:=by exact_mod_cast Nat.factorial_pos n
    have hl:r<(a:ℤ):=by unfold a;omega
    exact hl.trans_le (le_mul_of_one_le_left (by positivity) hp)
   obtain⟨k,hk⟩:=ssF (suW n a) (swN hc (-1))
   obtain⟨p,hp⟩:=stF (d:=n)
    (f:=fun i=>(↑(a*i^n):ℤ)+(-1)*(f i:ℤ))
    (show ∃k, ∀i≥k,_ from ⟨k,fun i hi=>by rw[hk i hi];omega⟩)
   exact⟨p,a,fun i hi=>by have:=hp i hi;omega⟩
 · rintro j rfl ⟨m,b,hb⟩
   have hl:=hc.compare (ssG (suW j b) (Nat.lt_succ_self j))
    ⟨m,fun i hi=>by exact_mod_cast hb i hi⟩
   omega
end
/- AtlasPrimeGrowth71 -/
section
theorem rYD.cover(h:rYD φ)
  {A:Submodule K L}
  (hA : (1:L) ∈ A) (vars : ∀ i, φ («X» i) ∈ A) : Cover A := by
 have hp (f:MvPolynomial σ K):∃m:ℕ,φ f∈A^m:=by
  induction f using MvPolynomial.induction_on with
  | C a=>
   refine⟨0,?_⟩
   rw[show C a=algebraMap K (MvPolynomial σ K) a from rfl,φ.commutes]
   simp
  | add p q h1 h2=>
   obtain⟨m,hm⟩:=h1
   obtain⟨n,hn⟩:=h2
   refine⟨max m n,?_⟩
   rw[map_add]
   exact Submodule.add_mem _ (sv7 hA (le_max_left _ _) hm) (sv7 hA (le_max_right _ _) hn)
  | mul_X p i h1=>
   obtain⟨m,hm⟩:=h1
   refine⟨m+1,?_⟩
   rw[map_mul,pow_succ]
   exact Submodule.mul_mem_mul hm (vars i)
 apply ssR
 intro x
 obtain⟨p,q,hq,rfl⟩:=h x
 obtain⟨m,hm⟩:=hp p
 obtain⟨n,hn⟩:=hp q
 refine⟨max m n,φ q,hq,sv7 hA (le_max_right _ _) hn,?_⟩
 rw[mul_div_cancel₀ _ hq]
 exact sv7 hA (le_max_left _ _) hm
theorem swk(φ:R →ₐ[K] L)(A B:Submodule K R)
  [Module.Finite K A][Module.Finite K B]:
  H (A.map φ.toLinearMap) (B.map φ.toLinearMap)=a9o A B (RingHom.ker φ):=by
 funext i j
 have he:baw.cell (A.map φ.toLinearMap) (B.map φ.toLinearMap) (i,j) =
   (cell A B i j).map φ.toLinearMap:=by
  change (A.map φ.toLinearMap)^i*(B.map φ.toLinearMap)^j=_
  rw[←swO,←swO φ B,swP,swP,swQ,
    one_pow,one_pow,one_mul,swO,cell]
 rw[H,srS,he,a9o,ssH]
theorem swj(φ:R →ₐ[K] L)(A:Submodule K R)
  (h:amg A)(i:ℕ):
  col (RingHom.ker φ) (A^i)=term (A.map φ.toLinearMap) i:=by
 have:=(h.pow i).2
 rw[ssH,term,Rk,←swO φ A,swP,one_pow,swO]
theorem swa[Finite σ][Infinite K](φ:R →ₐ[K] L)(h:amg A)(ha:ifa A):
  Growth (Rk (A.map φ.toLinearMap)) (dim (RingHom.ker φ)):=by
 have:=h.2
 have h':=ifH (RingHom.ker φ) h ha le_rfl
 simp_rw [swj φ A h] at h'
 apply suw h'
 have hp:=pta (RingHom.ker_isPrime φ).ne_top h ha
 rw[deg,mixed] at hp
 exact_mod_cast hp
end
/- AtlasPrimeIndex71 -/
section
variable[Fintype σ][Infinite K]
theorem suc(hm:rYD φ)(ha:ifa A)(hA:amg A)
  (hB:amg B)(hx:∀i,MvPolynomial.X i∈A)(hy:∀i,MvPolynomial.X i∈B)
  {u v:ℕ}(hg:Growth (Rk (A.map φ.toLinearMap)) (u+v))
  (hd:dim (RingHom.ker φ)≤u+v):
  ∃r:ℕ,Degree (H (A.map φ.toLinearMap) (B.map φ.toLinearMap)) u v r ∧
   mixed (RingHom.ker φ) (List.replicate v B ++ List.replicate u A)=r:=by
 have h₁:(1:L)∈A.map φ.toLinearMap:=⟨1,hA.1,map_one φ⟩
 have h₂:(1:L)∈B.map φ.toLinearMap:=⟨1,hB.1,map_one φ⟩
 have:=hA.2
 have:=hB.2
 obtain⟨r,_,hr⟩:=ss1 h₁ h₂
  (hm.cover h₁ (fun i=>Submodule.mem_map_of_mem (hx i)))
  (hm.cover h₂ (fun i=>Submodule.mem_map_of_mem (hy i))) u v hg
 refine⟨r,hr,?_⟩
 obtain⟨k,hk⟩:=sxx ha hA hB hd
 obtain⟨t,ht⟩:=hr
 have he:=swk φ A B
 rw[he] at ht
 have h:=(hk (t+k) (t+k) (by omega) (by omega)).symm.trans
  (ht _ _ (by omega) (fun _=>by omega) (fun _=>by omega))
 rw[mixed,h,Int.cast_natCast]
theorem sua(hm:rYD φ)(hA:amg A)(hB:amg B)
  (hx:∀i,MvPolynomial.X i∈A)(hy:∀i,MvPolynomial.X i∈B)
  (hg:Growth (Rk (A.map φ.toLinearMap)) (n+2))
  (hd:dim (RingHom.ker φ)≤n+2):
  mixed (RingHom.ker φ) (List.replicate (n+2) A) *
   mixed (RingHom.ker φ) (B::B::List.replicate n A) ≤
   mixed (RingHom.ker φ) (B::List.replicate (n+1) A)^2:=by
 have h₁:(1:L)∈A.map φ.toLinearMap:=⟨1,hA.1,map_one φ⟩
 have h₂:(1:L)∈B.map φ.toLinearMap:=⟨1,hB.1,map_one φ⟩
 have:=hA.2
 have:=hB.2
 have hf (u v:ℕ):=suc hm (ifg hA.1 hx) hA hB hx hy (u:=u) (v:=v)
 obtain⟨r,hr,pr⟩:=hf (u:=n+2) (v:=0) hg hd
 obtain⟨s,hs,ps⟩:=hf (u:=n+1) (v:=1) hg hd
 obtain⟨t,ht,pt⟩:=hf (u:=n) (v:=2) hg hd
 have he:=svo h₁ h₂
  (hm.cover h₁ (fun i=>Submodule.mem_map_of_mem (hx i)))
  (hm.cover h₂ (fun i=>Submodule.mem_map_of_mem (hy i))) n 0 hg hr hs ht
 simp only[List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append] at pr ps pt ⊢
 rw[pr,pt,ps]
 exact_mod_cast he
theorem st9(hm:rYD φ)(hA:amg A)(hB:amg B)
  (hx:∀i,MvPolynomial.X i∈A)(hg:Growth (Rk (A.map φ.toLinearMap)) (n+2))
  (hd:dim (RingHom.ker φ)≤n+2):
  mixed (RingHom.ker φ) (List.replicate (n+2) A) *
   mixed (RingHom.ker φ) (B::B::List.replicate n A) ≤
   mixed (RingHom.ker φ) (B::List.replicate (n+1) A)^2:=by
 have hy:∀i,MvPolynomial.X i∈A*B:=fun i=>le_prod hB.1 (hx i)
 have h:=sua hm hA (hA.mul hB) hx hy hg hd
 have hl:=hEW.replicate hA n
 have hs:dim (RingHom.ker φ)≤(A::List.replicate n A).length+1:=by simpa using hd
 have hb:dim (RingHom.ker φ)≤(B::List.replicate n A).length+1:=by simpa using hd
 have ht:dim (RingHom.ker φ)≤(A*B::List.replicate n A).length+1:=by simpa using hd
 simp only[List.replicate_succ] at h ⊢
 rw[ptm (hl.cons (hA.mul hB)) ht hA hB,
  ptn ((hl.cons (hA.mul hB)).cons hA) (by simpa using hd) (List.Perm.swap _ _ _),
  ptn ((hl.cons (hA.mul hB)).cons hB) (by simpa using hd) (List.Perm.swap _ _ _),
  ptm (hl.cons hA) hs hA hB,ptm (hl.cons hB) hb hA hB,
  ptn ((hl.cons hB).cons hA) (by simpa using hd) (List.Perm.swap _ _ _)] at h
 linarith only[h]
theorem srt(hp:P.IsPrime)(hA:amg A)(hB:amg B)
  (hx:∀i,MvPolynomial.X i∈A)(hd:dim P=n+2):
  mixed P (List.replicate (n+2) A) *
   mixed P (B::B::List.replicate n A) ≤
   mixed P (B::List.replicate (n+1) A)^2:=by
 have hu:=swa (bb3 P) hA (ifg hA.1 hx)
 have h:=st9 (rYI P) hA hB hx (n:=n)
 rw[bb6,hd] at hu
 rw[bb6] at h
 exact h hu hd.le
end
end baw.baA
end
namespace ahk.aeH
theorem sth(a b c:ℚ)
  (h:∀n:ℕ,(n:ℚ)^2*a≤((n:ℚ)*b+c)^2):a≤b^2:=by
 by_contra! hn
 have hp:=sub_pos.mpr hn
 obtain⟨n,hn⟩:=exists_nat_gt (max 1 ((2*b*c+c^2)/(a-b^2)))
 have ha:1<(n:ℚ):=lt_of_le_of_lt (le_max_left _ _) hn
 have hb:=(div_lt_iff₀ hp).mp (lt_of_le_of_lt (le_max_right _ _) hn)
 have hc:=mul_lt_mul_of_pos_left hb (show 0<(n:ℚ) by linarith)
 linarith only[h n,hc,mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg c)]
theorem sxr{w x t v u:ℚ}
  (hw:0≤w)(hu:0<u)(hwy:w≤v)(hvx:2*v≤x)
  (hi:w*(u^2*x+2*u*v*t)≤(u*v+v*u)^2):
  w*(t+u)≤x*u:=by
 rcases hw.eq_or_lt with he|he
 · rw[←he,zero_mul]
   exact mul_nonneg (by linarith only[hw,hwy,hvx]) hu.le
 have hv:=he.trans_le hwy
 apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (by norm_num:(0:ℚ)<2) hu) hv)
 linarith only[hi,mul_le_mul_of_nonneg_left hvx (mul_nonneg hw (sq_nonneg u)),
  mul_le_mul_of_nonneg_left hvx (mul_nonneg (mul_nonneg (by norm_num:(0:ℚ)≤2)
   (sq_nonneg u)) hv.le)]
end ahk.aeH
noncomputable section
namespace baw.baA
open Module MvPolynomial abk.Geometry
open scoped Classical
variable{σ K:Type} [Field K][Fintype σ][Infinite K]
variable{A B C:Submodule K (MvPolynomial σ K)}{P:Ideal (MvPolynomial σ K)}
private theorem suE(h:amg A):hEW [A]:=by simpa[hEW] using h
private theorem suF(hh:dim P=2)(ha:amg A)(hb:amg B):
  mixed P [A,B]=mixed P [B,A]:=
 ptn ((suE hb).cons ha) hh.le (List.Perm.swap _ _ [])
private theorem suD(hh:dim P=2)(ha:amg A)(hb:amg B):
  ∃n:ℕ,mixed P [A,B]=n:=by
 have h:=sxw (I:=P) ((suE hb).cons ha) hh.le
 refine⟨(symbol P [A,B]).toNat,?_⟩
 unfold mixed
 rw[←Int.cast_natCast,Int.toNat_of_nonneg h]
theorem svs(hp:P.IsPrime)(hh:dim P=2)(ha:amg A)(hb:amg B):
  mixed P [A,A]*mixed P [B,B]≤mixed P [A,B]^2:=by
 let L:=standard σ K
 have hl:amg L:=ptD _ _
 apply ahk.aeH.sth _ _ (mixed P [L,B])
 intro n
 have hn:=ha.pow n
 have hq:=hn.mul hl
 have hsub:A^n≤A^n*L:=le_prod hl.1
 have hx:∀i,MvPolynomial.X i∈A^n*L:=by
  rw[mul_comm]
  exact fun i=>le_prod hn.1 (show MvPolynomial.X i∈L from
   by simp[L,standard,mem_restrictTotalDegree])
 have hh₁:=srt hp hq hb hx (n:=0) hh
 change mixed P [A^n*L,A^n*L]*mixed P [B,B]≤mixed P [B,A^n*L]^2 at hh₁
 rw[suF hh hb hq,ptm (suE hb) hh.le hn hl,
  hJv (suE hb) hh.le ha] at hh₁
 have hle:(n:ℚ)^2*mixed P [A,A]≤mixed P [A^n*L,A^n*L]:=by
  have hs:=hJu (suE hn) hh.le hn hq hsub
  rw[suF hh hq hn] at hs
  have ht:=hs.trans (hJu (suE hq) hh.le hn hq hsub)
  rw[hJv (suE hn) hh.le ha,suF hh ha hn,
   hJv (suE ha) hh.le ha] at ht
  linarith only[ht]
 rw[←mul_assoc]
 exact(mul_le_mul_of_nonneg_right hle
  (gdM ((suE hb).cons hb) hh.le)).trans hh₁
theorem svu(hp:P.IsPrime)(hh:dim P=2)
  (ha:amg A)(hb:amg B)(hc:amg C)
  (hu:0<mixed P [A,C])
  (h₁:mixed P [A,A]≤mixed P [A,B])
  (h₂:2*mixed P [A,B]≤mixed P [B,B]):
  mixed P [A,A]*(mixed P [B,C]+mixed P [A,C])≤mixed P [B,B]*mixed P [A,C]:=by
 obtain⟨u,he⟩:=suD hh ha hc
 obtain⟨v,hf⟩:=suD hh ha hb
 let D:=B^u*C^v
 have hbu:=hb.pow u
 have hcv:=hc.pow v
 have hd:amg D:=hbu.mul hcv
 have hw:=gdM ((suE ha).cons ha) hh.le
 have ht:=gdM ((suE hc).cons hc) hh.le (I:=P)
 have h₃:=svs hp hh ha hd
 have hsum {E:Submodule K (MvPolynomial σ K)} (h:amg E):
   mixed P [E,D]=(u:ℚ)*mixed P [B,E]+v*mixed P [C,E]:=by
  rw[suF hh h hd]
  unfold D
  rw[ptm (suE h) hh.le hbu hcv,hJv (suE h) hh.le hb,
   hJv (suE h) hh.le hc]
 rw[hsum hd,hsum hb,hsum hc,hsum ha,suF hh hc hb,
  suF hh hb ha,suF hh hc ha,←he,←hf] at h₃
 apply ahk.aeH.sxr hw hu h₁ h₂
 linarith only[h₃,mul_nonneg (mul_nonneg hw (sq_nonneg (mixed P [A,B]))) ht]
end baw.baA
end
section
/- IrisGeoDirectPlane -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.Flow
open Module Submodule baw baw.baA abk.Geometry ahk.Dual
variable{Z₀:Ideal R}{F:R}{d:ℕ}{k u l w:ℚ}
local notation "U" => gdh
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem m9t(q:baC Z₀ F d)(hp:Z₀.IsPrime)(hd:dim Z₀=3)
  (hi:lWr Z₀= ⊥)(hv:dim (ggH Z₀)=3)(hx:1≤bbh F)
  (hy:bbi F=1)(hu:0≤u)(hl:0≤l):
  row (bbh F) (bbi F) (m7Q F) k u l w (geH Z₀) ≤
   u*(geL Z₀+geH Z₀ B₁ B₁)+l*(geK Z₀+bbh F*geL Z₀)+
   a5d k*extra (bbh F) (bbi F) (geE Z₀) (geF Z₀) w:=by
 have hs:=geO hi
 have hw:=suv hp hd hv
 rw[sui q] at hw
 have hₓ:(1:ℚ)≤bbh F:=by exact_mod_cast hx
 have hU:geH Z₀ U S=(d:ℚ)*bbi F:=(geJ hp hd hs gdi).trans q.value
 have hL:geH Z₀ B₁ S=(d:ℚ)*bbh F:=(geJ hp hd hs (gdo ..)).trans q.total
 have hM:geH Z₀ B₂ S=2*geE Z₀:=by
  rw[geJ hp hd hs (gdo ..),geE];ring
 have hv':geH Z₀ B₂ U=geL Z₀:=rfl
 rw[row,hU,hL,hM,hv',sui q]
 apply add_le_add
 · apply add_le_add
   · apply mul_le_mul_of_nonneg_left _ hu
     rw[hy,Nat.cast_one]
     exact le_of_eq (by ring)
   apply mul_le_mul_of_nonneg_left _ hl
   linarith only[sus hd,mul_le_mul_of_nonneg_left hw
    (show 0≤(bbh F:ℚ)-1/2 by linarith only[hₓ])]
 rw[extra,ggv q]
 exact le_of_eq (by ring)
end ahk.Geo.Flow
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.nkt
open abk.Geometry MvPolynomial Finset Flow baE baw baw.baA baw.nUE ahk.Certificate.a9e.Section
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
/- IrisHollowSlots -/
section
variable{P:Ideal R}{n m k:ℕ}{axis:Bool}
abbrev view(e:Fin n→Fin 5) (P:Ideal R):=
 P.comap (rename e:MvPolynomial (Fin n) Ω →ₐ[Ω] R)
theorem mke(P:Ideal R)(e:Fin m→Fin 5)(f:Fin n→Fin m):
  (view e P).comap (rename f:MvPolynomial (Fin n) Ω →ₐ[Ω] _)=view (e ∘ f) P:=by
 ext g
 simp only[view,Ideal.mem_comap,rename_rename]
theorem lower(hp:P.IsPrime)(e:Fin n→Fin 5)(f:Fin m→Fin 5)
  (h:∀i, ∃j,f j=e i):dim (view e P)≤dim (view f P):=by
 choose k hk using h
 have he:f ∘ k=e:=funext hk
 have hq:(view f P).IsPrime:=hp.comap _
 have hd:=ie7 (rename k) hq
 rw[mke,he] at hd
 exact hd
theorem equal(hp:P.IsPrime)(e:Fin n→Fin 5)(f:Fin m→Fin 5)
  (h:∀i, ∃j,f j=e i)(h':∀i, ∃j,e j=f i):
  dim (view e P)=dim (view f P):=
 (lower hp e f h).antisymm (lower hp f e h')
def reorder:Fin 5→Fin 5:= ![0,3,4,1,2]
def sxs:Fin 5→Fin 5:= ![0,2,1,3,4]
def three:Fin 3→Fin 5:= ![0,3,4]
abbrev mT1(P:Ideal R):=view sxs P
abbrev sorted(P:Ideal R):=view reorder P
theorem st7(hp:P.IsPrime)(e:Fin 5→Fin 5)(he:Function.Surjective e):
  dim (view e P)=dim P:=by
 have h:=equal hp e id (fun i=>⟨e i,rfl⟩) he
 have h₀:view id P=P:=by ext x;simp[view]
 rwa[h₀] at h
theorem sxd(hp:P.IsPrime):dim (sorted P)=dim P:=
 st7 hp _ (fun i=>⟨(![0,3,4,1,2]:Fin 5→Fin 5) i,by fin_cases i<;>rfl⟩)
theorem sxu(hp:P.IsPrime):dim (mT1 P)=dim P:=
 st7 hp _ (fun i=>⟨sxs i,by fin_cases i<;>rfl⟩)
theorem swY(h:Parent P axis)(e:Fin n→Fin 5)
  (he:∀i, ∃j,e j=rqv slots i):2≤dim (view e P):=by
 have hh:=lower h.prime (rqv slots) e he
 change dim (lWr P)≤_ at hh
 rwa[h.dGM,pwB,Fintype.card_fin] at hh
theorem f3x(h:Parent P axis):2≤dim (ggH P):=by
 apply swY h rRx
 intro i;fin_cases i
 · exact⟨2,rfl⟩
 exact⟨3,rfl⟩
theorem sxI(h:Parent P axis)(hv:dim (ggH P)=2):
  dim (view three P)=2:=by
 apply le_antisymm
 · rw[←hv]
   exact lower h.prime three rRx (fun i=>⟨(![0,2,3]:Fin 3→Fin 4) i,
    by fin_cases i<;>rfl⟩)
 exact swY h three (fun i=>⟨i.succ,by fin_cases i<;>rfl⟩)
end
section
variable{P:Ideal R}{axis:Bool}{F:R}{d:ℕ}
/- IrisHollowPlane -/
section
theorem sxe(P:Ideal R):psN (sorted P)=view three P:=by
 have he:reorder ∘ rqG slots=three:=by funext i;fin_cases i<;>rfl
 rw[←he]
 exact mke ..
theorem swt(hp:P.IsPrime):
  dim (rPs 3 (sorted P))=dim (ggH P):=by
 unfold rPs sorted rPm
 rw[mke]
 exact equal hp (reorder ∘ rPt 3) rRx
  (fun i=>⟨(![0,2,3,1]:Fin 4→Fin 4) i,by fin_cases i<;>rfl⟩)
  (fun i=>⟨(![0,3,1,2]:Fin 4→Fin 4) i,by fin_cases i<;>rfl⟩)
theorem sws(hp:P.IsPrime):
  dim (rPs 4 (sorted P))=dim (ggH (mT1 P)):=by
 unfold rPs sorted rPm ggH mT1
 rw[mke,mke]
 exact equal hp (reorder ∘ rPt 4) (sxs ∘ rRx)
  (fun i=>⟨(![0,2,3,1]:Fin 4→Fin 4) i,by fin_cases i<;>rfl⟩)
  (fun i=>⟨(![0,3,1,2]:Fin 4→Fin 4) i,by fin_cases i<;>rfl⟩)
theorem swu(h:Parent P axis)(hv:dim (ggH P)=2):
  dim (ggH (mT1 P))=3:=by
 have hs:(sorted P).IsPrime:=h.prime.comap _
 have hd:dim (rPs 3 (sorted P))<dim (sorted P):=by
  rw[swt h.prime,hv,sxd h.prime,h.size]
  decide
 rw[←sws h.prime,rPa hs hd,sxe,ao3
  (I:=view three P) (h.prime.comap _),sxI h hv]
theorem sxJ:Function.Injective three:=by
 intro i j;fin_cases i<;>fin_cases j<;>decide
theorem svC(h:Parent P axis)(hv:dim (ggH P)=2)
  (q:baC (mT1 P) F d):bbi F=0:=by
 obtain⟨p,hp,he⟩:=sjW h.prime sxJ
  (show dim (view three P)+1=Fintype.card (Fin 3) by rw[sxI h hv,Fintype.card_fin])
 have hm:rename three p∈P:=by
  change p∈view three P
  rw[view,he]
  exact Ideal.mem_span_singleton_self _
 have hu:sxs ∘ three=three:=by funext i;fin_cases i<;>rfl
 have hs:rename three p∈mT1 P:=by
  rw[mT1,view,Ideal.mem_comap,rename_rename,hu]
  exact hm
 have hz (i:Fin 5) (hi:i=1∨i=2):degreeOf i (rename three p)=0:=by
  by_contra hh
  obtain⟨j,_,hj⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hh)
  subst i
  fin_cases j<;>revert hi<;>decide
 exact Nat.eq_zero_of_le_zero ((syc 1 ((q.test _ (hz 2 (.inr rfl))).mp hs)
  hp.ne_zero).trans (hz 1 (.inl rfl)).le)
theorem aAn(hw:degreeOf 2 F=0)(hy:bbi F=0):
  rename sxs F=F:=by
 obtain⟨p,hp⟩:=exists_rename_eq_of_vars_subset_range F three sxJ (by
  intro i hi
  have hn:=mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · exact⟨0,rfl⟩
  · exact(hn hy).elim
  · exact(hn hw).elim
  · exact⟨1,rfl⟩
  exact⟨2,rfl⟩)
 have hu:sxs ∘ three=three:=by funext i;fin_cases i<;>rfl
 rw[←hp,rename_rename,hu]
theorem swJ(q:baC (mT1 P) F d)(hy:bbi F=0):F∈P:=by
 have hh:=q.mem
 rwa[mT1,view,Ideal.mem_comap,aAn q.free hy] at hh
theorem nkI(h:Parent P axis)(hv:dim (ggH P)=2):
  ∃F d,baC (mT1 P) F d∧bbi F=0∧F∈P:=by
 obtain⟨F,d,q⟩:=sv5 (P:=mT1 P) (h.prime.comap _)
  ((sxu h.prime).trans h.size) (swu h hv)
 exact⟨F,d,q,svC h hv q,swJ q (svC h hv q)⟩
end
/- IrisHollowWidth -/
section
variable{l:List System}
open ahk.Height
abbrev stY:R →ₐ[Ω] R:=rename sxs
theorem swap_inj:Function.Injective sxs:=by
 intro i j;fin_cases i<;>fin_cases j<;>decide
theorem ssr(i:Fin 5)(hi:sxs i=i):
  carry stY (j4Q Ω (v i:R))=j4Q Ω (v i:R):=by
 simp[carry,stY,j4Q,Submodule.map_span,hi]
theorem ssv:carry stY gdh=gdh:=ssr _ rfl
theorem sst:carry stY S=S:=by rw[rOM,ssr _ rfl]
theorem ssu:carry stY T=T:=by rw[ps9,ssr _ rfl]
theorem sss:carry stY (frame 1 1)≤frame 1 2:=by
 rintro _ ⟨f,hf,rfl⟩
 change rename sxs f∈frame 1 2
 rw[frame,ba8,mem_restrictSupport_iff]
 intro m hm
 rw[Finset.mem_coe,support_rename_of_injective swap_inj] at hm
 obtain⟨a,ha,rfl⟩:=Finset.mem_image.mp hm
 change f∈frame 1 1 at hf
 rw[frame,ba8,mem_restrictSupport_iff] at hf
 have h₁:a 0+a 1+a 2≤1:=(hf ha).1
 have h₂:a 3≤0:=(hf ha).2.2 0
 have h₃:a 4≤0:=(hf ha).2.2 1
 have he (i:Fin 5):Finsupp.mapDomain sxs a (sxs i)=a i:=
  Finsupp.mapDomain_apply_of_injective swap_inj _ _
 let b:=Finsupp.mapDomain sxs a
 change b (sxs 0)+b (sxs 2)+b (sxs 1)≤1 ∧
  b (sxs 2)+2*b (sxs 1)≤2∧ ∀j:Fin 2,b (rqv slots j)≤_
 unfold b
 simp only[he]
 refine⟨by omega,by omega,?_⟩
 intro j
 fin_cases j
 · exact(he 3).trans_le h₂
 exact(he 4).trans_le h₃
theorem apx(hp:P.IsPrime)(hd:dim P=3)(hl:hEW l)(hn:l.length=3):
  mixed (mT1 P) l≤mixed P (l.map (carry stY)):=by
 have he:dim P=dim (P.comap stY):=(sxu hp).symm
 have h₀:dim (P.comap stY)≤l.length:=by rw[←he,hd,hn]
 obtain⟨e,h₁,h₂⟩:=rPp hp stY he
 rw[h₂ l hl h₀]
 exact le_mul_of_one_le_left (gdM hl h₀) (by exact_mod_cast h₁)
theorem st6(hd:dim P=3)(hl:hEW l)(hn:l.length=2)
  (k:ℕ)(h₀:k≤14448):
  k*mixed P (carry stY (frame 1 1)::l) ≤ mixed P («Y»::l) := by
 have hd':dim P≤l.length+1:=by rw[hd,hn]
 have h₁:=hJu hl hd' (rOX _ (gdo 1 1)) (gdo 1 2) sss
 have hy : amg «Y» := gdo 88024 28896
 have h₂:=st1 (n:=k) (d:=1) (w:=2) (m:=1) (by omega) (by omega)
 have h₃:=hJu hl hd' ((gdo 1 2).pow k) (hy.pow 1) h₂
 rw[hJv hl hd' (gdo 1 2),pow_one] at h₃
 exact(mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k)).trans h₃
theorem st5(hd:dim P=3)(hl:hEW l)(hn:l.length=2):
  14448*mixed P (carry stY (frame 1 1)::l) ≤ mixed P («Y»::l) := by
 simpa only[Nat.cast_ofNat] using st6 hd hl hn 14448 le_rfl
theorem ssk(hd:dim P=3)(hl:hEW l)(hn:l.length=2)
  (k:ℕ)(hk:k≤88024):
  k*mixed P (gdh::l) ≤ mixed P («Y»::l) := by
 have hd':dim P≤l.length+1:=by rw[hd,hn]
 have hy : amg «Y» := gdo 88024 28896
 have h₂:=(ssb k).trans
  (st1 (n:=k) (d:=1) (w:=0) (m:=1) (by omega) (by omega))
 have h₃:=hJu hl hd' (gdi.pow k) (hy.pow 1) h₂
 rw[hJv hl hd' gdi,pow_one] at h₃
 exact h₃
theorem ssj(hd:dim P=3)(hl:hEW l)(hn:l.length=2):
  88024*mixed P (gdh::l) ≤ mixed P («Y»::l) := by
 simpa only[Nat.cast_ofNat] using ssk hd hl hn 88024 le_rfl
end
/- IrisHollowDegrees -/
section
open ahk.Height
open ahk.Dual (θ)
theorem ggZ(h:Parent P axis)(q:baC (mT1 P) F d):
  (θ/2)*(bbh F:ℚ)≤a7k P:=by
 have hl:hEW [S,T]:=(gdW hGD).cons geD
 have hu:=apx h.prime h.size (hl.cons (gdo 1 1)) rfl
 simp only[List.map_cons,List.map_nil,sst,ssu,q.total] at hu
 have hd:=st5 h.size hl rfl
 have he:(bbh F:ℚ)≤d*(bbh F:ℚ):=
  le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast q.pos)
 unfold θ a7k
 linarith only[he,hu,hd]
theorem swM(h:Parent P axis){L:System}(hl:amg L)(hc:carry stY L=L)
  (hw:mixed (mT1 P) [gdh,frame 1 1,L]=mixed (mT1 P) [frame 1 1,frame 1 1,L]):
  θ/2*mixed (mT1 P) [frame 1 1,frame 1 1,L] ≤ mixed P [«Y»,«Y»,L]/88024^2 := by
 have hv:=gdo 1 1
 have hy : amg «Y» := gdo ..
 have hp:=gdW hl
 have h₀:=apx h.prime h.size ((hp.cons hv).cons gdi) rfl
 simp only[List.map_cons,List.map_nil,ssv,hc,hw] at h₀
 have h₁:=ssj h.size (hp.cons (rOX stY hv)) rfl
 rw[sxL h.size hy (rOX stY hv) hl] at h₁
 have h₂:=st5 h.size (hp.cons hy) rfl
 unfold θ
 linarith only[h₀,h₁,h₂]
theorem nkF(h:Parent P axis)(hv:dim (ggH P)=2)
  (q:baC (mT1 P) F d):
  (θ/2)*(bbg F:ℚ)≤hDJ P∧(θ/2)*(bbf F:ℚ)≤ggq P:=by
 obtain⟨h₁,h₂⟩:=rTq (P:=mT1 P) (h.prime.comap _)
  ((sxu h.prime).trans h.size) (swu h hv)
 have hi:=swM h geD sst h₁
 have hj:=swM h hGD ssu h₂
 rw[q.first] at hi
 rw[q.second] at hj
 have hm (n:ℕ):(θ/2)*(n:ℚ)≤(θ/2)*(d*(n:ℚ)):=
  mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _)
   (by exact_mod_cast q.pos)) (by norm_num[θ])
 exact⟨(hm _).trans hi,(hm _).trans hj⟩
end
/- IrisHollowStatic -/
section
variable{f:lI2}{i j:ℕ}
def suU:Fin 5→Fin 5:= ![0,1,3,4,2]
def suT:Fin 3→Fin 5:= ![0,1,4]
def stN:Fin 2→Fin 4:= ![0,1]
theorem stv(P:Ideal R):base (n:=4) (view suU P)=ggH P:=by
 have he:suU ∘ (Fin.castSucc:Fin 4→Fin 5)=rRx:=by
  funext i;fin_cases i<;>rfl
 rw[base,incl,mke,he]
 rfl
theorem stw(hp:P.IsPrime):dim (view suU P)=dim P:=
 st7 hp _ (fun i=>⟨(![0,1,4,2,3]:Fin 5→Fin 5) i,by fin_cases i<;>rfl⟩)
theorem suV(f:lI2):
  roll Ω 4 (rename suT f) =
   Polynomial.map (rename stN:rQ7 →ₐ[Ω] rOL).toRingHom (roll Ω 2 f):=by
 let h:=(roll Ω 4).toAlgHom.comp (rename suT)
 let h':=(Polynomial.mapAlgHom (rename stN)).comp (roll Ω 2).toAlgHom
 have he:h=h':=by
  ext i:1
  change roll Ω 4 (rename suT (v i)) =
   Polynomial.map (rename stN:rQ7 →ₐ[Ω] rOL).toRingHom (roll Ω 2 (v i))
  induction i using Fin.lastCases with
  | last=>
   rw[rename_X,rPu,Polynomial.map_X]
   exact rPu (n:=4)
  | cast i=>
   rw[rename_X]
   have hv:suT i.castSucc=(stN i).castSucc:=by fin_cases i<;>rfl
   rw[hv,←rename_X Fin.castSucc (stN i),rPx,←rename_X Fin.castSucc i,
    rPx,Polynomial.map_C]
   exact(congrArg Polynomial.C (rename_X stN i).symm)
 exact AlgHom.congr_fun he f
theorem nky(hp:Parent P false)(hv:dim (ggH P)=2)
  (q:m7k P f i j):degreeOf 2 (pxe f)=0:=by
 have hP:(view suU P).IsPrime:=hp.prime.comap _
 have hd:dim (base (n:=4) (view suU P))<dim (view suU P):=by
  rw[stv,hv,stw hp.prime,hp.size]
  decide
 have hm:rename suT f∈view suU P:=by
  have he:suU ∘ suT=rqG slots:=by funext k;fin_cases k<;>rfl
  rw[view,Ideal.mem_comap,rename_rename,he];exact q.mem
 rw[←rO4 hP hd,stv,rO3,suV] at hm
 have hn:roll Ω 2 f≠0:=fun h=>q.prime.ne_zero (by
  rw[(map_eq_zero_iff _ (roll Ω 2).injective).mp h,map_zero])
 let M:=(roll Ω 2 f).natDegree
 let a:=(roll Ω 2 f).coeff M
 have hu:a≠0:=Polynomial.leadingCoeff_ne_zero.mpr hn
 have hh:st3 a∈P:=by
  have he:rRx ∘ stN=svR:=by funext k;fin_cases k<;>rfl
  have h:=hm M
  rw[Polynomial.coeff_map,ggH,Ideal.mem_comap] at h
  change rename rRx (rename stN a)∈P at h
  rw[rename_rename,he] at h
  exact h
 have ht:st3 a≠0:=(map_ne_zero_iff _ (rename_injective _ pair_inj)).mpr hu
 have hi:Fixed (st3 a):=
  ⟨svV a 3 Dp,svV a 4 Dp⟩
 exact Nat.eq_zero_of_le_zero ((syc 2 ((q.test hp hi).mp hh) ht).trans
  (svV a 2 le_rfl).le)
end
end
end ahk.Geo.nkt
/- IrisEchoLinked -/
section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
theorem Parent.projection{axis:Bool}(hp:Parent P axis):
  dim (ggH P)=2∨(dim (ggH P)=3∧ ∃F d,baC P F d):=by
 have hl:=nkt.f3x hp
 have hu:dim (ggH P)≤3:=
  (ie7 (MvPolynomial.rename rRx:MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
   hp.prime).trans hp.size.le
 by_cases h:dim (ggH P)=2
 · exact .inl h
 have he:dim (ggH P)=3:=by omega
 exact .inr ⟨he,sv5 hp.prime hp.size he⟩
end ahk.Geo
end
end
end
end
noncomputable section
namespace ahk.Geo.af1
set_option backward.isDefEq.respectTransparency false
open abk.Geometry MvPolynomial Finset Flow baE baw baw.baA
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
local notation "ι" => algebraMap (Polynomial L) dVZ
open scoped Classical
variable{H:Raw}{i:ℕ}{x:Fin 5→dVZ}{y:Polynomial L}
variable{d a:ℕ}{Γ:Finset K}{g:a5j}{s:K}
theorem rTy(hx:∀i:Fin 5,i≠0→dX (x i)=0)(hz:eval x H=0)
  (hy:x 0=ι y)(hb:eval x (den H)≠0)(hi:i≤136659):
  eval x (num H i)=eval x (den H)^i*ι (Polynomial.hasseDeriv i y):=by
 have hL:eval x (ajE H)=dX (eval x (den H)):=by
  apply mul_left_cancel₀ hb
  rw[←map_mul,←regular,rRo hx hz]
 induction i with
 | zero=>rw[num,eval_X,hy,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
 | succ i ih=>
  rw[num,map_mul,eval_C,map_sub,rRo hx hz,map_mul,map_mul,map_natCast,hL,ih (by omega),
   mCx,mCC,bbU.rRq]
  apply mul_left_cancel₀ (bbU.rT0 hi)
  rw[←mul_assoc,mul_inv_cancel₀ (bbU.rT0 hi),one_mul]
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
   ring
theorem sw0(hz:∀z∈Γ,eval (pair g s z) (down (bb4 H))=0)
  (hb:∀z∈Γ,eval (pair g s z) (down (bb4 (den H)))≠0):
  gip.hFF (pair g s) g Γ (down (bb4 (den H))) (fun i=>down (bb4 (num H i))) 136659:=by
 intro z hm i hi
 have he:=hz z hm
 have hn:=hb z hm
 rw[rRA,map_eq_zero_iff _ (algebraMap dVZ Ω).injective] at he
 rw[rRA,map_ne_zero_iff _ (algebraMap dVZ Ω).injective] at hn
 rw[rRA,rRA,rTy (rRB g s z) he (y:=a7X (g z)) rfl hn hi,map_mul,map_pow,
  a7X,Polynomial.hasseDeriv_map]
 rfl
theorem suQ(h:Bound H d 0 ![a,0])(hd:1≤d)(ha:1≤a):
  gip.rQ6 ⊥ (ak5 d a) (down (bb4 (den H)))
   (fun i=>down (bb4 (num H i))):=by
 refine⟨rRv ..,?_⟩
 intro J _ _ hj
 obtain⟨i,hi⟩:=rRj hj
 obtain⟨U,he,hU⟩:=rRt hd ha i
 refine⟨down U,by rw[he];exact hi,?_⟩
 exact gip.pvv.rRl (gip.rRp (Nat.zero_le _) hU (rRk h) (fun i _=>rRr h hd i))
end ahk.Geo.af1
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.af1
open abk.Geometry MvPolynomial Finset Flow baE baw baw.baA
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{H:Raw}{d a:ℕ}{f:rQ7}{Γ:Finset K}{g:a5j}{s z:K}
/- IrisStillSupport -/
section
theorem sx8(f:rQ7)(i:Fin 5)(hi:i=1∨i=2∨i=4):
  degreeOf i (up f)=0:=by
 by_contra h
 obtain⟨j,_,he⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
 subst i
 fin_cases j<;>revert hi<;>decide
theorem sx7(f:rQ7):degreeOf 3 (up f)=degreeOf 0 f:=
 degreeOf_rename_of_injective ahm.scalar_inj 0
theorem sx9(f:rQ7):degreeOf 0 (up f)=degreeOf 1 f:=
 degreeOf_rename_of_injective ahm.scalar_inj 1
theorem suX(l:Lift (up f) H):
  Bound H (degreeOf 1 f) 0 ![degreeOf 0 f,0]:=by
 apply rRa.mpr
 intro m hm
 rw[←swn] at hm
 have hu:=l.small hm
 have h₀:=degreeOf_le_iff.mp (sx9 f).le m hu
 have h₁:=degreeOf_le_iff.mp (sx8 f 1 (.inl rfl)).le m hu
 have h₂:=degreeOf_le_iff.mp (sx8 f 2 (.inr (.inl rfl))).le m hu
 have h₃:=degreeOf_le_iff.mp (sx7 f).le m hu
 have h₄:=degreeOf_le_iff.mp (sx8 f 4 (.inr (.inr rfl))).le m hu
 exact⟨by omega,by omega,h₃,h₄⟩
theorem up_down(h:Bound H d 0 ![a,0]):up (down (bb4 H))=bb4 H:=by
 have hh:∀i:Fin 5,i=1∨i=2∨i=4→degreeOf i (bb4 H)=0:=by
  intro i hi
  rw[bca]
  apply Nat.eq_zero_of_le_zero
  apply degreeOf_le_iff.mpr
  intro m hm
  have hu:=rRa.mp h m hm
  change _∧_∧_∧m 4≤0 at hu
  rcases hi with rfl|rfl|rfl<;>omega
 obtain⟨p,hp⟩:=ahm.swL (hh 2 (.inr (.inl rfl))) (hh 1 (.inl rfl))
  (hh 4 (.inr (.inr rfl)))
 change up p=bb4 H at hp
 rw[←hp,down_up]
theorem stl(h:Bound H d 0 ![a,0]):
  degreeOf 0 (down (bb4 H))≤a∧degreeOf 1 (down (bb4 H))≤d:=by
 rw[←sx7,←sx9,up_down h,bca,bca]
 refine⟨degreeOf_le_iff.mpr (fun _ hm=>(rRa.mp h _ hm).2.2.1),?_⟩
 exact degreeOf_le_iff.mpr fun _ hm=>
  le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (rRa.mp h _ hm).1
theorem stm(l:Lift (up f) H)(hz:aeval (pair g s z) f=0):
  eval (pair g s z) (down (bb4 H))=0:=by
 rw[←aeval_eq_eval,←dUT,up_down (suX l),h5A]
 exact(congrArg _ (l.zeros _ _ _ ((dUT ..).trans hz))).trans (map_zero _)
end
/- IrisStillPrice -/
section
variable{h:ℕ}{t:Finset K}
theorem ss8(l:Lift (up f) H)(hd:f∣down (bb4 H))
  (hu:0<degreeOf 1 f)(hl:degreeOf 1 f<bb9):
  ¬ f∣down (bb4 (pderiv 0 H)):=by
 have h:=suX l
 have hn:down (bb4 H)≠0:=
  fun he=>l.ne ((up_down h).symm.trans (by rw[he,map_zero]))
 have he:=((stl h).2).antisymm (syc 1 hd hn)
 have ht:degreeOf 0 (bb4 H)=degreeOf 1 f:=by
  rw[←up_down h,sx9,he]
 have hw:pderiv 0 (bb4 H)≠0:=
  pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw[ht];exact nmx hu hl)
 have hb:bb4 (pderiv 0 H)=pderiv 0 (bb4 H):=
  (pderiv_map ..).symm
 have hz:=up_down (rRE h)
 have hx:down (bb4 (pderiv 0 H))≠0:=
  fun he=>hw (hb.symm.trans (hz.symm.trans (by rw[he,map_zero])))
 intro ha
 have hc:=syc 1 ha hx
 rw[←sx9 (down (bb4 (pderiv 0 H))),hz,hb] at hc
 have hh:=hc.trans (degreeOf_pderiv_le_sub_one ..)
 rw[ht] at hh
 omega
theorem agx(hg:baE.gip.Agreement g s t h)(hh:h≤5588)(hs:Γ⊆t)
  (hf:Prime f)(hj:dim (Ideal.span {f})=1)
  (ha:1≤degreeOf 0 f)(hu:1≤degreeOf 1 f)(hl:degreeOf 1 f<bb9)
  (hz:∀z∈Γ,aeval (pair g s z) f=0):
  (Γ.card:ℚ)≤528498*(degreeOf 0 f:ℚ)*degreeOf 1 f:=by
 have hn:up f≠0:=fun he=>hf.ne_zero ((down_up f).symm.trans (by rw[he,map_zero]))
 obtain⟨H,l⟩:=h5o hn
 have hF:=suX l
 have hv (z) (hm:z∈Γ):=stm l (hz z hm)
 by_cases hd:f∣down (bb4 H)
 case neg=>
  have ht:=intersection (Γ:=Γ) (pair_inj g s).injOn hf hd le_rfl le_rfl
   (stl hF).1 (stl hF).2 hz
   (fun z hm=>by rw[aeval_eq_eval];exact hv z hm)
  apply ht.trans
  gcongr
  norm_num
 let D:=down (bb4 (pderiv 0 H))
 let bad (z:K):=aeval (pair g s z) D=0
 let L:=Γ.filter bad
 let U:=Γ.filter (fun z=> ¬bad z)
 have hu':U⊆Γ:=filter_subset _ _
 have hB (z) (hm:z∈U):
   eval (pair g s z) (down (bb4 (den H)))≠0:=by
  have he:aeval (pair g s z) D≠0:=(mem_filter.mp hm).2
  rw[aeval_eq_eval] at he
  rw[den,map_pow,map_pow,map_pow]
  exact pow_ne_zero _ he
 have ht:=intersection (Γ:=L) (pair_inj g s).injOn hf (ss8 l hd hu hl) le_rfl le_rfl
  (stl (rRE hF)).1 (stl (rRE hF)).2
  (fun z hm=>hz z (mem_filter.mp hm).1) (fun z hm=>(mem_filter.mp hm).2)
 have hr:=sw0 (fun z hm=>hv z (hu' hm)) hB
 have hi:=(Ideal.span_singleton_prime hf.ne_zero).mpr hf
 have hc:=(suQ hF hu ha).total hg hh (hu'.trans hs) hr hB (pair_inj g s).injOn
  hi bot_le hj (fun z hm=>by
   rw[mem_zeroLocus_iff]
   intro p hp
   obtain⟨q,rfl⟩:=Ideal.mem_span_singleton.mp hp
   rw[map_mul,hz z (hu' hm),zero_mul])
 have hm:(L.card:ℚ)+U.card=Γ.card:=by exact_mod_cast card_filter_add_card_filter_not bad
 have hx:=(svX hf.ne_zero le_rfl le_rfl)
 rw[List.replicate_succ,List.replicate_zero,pow_one] at hc
 linarith only[ht,hm,hx,hc]
end
end ahk.Geo.af1
section
namespace ahk.Geo.nkt
open abk.Geometry MvPolynomial Finset Flow baE baw baw.baA baw.nUE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable{P:Ideal R}{axis:Bool}{F:R}{d:ℕ}
open af1
variable{f:rQ7}{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}
theorem svB(hp:P.IsPrime)(hf:F∈P)(hn:F≠0)
  (i:Fin 5)(hi:gdy P i)(hs:∀j:Fin 5,j≠i→degreeOf j F=0):
  False:=by
 let e:=fAI.trans (Equiv.swap 4 i)
 let k:Fin 1→Fin 5:=fun _=>i
 have he:e (.inr 0)=i:=Equiv.swap_apply_left (4:Fin 5) i
 have hm:swV e Ω 0=v i:=congrArg v he
 have hu:independent e P:=sw4 e hp (by rw[hm];exact hi)
 have hh:(aeval (R:=Ω) (swV e Ω))=rename k:=by
  ext j:1
  rw[aeval_X,rename_X]
  fin_cases j
  exact hm
 rw[independent,hh] at hu
 obtain⟨p,rfl⟩:=exists_rename_eq_of_vars_subset_range F k
  (fun _ _ _=>Subsingleton.elim ..) (by
   intro j hj
   exact⟨0,(show j=i from Classical.byContradiction fun h=>mem_vars_iff_degreeOf_ne_zero.mp hj
    (hs j h)).symm⟩)
 change p∈view k P at hf
 rw[view,hu,Ideal.mem_bot] at hf
 exact hn (by rw[hf,map_zero])
theorem svT(hp:Parent P axis)(hf:Prime f)(hm:up f∈P):
  dim (Ideal.span {f})=1:=by
 let J:=Ideal.span {f}
 have hi:J.IsPrime:=(Ideal.span_singleton_prime hf.ne_zero).mpr hf
 have hd:=(NZ.bot hf.ne_zero).aFO (n:=1) (by simp)
 rw[bot_sup_eq] at hd
 by_contra hn
 have hz:dim J=0:=by change dim J≤1 at hd;change dim J≠1 at hn;omega
 let:J.IsPrime:=hi
 let:Module.Finite Ω (rQ7 ⧸ J):=
  moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hz
 let π:=Ideal.Quotient.mkₐ Ω J
 obtain⟨a,ha⟩:=ssD (IsIntegral.of_finite Ω (π (v 1))).isAlgebraic
 have hh:v 1-MvPolynomial.C a∈J:=by
  rw[←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
  exact ha
 have he:J≤P.comap up:=Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
 have ht:=he hh
 rw[Ideal.mem_comap,up,map_sub,rename_X,rename_C] at ht
 exact hp.value a ht
theorem nkG(hp:Parent P axis)(hf:Prime F)(hm:F∈P)
  (hw:degreeOf 2 F=0)(hy:bbi F=0)(hb:bbg F=0)
  (hd:bbh F<bb9)(pk:baE.gip.Agreement g s t h)(hl:h≤5588)
  (hs:Γ⊆t)(hz:On g s P Γ):
  (Γ.card:ℚ)≤528498*(bbf F:ℚ)*bbh F:=by
 have hu:0<degreeOf 0 F:=by
  by_contra! he
  apply svB hp.prime hm hf.ne_zero 3 (geO hp.dGM)
  intro i hi
  fin_cases i
  · exact Nat.eq_zero_of_le_zero he
  · exact hy
  · exact hw
  · exact(hi rfl).elim
  exact hb
 have ha:0<degreeOf 3 F:=by
  by_contra! he
  apply svB hp.prime hm hf.ne_zero 0 hp.value
  intro i hi
  fin_cases i
  · exact(hi rfl).elim
  · exact hy
  · exact hw
  · exact Nat.eq_zero_of_le_zero he
  exact hb
 have hx:degreeOf 0 F≤bbh F:=by
  apply degreeOf_le_iff.mpr
  intro m hh
  exact le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
   (show m 0+m 1+m 2≤bbh F from Finset.le_sup (f:=fsQ slots) hh)
 obtain⟨f,hf'⟩:=ahm.swL hw hy hb
 change up f=F at hf'
 have hn:f≠0:=fun he=>hf.ne_zero (hf'.symm.trans (by rw[he,map_zero]))
 subst F
 have hi:=(Ideal.isPrime_span_singleton_of_prime hf).comap up
 rw[up,ani ahm.scalar_inj] at hi
 have hq:=(Ideal.span_singleton_prime hn).mp hi
 rw[sx7] at ha
 rw[sx9] at hu hx
 have ht:=af1.agx pk hl hs hq (svT hp hq hm) ha hu (hx.trans_lt hd)
  (fun z hΓ=>(dUT ..).symm.trans (hz z hΓ _ hm))
 unfold bbf
 rw[sx7]
 exact ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (by positivity))
end ahk.Geo.nkt
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace a6I
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open Finset MvPolynomial
open a6C (L a7X)
open a6J.a6M (p σ)
open scoped Classical
namespace a6H
open avX avX.Six
variable{P:Panel}{H:Law}{d:Exp}{E i j:ℕ}
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem swm(hn:H≠0)(hm:degreeOf 2 H<p)
  (hx:jetDegree H≤2)(hv:degreeOf 1 H≤1)(he:a8L H≤E)
  (hc:a6y g Γ H):
  ∃P:Panel,P≠0∧a7P P≤2∧degreeOf 1 P≤1∧degreeOf 3 P≤E ∧
   a6K (raw g) Γ P:=by
 obtain⟨P,b,hb,h₀,h₁,h₂,h₃⟩:=a7a (pack H) (a8s H)
 have hp:P≠0:=by
  intro hz
  rw[hz,map_zero] at h₀
  exact mul_ne_zero (C_ne_zero.mpr hb) (a8w hm hn) h₀.symm
 refine⟨P,hp,h₁.trans ((a8v H).trans hx),h₂.trans ((nqk H).trans hv),
  h₃.trans ((a8t H).trans he),?_⟩
 intro z hz
 apply RatFunc.algebraMap_injective L
 rw[raw,←a7s,map_zero,h₀,map_mul,afd,a8u]
 exact mul_eq_zero_of_right _ (hc z hz)
theorem ssZ(h:Input r g t B V F a w)(hΓ:Γ⊆t)
  (hn:H≠0)(hm:degreeOf 2 H<p)(hx:jetDegree H≤2)(hv:degreeOf 1 H≤1)
  (he:a8L H≤32000000000)(hc:a6y g Γ H):Γ.card≤313803000000041:=by
 obtain⟨P,hp,hx,hv,hz,hs⟩:=swm hn hm hx hv he hc
 exact nv3 h hΓ hp hv (hx.trans Dp)
  (nuk hv (by have:=nua P;omega)) hz le_rfl hs
end a6H
end a6I
end
end
/- AtlasDivOffset71 -/
section
set_option backward.isDefEq.respectTransparency false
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
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
namespace f2k
variable{u v α β m:ℕ}
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open dZX.dZY (dZ1)
variable{g:a5j}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule a6C.L dZ1}
variable{w a₀ b₀:ℕ}
variable{D:ℕ}{t:ℚ}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}
variable{V₀:Finset K}
open a6J.a6M (σ)
open MvPolynomial (eval aeval degreeOf_le_iff)
open a6C (a7X)
open dRo.dTh (bdH)
variable{Δ:Finset K}{z₀:K}
open Slope Flow
open a6I (Law jetDegree a6y)
theorem h5u(hn:F≠0)(hs:degreeOf 2 F=0)
  (hz:∀z∈Δ,aeval (point g w₀ z) F=0):
  ∃G:Law,G≠0∧jetDegree G≤bbh F ∧
   degreeOf 1 G≤bbi F∧degreeOf 2 G≤bbf F ∧
   degreeOf 3 G≤bbg F∧a6y g Δ G:=by
 obtain⟨H,l⟩:=h5o hn
 have hd (i:Fin 5):degreeOf i (bb4 H)≤degreeOf i F:=
  degreeOf_le_iff.mpr fun m hm=>degreeOf_le_iff.mp le_rfl m (l.small hm)
 have hv:degreeOf 1 F≤bbi F:=le_rfl
 have hw:degreeOf 2 H=0:=by
  rw[←bca];exact Nat.eq_zero_of_le_zero ((hd 2).trans hs.le)
 obtain⟨G,hG⟩:=pu6 hw
 have hg:G≠0:=by
  intro hh
  exact l.ne (by rw[←hG,hh,map_zero])
 refine⟨offset (pu2 w₀) G,(map_ne_zero_iff _ (translate (pu2 w₀)).injective).mpr hg,
  ?_,?_,?_,?_,?_⟩
 · change ghP.jetDegree (offset (pu2 w₀) G)≤_
   rw[pu4,←puZ,hG]
   exact Finset.sup_mono l.small
 · rw[pu3,←puY,hG]
   exact(hd 1).trans hv
 · rw[pu3,←puY,hG]
   exact hd 3
 · rw[pu3,←puY,hG]
   exact hd 4
 intro z hz'
 change eval (ghP.point g z) (offset (pu2 w₀) G)=0
 apply puX.injective
 rw[←a7s,hG,h5A,l.zeros _ _ _ (hz z hz'),map_zero,map_zero]
end f2k
end ahk.Geo
end
end
end
noncomputable section
namespace ahk.Certificate.a9e.Section
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
section
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual
open scoped Classical
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
structure gin(g:a5j) (w:K) (t Γ:Finset K) (h:ℕ) (P:Ideal R) (r:Entry):Prop where
 parent:Parent P (hGo P)
 cover:On g w P Γ
 subset:Γ⊆t
 data:gip.Agreement g w t h
 span:nku h
 count:r.N*f8Q.scale≤Γ.card
 aK5:r.N*f8Q.scale+586300000000*r.H+41700000000*r.J≤Γ.card
 base:a7k P≤r.G
 first:hDJ P≤4*hDi.B*(r.H-r.G/2)
 second:ggq P≤4*hDi.A*(r.J-r.G/2)
 ssa:hGo P=true →
  10751/1000*a7k P≤r.G∧10751/1000*hDJ P≤4*hDi.B*(r.H-r.G/2) ∧
  10751/1000*ggq P≤4*hDi.A*(r.J-r.G/2)
 front:r.G/2≤r.H
 back:r.G/2≤r.J
 left:r.H≤1460
 right:r.J≤1460
 high:val 6000000*r.H<r.N
 wide:val 3030000*r.J<r.N
 agv:hGo P=false→a7k P=r.G ∧
  hDJ P=4*hDi.B*(r.H-r.G/2)∧ggq P=4*hDi.A*(r.J-r.G/2)
namespace gin
variable(q:gin g w t Γ h P r)
include q
theorem degrees:0≤r.G∧r.G≤2920∧0≤r.H∧0≤r.J:=by
 have h0:=(hDI q.parent).trans q.base
 exact⟨h0,by linarith only[q.front,q.left],
  (div_nonneg h0 Dp).trans q.front,(div_nonneg h0 Dp).trans q.back⟩
theorem ssf(hm:F∈P)(hn:F≠0)(hf:MvPolynomial.degreeOf 2 F=0)
  (hs:Fixed F)(hx:(bbh F:ℚ)≤234*r.H):False:=by
 have hu:=hx.trans (mul_le_mul_of_nonneg_left q.left (by norm_num))
 have hl:bbh F<bb9:=by
  exact_mod_cast hu.trans_lt (show(234:ℚ)*1460<bb9 by norm_num[bb9])
 have hon:=nkH q.data q.span q.subset hn hf hs hl (fun z hz=>q.cover z hz _ hm)
 have hc:=q.count.trans hon
 have hp:=mul_le_mul hx hu (Nat.cast_nonneg _) (mul_nonneg (by norm_num) q.degrees.2.2.1)
 have hi:=q.high
 norm_num[Dual.val,Dual.unit,rat] at hi
 unfold f8Q.scale at hc
 linarith only[hi,hc,hp,q.degrees.2.2.1]
theorem sse(hm:F∈P)(hn:Prime F)(hf:MvPolynomial.degreeOf 2 F=0)
  (hy:bbi F=0)(hb:bbg F=0)(hx:(bbh F:ℚ)≤22000)
  (ha:(bbf F:ℚ)≤1000*r.J):False:=by
 have hl:bbh F<bb9:=by
  exact_mod_cast hx.trans_lt (show(22000:ℚ)<bb9 by norm_num[bb9])
 have hon:=nkt.nkG q.parent hn hm hf hy hb hl q.data q.span.high q.subset q.cover
 have hc:=q.count.trans hon
 have hp:=mul_le_mul ha hx (Nat.cast_nonneg _) (mul_nonneg (by norm_num) q.degrees.2.2.2)
 have hi:=q.wide
 norm_num[Dual.val,Dual.unit,rat] at hi
 unfold f8Q.scale at hc
 linarith only[hi,hc,hp,q.degrees.2.2.2]
theorem suy(hv:dim (ggH P)=2):
  hGo P=true∧ ∃F d,baC (nkt.mT1 P) F d∧F∈P∧bbi F=0 ∧
   1≤bbg F:=by
 obtain⟨F,d,p,hy,hf⟩:=nkt.nkI q.parent hv
 have hs:=nkt.nkF q.parent hv p
 by_cases hb:bbg F=0
 · have hx:=(nkt.ggZ q.parent p).trans (q.base.trans q.degrees.2.1)
   have ha:=hs.2.trans q.second
   norm_num[θ,hDi.A] at hx ha
   exact(q.sse hf p.prime p.free hy hb (by linarith only[hx])
    (by linarith only[ha,q.degrees.1,q.degrees.2.2.2])).elim
 refine⟨?_,F,d,p,hf,hy,by omega⟩
 have hi:0<hDJ P:=
  (mul_pos (show 0<θ/2 by norm_num[θ]) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))).trans_le hs.1
 by_contra hn
 have pa:=q.parent
 rw[Bool.eq_false_iff.mpr hn] at pa
 obtain⟨f,i,j,b⟩:=m7s pa
 have hw:=nkt.nky pa hv b
 have hu:=m7t b hi
 rw[←nkz] at hu
 have hh:=q.first
 norm_num[gc6.c,θ,hDi.B] at hu hh
 exact q.ssf b.mem b.prime.ne_zero hw (nkx f)
  (by linarith only[hu,hh,q.degrees.1,q.degrees.2.2.1])
theorem adp(hv:dim (ggH P)=3)(p:baC P F d):
  (bbh F:ℚ)≤4*r.G∧(bbf F:ℚ)≤260*(r.J-r.G/2) ∧
  (bbg F:ℚ)≤23*(r.H-r.G/2) ∧
  (1≤bbg F∨(1≤bbf F∧1≤bbi F)):=by
 have hd:(1:ℚ)≤d:=by exact_mod_cast p.pos
 have hpos:0≤2*θ-θ^2:=by norm_num[θ]
 have hu:=(p.hJt q.parent.size).trans q.base
 have hi:=(mul_le_mul_of_nonneg_left
  (le_mul_of_one_le_left (Nat.cast_nonneg (bbg F)) hd) hpos).trans
   ((p.aRU q.parent.prime q.parent.size hv).trans q.first)
 have hj:=(mul_le_mul_of_nonneg_left
  (le_mul_of_one_le_left (Nat.cast_nonneg (bbf F)) hd) hpos).trans
   ((p.h5y q.parent.prime q.parent.size hv).trans q.second)
 norm_num[θ,Plane.fee,hDi.A,hDi.B] at hu hi hj
 have hx:(bbh F:ℚ)≤4*r.G:=by
  linarith only[hu,Nat.cast_nonneg (α:=ℚ) (bbi F),q.degrees.1]
 have ha:(bbf F:ℚ)≤260*(r.J-r.G/2):=by linarith only[hj,q.back]
 have hb:(bbg F:ℚ)≤23*(r.H-r.G/2):=by linarith only[hi,q.front]
 refine⟨hx,ha,hb,?_⟩
 by_cases he:bbg F=0
 · by_cases h₀:bbf F=0
   · exact(q.ssf p.mem p.prime.ne_zero p.free ⟨h₀,he⟩
      (by linarith only[hx,q.front,q.degrees.1])).elim
   by_cases hy:bbi F=0
   · exact(q.sse p.mem p.prime p.free hy he (by linarith only[hx,q.degrees.2.1])
      (by linarith only[ha,q.degrees.1,q.degrees.2.2.2])).elim
   exact Or.inr ⟨by omega,by omega⟩
 exact Or.inl (by omega)
end gin
end
section
open ahk.Geo ahk.Geo.baE a9c ahk.Dual
open scoped Classical
variable{g:a5j}{w:K}{t Γ Δ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
variable{N:Net Ω (Fin 5)}{G C M f k:ℕ}{E:ℚ}{D:Interval.gio E}
variable{L:aeP (value M)}{i j:Bin}{cut:K→Ideal R}{b:f8P}
theorem Regular.sr5(q:Regular N C i j g w t Δ cut)
  (s:idp N G C E L f (f8Q.aQ9 k) i j)
  (hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)
  (o:hEH b (nVa N C i D Δ cut P)):
  let y:=nVa N C i D Δ cut P
  y.N*f8Q.scale+586300000000*y.H+41700000000*y.J≤(fiber Δ (aSG N C i cut) P).card:=by
 let y:=nVa N C i D Δ cut P
 have ha:0≤ ∑A∈hGf (hGd Δ cut) (hFq N C i) P,hF9 N C i A:=by
  apply sum_nonneg
  intro A hA
  have hc:=q.kid (mem_filter.mp hA).1
  unfold hF9
  split
  · exact hG1 hc.2.2.1
  next hn=>
   have hd:=(hc.2.2.2.resolve_right (fun h=>hn h.1)).2.size
   have h₁:0≤hGL A:=gdM (l:=[T]) (by simpa[hEW] using hGD) hd.le
   have h₂:=ggN hd.le
   have h₃:=hGJ hd.le
   have h₄:0≤hG2 (hE5 i N C (hFq N C i A)):=by
    have h₅:=(hFo N C i A).low q.time hc.1 hc.2.2.1
    norm_num[hG2,hGU,value,rat] at h₅ ⊢
    linarith only[h₅]
   unfold hGV
   positivity
 have hb:0≤y.H:=by
  simp only[y,nVa,h4y,ite_eq_right hn]
  exact hHf.hF7 s.hFy.scale.aaS (q.hFr hp hn).1
 have hy:0<y.N:=(mul_nonneg (Dual.gcn _) hb).trans_lt o.2.2.1
 have hv:nYa E P=586300000000*y.H+41700000000*y.J:=by
  simp only[y,nVa,h4y,nYa,nX7,ite_eq_right hn]
 have hc:586300000000*y.H+41700000000*y.J≤ max 0 (nXT N C i E Δ cut P):=
  hv.ge.trans ((le_add_of_nonneg_right ha).trans (le_max_right ..))
 dsimp only
 rw[add_assoc]
 apply(add_le_add le_rfl hc).trans
 unfold y at hy
 unfold nVa h4y at hy ⊢
 simp only at hy ⊢
 unfold hGX at hy ⊢
 rw[max_eq_right ((lt_max_iff.mp hy).resolve_left (lt_irrefl _)).le]
 rw[div_mul_cancel₀ _ f8Q.Frame.gj8.ne',sub_add_cancel]
theorem Regular.su7(q:Regular N C i j g w t Δ cut)
  (s:idp N G C E L f (f8Q.aQ9 k) i j)(d:Limits M k D)
  (ha:gip.Agreement g w t h)(hs:nku h)(he:10751/1000≤E)
  (hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)
  (o:hEH b (nVa N C i D Δ cut P)):
  gin g w t (fiber Δ (aSG N C i cut) P) h P (nVa N C i D Δ cut P):=by
 have p:=(q.hFr hp hn).1
 have hl:=q.rQy s d hp
 have h₀:=s.hFy.scale.aaS
 have h₁:=hDI p
 have hm:1≤akY (hGo P) E:=by unfold akY;split<;>first | exact le_rfl | linarith only[he]
 have h₂:0≤hDJ P:=by
  change 0≤hHf.I P
  exact div_nonneg (gdM ((hDS hDM hHf.gu).cons hDM) p.size.le) (by norm_num)
 have h₃:0≤ggq P:=by
  change 0≤ idy.I P
  exact div_nonneg (gdM ((hDS hDM idy.gu).cons hDM) p.size.le) (by norm_num)
 refine⟨p,q.hGZ,fun z hz=>q.sub (hGb.mp hz).1,ha,hs,?_,q.sr5 s hp hn o,?_,?_,?_,?_,?_,?_,
  hl.1,hl.2.1,o.2.2.1,o.2.2.2,?_⟩
 · exact(le_div_iff₀ f8Q.Frame.gj8).mp (hGY _ _)
 · simp only[nVa,h4y,ite_eq_right hn]
   exact le_mul_of_one_le_left h₁ hm
 · simp only[nVa,h4y,ite_eq_right hn]
   let u:=akY (hGo P) E
   change hDJ P≤4*hDi.B*(u*(a7k P/2+hDJ P/(4*hDi.B))-u*a7k P/2)
   apply(le_mul_of_one_le_left h₂ hm).trans_eq
   change u*hDJ P=_
   norm_num[hDi.B];ring
 · simp only[nVa,h4y,ite_eq_right hn]
   let u:=akY (hGo P) E
   change ggq P≤4*hDi.A*(u*(a7k P/2+ggq P/(4*hDi.A))-u*a7k P/2)
   apply(le_mul_of_one_le_left h₃ hm).trans_eq
   change u*ggq P=_
   norm_num[hDi.A];ring
 · simp only[nVa,h4y,ite_eq_right hn]
   intro ax
   have ht:10751/1000≤akY (hGo P) E:=by rw[akY,if_pos ax];exact he
   let u:=akY (hGo P) E
   refine⟨mul_le_mul_of_nonneg_right ht h₁,?_,?_⟩
   · change _≤4*hDi.B*(u*(a7k P/2+hDJ P/(4*hDi.B))-u*a7k P/2)
     apply(mul_le_mul_of_nonneg_right ht h₂).trans_eq
     change u*hDJ P=_
     norm_num[hDi.B];ring
   change _≤4*hDi.A*(u*(a7k P/2+ggq P/(4*hDi.A))-u*a7k P/2)
   apply(mul_le_mul_of_nonneg_right ht h₃).trans_eq
   change u*ggq P=_
   norm_num[hDi.A];ring
 · simp only[nVa,h4y,ite_eq_right hn]
   exact oA5 P _ h₀ p
 · simp only[nVa,h4y,ite_eq_right hn]
   exact poL P _ h₀ p
 intro no
 simp only[nVa,h4y,ite_eq_right hn,no]
 refine⟨(one_mul _).symm,?_,?_⟩
 · change hDJ P=4*hDi.B*(1*(a7k P/2+hDJ P/(4*hDi.B))-1*a7k P/2)
   norm_num[hDi.B];ring
 change ggq P=4*hDi.A*(1*(a7k P/2+ggq P/(4*hDi.A))-1*a7k P/2)
 norm_num[hDi.A];ring
end
end ahk.Certificate.a9e.Section
end
noncomputable section
namespace ahk.Certificate.a9e.Section.gin
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE a9c ahk.Dual
open MvPolynomial (degreeOf aeval)
open scoped Classical
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
variable(q:gin g w t Γ h P r)
include q
theorem h5x:∃u B V J a,a6I.Input u g t B V J a w:=by
 obtain⟨u,B,V,J,a,ch,hit,ha⟩:=q.data
 have:=q.span.low
 have:=q.span.high
 refine⟨u,B,V,J,a,ch,hit,?_,?_⟩<;>have:=q.span.low<;>omega
theorem h5C{D:ℕ}(hm:∀z∈Γ,aeval (point g w z) F=0)
  (hn:F≠0)(hf:degreeOf 2 F=0)(hy:bbi F=0)
  (ha:bbf F<bb9)(hx:bbh F≤D)(hd:2≤D)(hu:D≤448):
  10000*Γ.card≤10000*D+10000*(bbf F+bb9*bbg F) +
   89000*(D-1)*(bbf F+bb9*bbg F):=by
 obtain⟨u,B,V,J,a,i⟩:=q.h5x
 obtain⟨G,hG,hx',hy',ha',hb',hc⟩:=f2k.h5u hn hf hm
 exact i.h5F q.subset hG ((a6I.h5p G).trans (hx'.trans hx))
  (Nat.eq_zero_of_le_zero (hy'.trans hy.le)) (ha'.trans_lt ha)
  (by unfold a6I.a8L;exact Nat.add_le_add ha' (Nat.mul_le_mul_left _ hb')) hd hu hc
theorem m8E(hv:dim (ggH P)=3)(p:baC P F d)
  (hy:bbi F=0):137≤bbh F:=by
 by_contra! hx
 obtain⟨_,ha,hb,h⟩:=q.adp hv p
 have h₀:1≤bbg F:=h.resolve_right fun k=>by omega
 have h₁:(1:ℚ)≤bbg F:=by exact_mod_cast h₀
 have ha':bbf F<bb9:=by
  have hb':(bbf F:ℚ)≤400000:=by linarith only[ha,q.degrees.1,q.right]
  exact_mod_cast hb'.trans_lt (show(400000:ℚ)<bb9 by norm_num[bb9])
 have he:=q.h5C (D:=136) (fun z hz=>q.cover z hz _ p.mem) p.prime.ne_zero
  p.free hy ha' (by omega) Dp Dp
 have hv':=Nat.cast_le (α:=ℚ) |>.mpr he
 norm_num[bb9] at hv'
 have high:=q.high
 have wide:=q.wide
 norm_num[Dual.val,Dual.unit,rat] at high wide
 have hc:=q.count
 unfold f8Q.scale at hc
 linarith only[h₁,ha,hb,hv',high,wide,hc,q.degrees.1,q.degrees.2.2.2]
theorem h5t{H:Flow.Raw}(p:baC P F d)(hy:bbi F=1)
  (hx:bbh F≤6)(ha:bbf F≤450000)(hb:bbg F≤30)
  (l:Flow.Lift F H)(h₀:¬ F∣Flow.bb4 H):Γ.card≤15000000000000:=by
 have hi (i:Fin 5):degreeOf i (Flow.bb4 H)≤degreeOf i F:=
  MvPolynomial.degreeOf_le_iff.mpr fun m hm=>MvPolynomial.degreeOf_le_iff.mp le_rfl m (l.small hm)
 have hu:bbh (Flow.bb4 H)≤bbh F:=Finset.sup_mono l.small
 let R₀:=Slope.det F (Flow.bb4 H)
 have hA:bbf R₀≤900000:=(Slope.h5q 3).trans
  ((Nat.add_le_add ha ((hi 3).trans ha)).trans Dp)
 have hB:bbg R₀≤60:=(Slope.h5q 4).trans
  ((Nat.add_le_add hb ((hi 4).trans hb)).trans Dp)
 have hW:degreeOf 2 R₀=0:=
  Nat.eq_zero_of_le_zero ((Slope.h5q 2).trans (by have:=hi 2;rw[p.free] at *;omega))
 have hY:=Slope.h5r hy.le ((hi 1).trans hy.le)
 have hX:=Slope.h5s hx (hu.trans hx)
 have hn:=Slope.amA p.prime hy h₀
 have hz (z) (hz:z∈Γ):aeval (point g w z) R₀=0:=by
  have hF:=q.cover z hz F p.mem
  dsimp only[R₀]
  rw[Slope.det,map_sub,map_mul,map_mul,Flow.h5A,
   l.zeros _ _ _ hF,hF,map_zero,mul_zero,zero_mul,sub_self]
 have hq:=q.h5C (D:=11) hz hn hW hY (hA.trans_lt Dp) hX Dp Dp
 unfold bb9 at hq
 omega
theorem su8(hv:dim (ggH P)=3)(p:baC P F d)
  (hx:bbh F≤4)(hy:bbi F=1)(hb:1≤bbg F)
  (h₂:bbg F≤20)(h₃:bbh F=4→ bbg F≤5):
  r.N≤Dual.val 417619641:=by
 have ha:bbf F≤450000:=by
  have hd:=(q.adp hv p).2.1
  exact_mod_cast (show(bbf F:ℚ)≤450000 by linarith only[hd,q.right,q.degrees.1])
 have ht:Γ.card≤392000*(bb9*5+450100):=by
  obtain⟨H,l⟩:=Flow.h5o p.prime.ne_zero
  by_cases he:F∣Flow.bb4 H
  · obtain⟨G,j⟩:=Slope.h5B l he p q.cover
    obtain⟨u,B,V,J,a,i⟩:=q.h5x
    by_cases h₁:bbh F=4
    · exact(i.h5G q.subset j.dZ7 (j.width.trans_le hx) (j.slope.trans hy)
       (j.first.trans_le ha) (j.second.symm ▸ hb) (j.second.trans_le (h₃ h₁)) j.afs).trans
       (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by have:=j.first;omega) _))
    have hq:a6I.a8L G+7≤42614578667:=by
     have h₄:=j.second.trans_le h₂
     have h₅:=j.first.trans_le ha
     unfold a6I.a8L a6J.a6M.p
     omega
    exact(i.h5w q.subset Dp j.dZ7.ne_zero
     (j.first.trans_le ha |>.trans_lt Dp) (j.width.trans_le (by omega))
     (j.slope.trans hy).le hq j.afs).trans Dp
  exact(q.h5t p hy (hx.trans Dp) ha (h₂.trans Dp) l he).trans Dp
 have hh:=q.aK5.trans (Nat.cast_le (α:=ℚ) |>.mpr ht)
 have hg:=(p.one_le q.parent.size (by omega)).trans q.base
 norm_num[f8Q.scale,bb9] at hh
 norm_num[Dual.val,Dual.unit,rat]
 linarith only[hh,hg,q.front,q.degrees.2.2.2]
end ahk.Certificate.a9e.Section.gin
end
noncomputable section
namespace a6I
set_option backward.isDefEq.respectTransparency false
open ProximityPrize.Benchmark abk.Protocol abk.a5m.Orbit abk.a5m
open MvPolynomial
open a6J.a6M (p)
open dRo.dTh (bb9)
open bd8.bd9 (dTi ge9)
variable{r:I→K}{g F:a5j}{t Γ:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem Curve.ssL{d k:ℕ}(hd:d≤1700)(hk:k≤136659):
  1000*dTi 178276 k (d,0,0,0)<129*bb9 ∧
  ge9 178276 k (d,0,0,0)≤94000:=by
 have hl:dTi 178276 k (d,0,0,0)≤26354905:=by
  apply(m6q hk).trans
  refine(bd8.bd9.rUI _ _ _).trans ?_
  refine(bd8.bd9.qq7).trans ?_
  change 15420*(d-0)+bd8.bd9.bec (d-0)+136659*0≤26354905
  have:=bd8.bd9.gg3 (d-0)
  omega
 constructor
 · change _<274861129857
   omega
 unfold ge9
 dsimp only
 apply max_le Dp
 set n:=129*bb9-1000*dTi 178276 k (d,0,0,0)
 have h:248506224857≤n:=by
  change 248506224857≤274861129857-_
  omega
 have hp:0<n:=by omega
 rw[Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos hp hp)]
 change 40000*274861129857*(274861129857+n)+n*n-1≤_
 have h₂:40000*274861129857*(274861129857+n)≤94000*(n*n):=by
  have hx:=Nat.mul_le_mul_right n h
  nlinarith only[h,hx]
 omega
theorem Input.sya(h:Input r g t B V F a w)(hΓ:Γ⊆t){H:Law}
  (hn:H≠0){D E:ℕ}(hd:degreeOf 0 H≤D)(hv:degreeOf 1 H=0)
  (hm:degreeOf 2 H<p)(he:a8L H≤E)(hhi:D≤1699)
  (hh:a6y g Γ H):
  10000*Γ.card≤10000*D+10000*E+94000*(D+1)*E:=by
 obtain⟨heps,hk⟩:=Curve.ssL (d:=D+1) (k:=131071+(B.natDegree-a)) (by omega)
  (by have:=h.upper;omega)
 refine h.npT hΓ (a8w hm hn)
  (Nat.eq_zero_of_le_zero ((nqk H).trans hv.le)) (a8s H)
  ((nqj H).trans hd) ((a8t H).trans he) (by omega) (by omega)
  (hhi.trans_lt Dp) heps hk ?_
 intro z hz
 rw[nql hv]
 exact hh z hz
end a6I
end
noncomputable section
namespace ahk.Certificate.a9e.Section.gin
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE a9c ahk.Dual
section
open MvPolynomial (degreeOf)
open scoped Classical
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
variable(q:gin g w t Γ h P r)
include q
theorem swH(axis:hGo P=true)(hn:F≠0)(hm:F∈P)
  (hf:degreeOf 2 F=0)(hy:bbi F=0)
  (hx:θ/2*(bbh F:ℚ)≤a7k P)(ha:θ/2*(bbf F:ℚ)≤ggq P)
  (hb:θ/2*(bbg F:ℚ)≤hDJ P):
  False:=by
 obtain⟨hg,hi,hj⟩:=q.ssa axis
 norm_num[hDi.A,hDi.B,θ] at hi hj hx ha hb
 have hx':(bbh F:ℚ)≤57/100*r.G:=by linarith only[hx,hg,q.degrees.1]
 have ha':(bbf F:ℚ)≤81*r.J:=by linarith only[ha,hj,q.degrees.1,q.degrees.2.2.2]
 have hb':(bbg F:ℚ)≤714/100*(r.H-r.G/2):=by linarith only[hb,hi,q.front]
 have hx₀:(bbh F:ℚ)≤1699:=by linarith only[hx',q.degrees.2.1]
 have ha₀:(bbf F:ℚ)≤120000:=by linarith only[ha',q.right]
 have h₀:bbf F<bb9:=by
  exact_mod_cast ha₀.trans_lt (show(120000:ℚ)<bb9 by norm_num[bb9])
 obtain⟨u,B,V,J,a,i⟩:=q.h5x
 obtain⟨G,hG,hxG,hyG,haG,hbG,hc⟩:=f2k.h5u hn hf (fun z hz=>q.cover z hz _ hm)
 have hu:=i.sya (E:=bbf F+bb9*bbg F) q.subset hG
  ((a6I.h5p G).trans hxG) (Nat.eq_zero_of_le_zero (hyG.trans hy.le))
  (haG.trans_lt h₀) (Nat.add_le_add haG (Nat.mul_le_mul_left _ hbG)) (by exact_mod_cast hx₀) hc
 have h₁:=mul_le_mul hx₀ ha' (Nat.cast_nonneg _) (by norm_num)
 have h₂:=mul_le_mul hx' hb' (Nat.cast_nonneg _) (mul_nonneg (by norm_num) q.degrees.1)
 have hs:=q.aK5
 have ht:=Nat.cast_le (α:=ℚ) |>.mpr hu
 norm_num[bb9] at ht
 have high:=q.high
 norm_num[Dual.val,Dual.unit,rat] at high
 have hh:=mul_le_mul_of_nonneg_right q.left q.degrees.2.2.1
 unfold f8Q.scale at hs
 linarith only[ht,hs,h₁,h₂,hx',ha',hb',q.degrees.1,q.degrees.2.2.1,q.degrees.2.2.2,
  q.front,sq_nonneg (r.H-r.G),sq_nonneg r.H,high,hh]
theorem sw3(hv:dim (ggH P)=2):
  False:=by
 obtain⟨axis,F,d,p,hf,hy,hb⟩:=q.suy hv
 obtain⟨hi,hj⟩:=nkt.nkF q.parent hv p
 exact q.swH axis p.prime.ne_zero hf p.free hy (nkt.ggZ q.parent p) hj hi
theorem stU(axis:hGo P=true)(hv:dim (ggH P)=3)(p:baC P F d)
  (hy:bbi F=0):False:=by
 have hval (n:ℕ):θ/2*(n:ℚ)≤(2*θ-θ^2)*((d:ℚ)*n):=
  (mul_le_mul_of_nonneg_right (by norm_num[θ]:θ/2≤2*θ-θ^2) (Nat.cast_nonneg n)).trans
   (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (by exact_mod_cast p.pos)) (by norm_num[θ]))
 apply q.swH axis p.prime.ne_zero p.mem p.free hy _
  ((hval _).trans (p.h5y q.parent.prime q.parent.size hv))
  ((hval _).trans (p.aRU q.parent.prime q.parent.size hv))
 have h₁:=p.hJt q.parent.size
 rw[Plane.fee,hy,Nat.cast_zero,mul_zero,add_zero] at h₁
 unfold θ at *
 linarith only[h₁,Nat.cast_nonneg (α:=ℚ) (bbh F)]
end
section
open scoped Classical
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
variable(q:gin g w t Γ h P r)
include q
theorem sr9(axis:hGo P=true)(hv:dim (ggH P)=3)(p:baC P F d)
  (hy:bbi F=1):4≤bbh F:=by
 by_contra! hx
 obtain⟨hg,hi,_⟩:=q.ssa axis
 have h₁:=p.hJt q.parent.size
 have h₂:=(mul_le_mul_of_nonneg_left
  (le_mul_of_one_le_left (Nat.cast_nonneg (bbg F)) (by exact_mod_cast p.pos:(1:ℚ)≤d))
  (by norm_num[θ]:0≤2*θ-θ^2)).trans (p.aRU q.parent.prime q.parent.size hv)
 rw[Plane.fee,hy,Nat.cast_one] at h₁
 norm_num[hDi.B,θ] at h₁ h₂ hi
 have hv₁:10751/1000≤r.G:=by linarith only[hg,p.one_le q.parent.size (by omega)]
 have hb:(bbg F:ℚ)≤214/100*(r.H-r.G/2):=by linarith only[h₂,hi,q.front]
 have ha:bbf F≤450000:=by
  have hd:=(q.adp hv p).2.1
  exact_mod_cast (show(bbf F:ℚ)≤450000 by linarith only[hd,q.right,q.degrees.1])
 obtain⟨u,B,V,J,a,i⟩:=q.h5x
 obtain⟨G,hG,hxG,hyG,haG,hbG,hc⟩:=f2k.h5u p.prime.ne_zero p.free
  (fun z hz=>q.cover z hz _ p.mem)
 have he:a6I.a8L G≤450000+a6J.a6M.p*bbg F:=
  Nat.add_le_add (haG.trans ha) (Nat.mul_le_mul_left _ hbG)
 have hs:=q.count
 have ht:=q.high
 norm_num[Dual.val,Dual.unit,rat] at ht
 unfold f8Q.scale at hs
 have hq:=haG.trans_lt (ha.trans_lt (show 450000<a6J.a6M.p by decide))
 by_cases h₀:bbh F≤2∧bbg F≤14
 · have he':=a6I.a6H.ssZ i q.subset hG hq (hxG.trans h₀.1)
    (hyG.trans hy.le) (he.trans (by unfold a6J.a6M.p;omega)) hc
   have h₃:=Nat.cast_le (α:=ℚ) |>.mpr he'
   push_cast at h₃
   linarith only[h₃,ht,hs,hv₁,q.front]
 have hs':=i.h5w q.subset (E:=bb9*max (bbg F) 20+450010)
  (by unfold bb9;omega) hG hq (hxG.trans (by omega)) (hyG.trans hy.le)
  (by unfold bb9 a6J.a6M.p at *;omega) hc
 have h₃:=Nat.cast_le (α:=ℚ) |>.mpr hs'
 norm_num[bb9] at h₃
 have h₄:((46999549990-2130706433*max (bbg F) 20:ℕ):ℚ)≤4385421330:=by
  exact_mod_cast (show 46999549990-2130706433*max (bbg F) 20≤4385421330 by omega)
 by_cases hb₀:20≤bbg F
 · have hu:(20:ℚ)≤bbg F:=by exact_mod_cast hb₀
   rw[max_eq_left hu] at h₃
   linarith only[h₃,h₄,ht,hs,hv₁,hb,hu]
 have hu:(bbg F:ℚ)≤20:=by exact_mod_cast (show bbg F≤20 by omega)
 rw[max_eq_right hu] at h₃
 rcases lt_or_ge (bbh F) 3 with u|u
 · have hv':(15:ℚ)≤bbg F:=by exact_mod_cast (show 15≤bbg F by omega)
   linarith only[h₃,h₄,ht,hs,hv₁,hb,hv']
 have hv':(3:ℚ)≤bbh F:=by exact_mod_cast u
 linarith only[h₃,h₄,ht,hs,hg,h₁,hv',q.front]
theorem cuts(hv:dim (ggH P)=3)(p:baC P F d):
  (bbh F:ℚ)≤4*r.G∧(bbf F:ℚ)≤260*(r.J-r.G/2) ∧
  (bbg F:ℚ)≤23*(r.H-r.G/2) ∧
  (1≤bbg F∨(1≤bbf F∧1≤bbi F)) ∧
  (bbi F=0→137≤bbh F) ∧
  (hGo P=true→1≤bbi F∧(bbi F=1→4≤bbh F)) ∧
  Dual.val 15000000≤r.G:=by
 obtain⟨hx,ha,hb,hm⟩:=q.adp hv p
 have h₀:=q.m8E hv p
 refine⟨hx,ha,hb,hm,h₀,fun h=>⟨Nat.pos_of_ne_zero (q.stU h hv p),q.sr9 h hv p⟩,?_⟩
 have h₁:(1:ℚ)≤bbh F:=by
  exact_mod_cast (show 1≤bbh F by have:=p.xy;omega)
 norm_num[Dual.val,Dual.unit,rat]
 linarith only[h₁,hx]
theorem plane:
  dim (ggH P)=3∧ ∃F d,baC P F d:=by
 rcases q.parent.projection with hv|h
 · exact(q.sw3 hv).elim
 exact h
end
end ahk.Certificate.a9e.Section.gin
end
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open Module Submodule baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{J C:Ideal R}{F:R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h l w M N:ℕ}{x m n g η:ℚ}
section
theorem stf(ht:gdb P h)(hc:2*max (59883+(P.L₀:ℚ)) ((513+P.L₀)/θ)≤P.L₂)
  (hm:n≤ m)(hn:0≤n)(hg:Plane.fee θ m n≤g)
  (hl:(l:ℚ)≤2*m)(hw:(w:ℚ)≤2*n):
  ((hEw h:ℚ)+513)*l+59370*w≤P.L₂*g:=by
 have hu:=gc6.sux (B:=513+P.L₀) (R:=59883+P.L₀) Dual.slope (by positivity)
  (by linarith) hl hw hm hn hg
 have hg':=hn.trans ((Dual.slope.gdq hm).trans hg)
 have hy:=mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℚ)).mpr ht.value) (Nat.cast_nonneg l)
 unfold gc6.weight gc6.factor at hu
 linarith only[hu,hy,mul_le_mul_of_nonneg_right hc hg']
end
section
theorem Flow.Branch.su2(q:Flow.Branch C F)(hp:C.IsPrime)
  (hs:gdy C 3)(hl:C≤J)(hj:J.IsPrime)(hd:dim J=1)
  (he:geN∈J)(hs':gdy J 3)(hu:gdy J 0)(hn:gdJ J<bb9)
  (hz:On G s J Γ)(pk:gc8 G s t h)(ht:gdb P h)(hΓ:Γ⊆t)
  (hc:2*max (59883+(P.L₀:ℚ)) ((513+P.L₀)/θ)≤P.L₂)(hg:Plane.fee θ m n≤g)(hM:(M:ℚ)=2*m)(hN:(N:ℚ)=2*n)
  (hb:Plane.srL (bbh F) (bbi F) (gdJ J) m n):
  a5d (P.L₂*g)*Γ.card ≤
   (2*m-2*n)*mixed J [gdh]+(2*n-1)*mixed J [frame 1 1]:=by
 obtain⟨A,hA,hy,hx,ha⟩:=q.over hp hs
 apply gd4 hj hd hs'
 intro E _ _ _ _ _ f hf
 apply gd4 (show(apx true J).IsPrime from hj.comap _)
  (gdT hj hd hs' true) (gdV hs' true)
 intro E' _ _ _ _ _ f' hf'
 have b:Plane.srL (Plane.total A) A.natDegree (finrank (Generic 1) E') m n:=by
  rw[hx,hy,←hf'.degree]
  exact⟨hb.one,hb.order,hb.horizontal,hb.vertical,hb.more,(gdK hj hd hs' true).trans hb.size⟩
 obtain⟨l,w,hl₀,hw₀,hl₁,hw₁,hfit⟩:=b.bio hM hN
 have hv:0<A.natDegree:=by exact_mod_cast (show(0:ℚ)<A.natDegree from lt_of_lt_of_le (by norm_num) b.one)
 have hr:=hfit.span hA (hf'.mMP (hl q.mem) q.free ha) hv (hf'.m7E he)
 have htop:afd f' l w= ⊤ := top_unique (hr.ge.trans (m7M f'))
 have hn₀:0≤n:=(Nat.cast_nonneg _).trans hb.vertical
 have hx:=stf (l:=l) (w:=w) ht hc hb.more hn₀ hg
  (by linarith only[hl₁]) (by linarith only[hw₁])
 have hs₀:=hf.m7I (d:=l) (w:=w) hf' htop
 simp only[gdD,ite_true] at hs₀
 have hbill:=hf.m7J (w:=w) (d:=l) (x:=P.L₂*g) hd.le hu hz pk ht hΓ hn hw₀ hl₀ hx hs₀
 exact hbill.trans (ste hd.le hl₁ hw₁)
end
end ahk.Geo
end
noncomputable section
namespace ahk.Geo.Flow
set_option backward.isDefEq.respectTransparency false
section
section
open Module Submodule MvPolynomial baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open Plane (sxy suC Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable{J C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h d:ℕ}{x m n g η D:ℚ}
theorem Branch.swI(q:Branch C F)(hp:C.IsPrime)
  (hs:gdy C 3)(hy:bbi F=0)(hl:C≤J)(hj:J.IsPrime)(hd:dim J=1)
  (hs':gdy J 3)(hu:gdy J 0)(hn:gdJ J<bb9)
  (hz:On G s J Γ)(pk:gc8 G s t h)(ht:gdb P h)(hΓ:Γ⊆t)
  (hx:(((hEw h):ℕ):ℚ)*bbh F≤x)(hm:(bbh F:ℚ)≤D):
  a5d x*Γ.card≤D*mixed J [gdh]:=by
 apply gd4 hj hd hs'
 intro E _ _ _ _ _ f hf
 have hv:1≤bbh F:=by rw[q.dOj hy];exact q.m9a hp hs hy
 exact(hf.rQT hd.le hu hz pk ht hΓ hn hv hx
  ((q.swK hp hs hy hl hf).trans (Nat.le_succ _))).trans
  (mul_le_mul_of_nonneg_right hm (gdM (gdW gdi) hd.le))
theorem ss0(hj:J.IsPrime)(hd:dim J=1)(hs':gdy J 3)
  (hu:gdy J 0)(hn:gdJ J<bb9)(hz:On G s J Γ)
  (pk:gc8 G s t h)(ht:gdb P h)(hΓ:Γ⊆t)
  (hD:2≤D)(hj':gdJ J≤D):
  a5d (P.L₀*D)*Γ.card≤(D-1)*mixed J [gdh]:=by
 apply gd4 hj hd hs'
 intro E _ _ _ _ _ f hf
 have h₁:1≤ ⌊D-1⌋₊ := Nat.le_floor (by push_cast;linarith only[hD])
 have h₂:=Nat.floor_le (by linarith only[hD]:0≤D-1)
 have hx:(((hEw h):ℕ):ℚ)*⌊D-1⌋₊ ≤ P.L₀*D:=
  mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only[h₂]) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
 rw[hf.degree] at hj'
 have h₃:finrank (Generic 1) E≤ ⌊D-1⌋₊+1:=by
  apply Nat.sub_le_iff_le_add.mp
  apply Nat.le_floor
  rw[Nat.cast_sub (Module.finrank_pos (R:=Generic 1) (M:=E)),Nat.cast_one]
  linarith only[hj']
 exact(hf.rQT hd.le hu hz pk ht hΓ hn h₁ hx ((minpoly.natDegree_le _).trans h₃)).trans
  (mul_le_mul_of_nonneg_right h₂ (gdM (gdW gdi) hd.le))
end
section
open Module Submodule MvPolynomial baw baw.baA abk.Geometry ahk.Dual ahk.Height
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{J C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h d:ℕ}{x y m n g η D:ℚ}
inductive srP(P:Phase) (m n g:ℚ) (x y:ℕ):ℚ→ℚ→ℚ→ Prop
 | high (hn:1≤n) (M N:ℕ) (hm:(M:ℚ)=2*m) (hv:(N:ℚ)=2*n):
  srP P m n g x y (P.L₂*g) (2*m-2*n) (2*n-1)
 | scalar (hn:n=0) (hm:2≤ m):
  srP P m n g x y (P.L₂*g) m (1/8)
 | low (hx:x≤6) (hy:y≤1):
  srP P m n g x y (P.L₀*gbL g) (gbL g-1) (1/8)
 | cut {D:ℚ} (hx:x≤6) (hy:y≤1) (hD:7≤D) (hd:D≤gbL g)
   (hf:2*m+max 0 ((x:ℚ)-2)*n≤D):
  srP P m n g x y (P.L₀*gbL g) (D-1) (1/8)
theorem srP.dSc{x y:ℕ}{k u l:ℚ}(q:srP P m n g x y k u l)(hm:n≤ m)(hg:0≤g):
  0≤k∧0≤u∧1/8≤l:=by
 cases q with
 | high hn _ _ _ _=>
  exact⟨by positivity,by linarith only[hm],by linarith only[hn]⟩
 | scalar _ h=>exact⟨by positivity,by linarith only[h],le_rfl⟩
 | low _ _=>
  have hh:10≤gbL g:=le_max_left _ _
  exact⟨mul_nonneg (Nat.cast_nonneg _) (by linarith only[hh]),by linarith only[hh],le_rfl⟩
 | cut _ _ hD hd _=>
  exact⟨mul_nonneg (Nat.cast_nonneg _) (by linarith only[hd,hD]),by linarith only[hD],le_rfl⟩
theorem m7P{r ma1 V:ℚ}
  (hb:V≤(ma1-1-1)*r+(1+1)*m)(hr:0≤r)(hn:r≤n)
  (hf:2*m+max 0 (ma1-2)*n≤D):V≤D:=by
 have h₀:=mul_le_mul_of_nonneg_right (le_max_right (0:ℚ) (ma1-2)) hr
 have h₁:=mul_le_mul_of_nonneg_left hn (le_max_left (0:ℚ) (ma1-2))
 linarith only[h₀,h₁,hb,hf]
theorem gc5.ssV(b:gc5 C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J)(hs:gdy J 3)(hu:gdy J 0)
  (hz:On G s J Γ)(pk:gc8 G s t h)(ht:gdb P h)(hΓ:Γ⊆t)
  (hx:bbh F≤6)(hy:bbi F≤1)(hD:7≤D)(hd':D≤gbL g)
  (hf:2*m+max 0 ((bbh F:ℚ)-2)*n≤D):
  a5d (P.L₀*gbL g)*Γ.card≤(D-1)*mixed J [gdh]:=by
 have hn:=b.small hj hd hl hq
 rcases b.cut.kind with ⟨hy',_,_⟩ | ⟨N,A,hc⟩
 · have hx':(bbh F:ℚ)≤6:=by exact_mod_cast hx
   exact b.branch.swI b.prime b.seed hy' hl hj hd hs hu hn hz pk ht hΓ
    (mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only[hx',hD,hd'])
     (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith only[hx',hD,hd'])
 have h₁:bbi F=1:=le_antisymm hy hc.vertical
 rw[h₁] at hc
 have h₂:=b.bound hc
 rw[Nat.cast_one] at h₂
 have h₃:=m7P h₂ b.lower b.value hf
 apply le_trans (mul_le_mul_of_nonneg_right
  (m7e (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg P.L₀))) (Nat.cast_nonneg _))
 exact ss0 hj hd hs hu hn hz pk ht hΓ (by linarith only[hD])
  ((m7F b.prime b.size b.cut.proper hj hd hl hq (gdW geD) rfl
   (m6V _) (m7W _)).trans h₃)
theorem gc5.su9(b:gc5 C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J)(hs:gdy J 3)(hu:gdy J 0)
  (hz:On G s J Γ)(pk:gc8 G s t h)(ht:gdb P h)(hΓ:Γ⊆t)
  (hg:Plane.fee θ m n≤g)(hx:bbh F≤6)(hy:bbi F≤1):
  a5d (P.L₀*gbL g)*Γ.card≤(gbL g-1)*mixed J [gdh]:=by
 have hD:10≤gbL g:=le_max_left _ _
 have hn:=b.small hj hd hl hq
 rcases b.cut.kind with ⟨hy',_,_⟩ | ⟨N,D,hc⟩
 · have hx':(bbh F:ℚ)≤6:=by exact_mod_cast hx
   exact b.branch.swI b.prime b.seed hy' hl hj hd hs hu hn hz pk ht hΓ
    (mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only[hx',hD])
     (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith only[hx',hD])
 have h₁:bbi F=1:=le_antisymm hy hc.vertical
 rw[h₁] at hc
 exact ss0 hj hd hs hu hn hz pk ht hΓ (by linarith only[hD])
  ((m7F b.prime b.size b.cut.proper hj hd hl hq (gdW geD) rfl
   (m6V _) (m7W _)).trans (b.low hc hx hg))
end
section
open Module Submodule baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{J C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h x y M N:ℕ}{m n g η D k u l:ℚ}
theorem gc5.syb(b:gc5 C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J)(hs:gdy J 3)(hu:gdy J 0)
  (hz:On G s J Γ)(pk:gc8 G s t h)(ht:gdb P h)(hΓ:Γ⊆t)
  (hc:2*max (59883+(P.L₀:ℚ)) ((513+P.L₀)/θ)≤P.L₂)(hg:Plane.fee θ m n≤g)(hy:bbi F=0):
  a5d (P.L₂*g)*Γ.card≤ m*mixed J [gdh]:=by
 have hs₁:0≤ m:=le_trans (by norm_num) b.min
 have hs₂:=(Nat.cast_nonneg _).trans b.height
 have hh:=stf (l:=bbh F) (w:=0) ht hc b.order hs₂ hg
  (by linarith only[b.width,hs₁]) (by push_cast;linarith only[hs₂])
 rw[Nat.cast_zero,mul_zero,add_zero] at hh
 exact b.branch.swI b.prime b.seed hy hl hj hd hs hu (b.small hj hd hl hq)
  hz pk ht hΓ (by linarith only[hh,Nat.cast_nonneg (α:=ℚ) (bbh F)]) b.width
theorem gc5.suz(b:gc5 C F Q m n)(hj:J.IsPrime)(hd:dim J=1)
  (hl:C≤J)(hq:Q∈J)(hs:gdy J 3)(hu:gdy J 0)
  (hz:On G s J Γ)(pk:gc8 G s t h)(ht:gdb P h)(hΓ:Γ⊆t)
  (hc:2*max (59883+(P.L₀:ℚ)) ((513+P.L₀)/θ)≤P.L₂)(hg:Plane.fee θ m n≤g)
  (hx:bbh F≤x)(hy:bbi F≤y)(q:srP P m n g x y k u l):
  a5d k*Γ.card≤u*mixed J [gdh]+l*mixed J [frame 1 1]:=by
 have h₀:=gdM (gdW gdi) hd.le
 have h₁:=h₀.trans (m7O hd.le)
 cases q with
 | cut hx' hy' hD hd' hf=>
  have hle:max (0:ℚ) ((bbh F:ℚ)-2)≤ max 0 ((x:ℚ)-2):=
   max_le_max le_rfl (sub_le_sub (Nat.cast_le.mpr hx) le_rfl)
  have hn:=b.lower.trans b.value
  have h₃:=(add_le_add (le_refl (2*m)) (mul_le_mul_of_nonneg_right hle hn)).trans hf
  exact(b.ssV hj hd hl hq hs hu hz pk ht hΓ (hx.trans hx') (hy.trans hy') hD hd' h₃).trans
   (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
 | low hx' hy'=>
  exact(b.su9 hj hd hl hq hs hu hz pk ht hΓ hg (hx.trans hx') (hy.trans hy')).trans
   (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
 | scalar hn _=>
  have hv:bbi F=0:=Nat.eq_zero_of_le_zero
   (by exact_mod_cast b.height.trans_eq hn)
  exact(b.syb hj hd hl hq hs hu hz pk ht hΓ hc hg hv).trans
   (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
 | high hn M N hM hN=>
  rcases b.cut.kind with ⟨hv,_,_⟩ | ⟨a,d,hp⟩
  · apply(b.syb hj hd hl hq hs hu hz pk ht hΓ hc hg hv).trans
    linarith only[mul_nonneg (sub_nonneg.mpr b.min) h₀,mul_le_mul_of_nonneg_left
     (m7O hd.le) (show 0≤2*n-1 by linarith only[hn])]
  exact b.branch.su2 b.prime b.seed hl hj hd (hl b.graph) hs hu (b.small hj hd hl hq)
   hz pk ht hΓ hc hg hM hN (b.direct hp b.width b.height b.cut.proper hj hd hl hq)
end
section
open Module Submodule baw baw.baA abk.Geometry ahk.Dual ahk.Height
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open MvPolynomial (aeval)
variable{J C Z₀:Ideal R}{L:List (Ideal R)}{F Q:R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h x y:ℕ}{m n g η k u l:ℚ}
theorem gc5.sxq(b:gc5 C F Q m n)(hz:On G s C Γ)(pk:gc8 G s t h)
  (ht:gdb P h)(hΓ:Γ⊆t)(hr:Clear C G s Γ)(hc:2*max (59883+(P.L₀:ℚ)) ((513+P.L₀)/θ)≤P.L₂)
  (hg:Plane.fee θ m n≤g)(hx:bbh F≤x)(hy:bbi F≤y)
  (q:srP P m n g x y k u l):
  a5d k*Γ.card≤u*mixed C [j4Q Ω Q,gdh]+l*mixed C [j4Q Ω Q,frame 1 1]+
   a5d k*mixed C [j4Q Ω Q,S]:=by
 obtain⟨L,hL⟩:=gds b.prime b.cut.proper (show dim C=1+1 from b.size)
 have h₀:=q.dSc b.order ((b.lower.trans b.value).trans ((Dual.slope.gdq b.order).trans hg))
 have hl₀:=(m7R k).trans h₀.2.2
 have hl₁:=(m7S k).trans hl₀
 apply le_trans _ (m7V hL b.size h₀.2.1 hl₁ (m7S k))
 apply ggx hL b.prime b.size b.cut.proper hz
  (fun z hz'=>b.cut.zeros _ _ _ (hz z hz' _ b.branch.mem)) (m7S k)
 intro J hj Γ' hsub h'
 obtain⟨hJ,hl,hf,hj'⟩:=hL.has J hj
 have hu:=gdM (gdW gdi) hj'.le
 have hv:=hu.trans (m7O hj'.le)
 have hs:=mul_nonneg (m7S k) (ggN hj'.le)
 by_cases h₃:gdy J 3
 · by_cases h₁:gdy J 0
   · exact(b.suz hJ hj' hl hf h₃ h₁ h' pk ht (hsub.trans hΓ) hc hg hx hy q).trans
      (le_add_of_nonneg_right hs)
   have hh:=m7G h' h₁ pk ht (hsub.trans hΓ)
   exact(mul_le_mul_of_nonneg_left (hh.trans (hGK hJ hj' h₃)) (m7S k)).trans
    (le_add_of_nonneg_left (add_nonneg (mul_nonneg h₀.2.1 hu) (mul_nonneg hl₁ hv)))
 have hh:=(hr.weaken le_rfl hsub).vertical hJ hj' hl (hl b.graph) h₃ h'
 exact(mul_le_mul hl₀ hh (Nat.cast_nonneg _) hl₁).trans
  ((le_add_of_nonneg_left (mul_nonneg h₀.2.1 hu)).trans (le_add_of_nonneg_right hs))
end
section
open Module Submodule baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{C:Ideal R}{F Q:R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h x y:ℕ}{m n g η k u l a w:ℚ}
local notation "U" => gdh
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem gc5.ssA(b:gc5 C F Q m n)(hz:On G s C Γ)(pk:gc8 G s t h)
  (ht:gdb P h)(hΓ:Γ⊆t)(hr:Clear C G s Γ)(hc:2*max (59883+(P.L₀:ℚ)) ((513+P.L₀)/θ)≤P.L₂)
  (hg:Plane.fee θ m n≤g)(hx:bbh F≤x)(hy:bbi F≤y)
  (q:srP P m n g x y k u l)(ha:(bbf F:ℚ)≤a)(hw:0≤w):
  a5d k*Γ.card≤row x y a k u l w (area C):=by
 have h₀:=q.dSc b.order ((b.lower.trans b.value).trans ((Dual.slope.gdq b.order).trans hg))
 apply(b.sxq hz pk ht hΓ hr hc hg hx hy q).trans
 apply add_le_add
 · exact add_le_add
    (mul_le_mul_of_nonneg_left (b.cut.upper b.prime b.size.le ha (Nat.cast_le.mpr hy)) h₀.2.1)
    (mul_le_mul_of_nonneg_left (b.cut.second b.size.le ha (Nat.cast_le.mpr hx))
     (le_trans (by norm_num) h₀.2.2))
 exact mul_le_mul_of_nonneg_left ((b.cut.seed b.prime b.size b.seed
  (Nat.cast_le.mpr hx) (Nat.cast_le.mpr hy)).trans (le_add_of_nonneg_right
   (mul_nonneg hw (gdr b.size.le (gdo ..) geD)))) (m7S k)
end
section
open baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{Z₀:Ideal R}{F:R}{d:ℕ}{P:Phase}{z:Entry}{Γ:Finset K}
variable{k u l v:ℚ}
section
def m7n(g:ℚ):ℚ:=550806*(g/θ)^2
def ggp(m:ℚ):ℚ:=275401*m
structure ggo(P:Phase) (z:Entry) (Z₀:Ideal R) (F:R) (d:ℕ) (Γ:Finset K):Prop where
 parent:Parent Z₀ false
 view:dim (ggH Z₀)=3
 law:baC Z₀ F d
 total:1≤bbh F
 active:1≤bbg F
 size:a7k Z₀=z.G
 left:hDJ Z₀=z.I
 right:ggq Z₀=z.R
 cap:z.R≤300000
 ahF:z.N=0∨z.N*aae.scale+m7n z.G≤Γ.card
 aKV:∀k u l:ℚ,srP P (geE Z₀) (geF Z₀) z.G (bbh F) (bbi F) k u l →
  a5d k*Γ.card ≤
   row (bbh F) (bbi F) (m7Q F) k u l (ggp (geE Z₀)) (geH Z₀)
theorem ggo.factor(q:ggo P z Z₀ F d Γ):
  gc6.jet θ (geK Z₀) (geL Z₀)≤ inflate*aae.p*z.I:=by
 have hh:=gbo q.parent.size
 rw[q.left,q.right] at hh
 have hi:=q.law.aRU q.parent.prime q.parent.size q.view
 rw[q.left] at hi
 have hb:(1:ℚ)≤(d:ℚ)*bbg F:=one_le_mul_of_one_le_of_one_le
  (by exact_mod_cast q.law.pos) (by exact_mod_cast q.active)
 apply hh.trans
 norm_num[bb9,θ,inflate,aae.p] at hi ⊢
 linarith only[q.cap,hi,hb]
end
section
theorem ggo.ajE(q:ggo P z Z₀ F d Γ):
  extra (bbh F) (bbi F) (geE Z₀) (geF Z₀)
   (ggp (geE Z₀))≤ m7n z.G:=by
 have hx:=ggw q.parent.size q.law
 have hy:=ggs q.law
 have ho:=ggu q.parent.size
 have hm:=(show(1:ℚ)≤bbh F by exact_mod_cast q.total).trans hx
 have hm':=le_trans (by norm_num:(0:ℚ)≤1) hm
 apply(stJ ho hx (hy.trans ho) ((Nat.cast_nonneg _).trans hy)).trans
 have hh:=pow_le_pow_left₀ hm' (ggr q.law q.parent.size q.size.le) 2
 unfold ggp m7n
 linarith only[hh,mul_le_mul_of_nonneg_left hm hm',hm']
theorem ggo.aav(q:ggo P z Z₀ F d Γ)
  (hf:srP P (geE Z₀) (geF Z₀) z.G (bbh F) (bbi F) k u l)(hv:0≤v)
  (hr:u*((bbi F+1/2:ℚ)*geL Z₀)+l*(geK Z₀+bbh F*geL Z₀) ≤
   v*gc6.jet θ (geK Z₀) (geL Z₀)):
  a5d k*z.N*aae.scale≤ inflate*aae.p*z.I*v:=by
 have ho:=ggu q.parent.size
 have hg:=(ggy q.parent.size).trans q.size
 have hn:=(Nat.cast_nonneg _).trans (ggs q.law)
 have h₀:=hf.dSc ho (hn.trans ((Dual.slope.gdq ho).trans hg.le))
 have hh:=(q.aKV k u l hf).trans (fDQ q.law q.parent.prime q.parent.size
  q.parent.dGM q.view q.total h₀.2.1 (by linarith only[h₀.2.2]))
 have hi:=(ggz q.parent.size).ggD Dual.slope
 have ht:=mul_le_mul_of_nonneg_left q.factor hv
 rcases q.ahF with he|he
 · rw[he,mul_zero,zero_mul]
   exact mul_nonneg (hi.trans q.factor) hv
 linarith only[hr,ht,hh,mul_le_mul_of_nonneg_left (add_le_add_right q.ajE
  (z.N*aae.scale) |>.trans he) (m7S k)]
theorem ggo.m9q(q:ggo P z Z₀ F d Γ)
  (hy:bbi F=1)(hf:srP P (geE Z₀) (geF Z₀) z.G (bbh F) (bbi F) k u l)(hv:0≤v)
  (hr:u*(geL Z₀+geH Z₀ (frame 1 1) (frame 1 1))+l*(geK Z₀+bbh F*geL Z₀) ≤
   v*gc6.jet θ (geK Z₀) (geL Z₀)):
  a5d k*z.N*aae.scale≤ inflate*aae.p*z.I*v:=by
 have ho:=ggu q.parent.size
 have hg:=(ggy q.parent.size).trans q.size
 have hn:=(Nat.cast_nonneg _).trans (ggs q.law)
 have h₀:=hf.dSc ho (hn.trans ((Dual.slope.gdq ho).trans hg.le))
 have hh:=(q.aKV k u l hf).trans (m9t q.law q.parent.prime q.parent.size
  q.parent.dGM q.view q.total hy h₀.2.1 (by linarith only[h₀.2.2]))
 have hi:=(ggz q.parent.size).ggD Dual.slope
 have ht:=mul_le_mul_of_nonneg_left q.factor hv
 rcases q.ahF with he|he
 · rw[he,mul_zero,zero_mul]
   exact mul_nonneg (hi.trans q.factor) hv
 linarith only[hr,ht,hh,mul_le_mul_of_nonneg_left (add_le_add_right q.ajE
  (z.N*aae.scale) |>.trans he) (m7S k)]
end
end
end
section
open Module Submodule baw baw.baA baw.avW abk.Geometry ahk.Dual ahk.Height
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
variable{Z₀:Ideal R}{F:R}{d:ℕ}{P:Phase}{z:Entry}{Γ:Finset K}
private theorem sv4(hd:dim Z₀=3){A:System}(ha:amg A):
  mixed Z₀ [B₁,B₁,A]≤mixed Z₀ [B₁,B₂,A] ∧
  2*mixed Z₀ [B₁,B₂,A]≤mixed Z₀ [B₂,B₂,A]:=by
 have h:=geM ((gdW ha).cons (gdo 1 1)) hd.le
 rw[sxL hd (gdo 2 2) (gdo 1 1) ha] at h
 have h₀:=gdM (((gdW ha).cons (gdo 1 1)).cons (gdo 1 1)) hd.le
 exact⟨by linarith only[h,h₀],geM ((gdW ha).cons (gdo 2 2)) hd.le⟩
theorem svq(hp:Parent Z₀ false)(hu:0<mixed Z₀ [B₁,S,T]):
  mixed Z₀ [B₁,B₁,S]*(mixed Z₀ [B₂,S,T]+mixed Z₀ [B₁,S,T]) ≤
   mixed Z₀ [B₂,B₂,S]*mixed Z₀ [B₁,S,T]:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 let j:=dIt fza Ω
 let e:=fyZ (Generic 1) j
 have hs:=geO hp.dGM
 have h:=rSQ hp.prime hs
 have h₀:=hE9 fza hp.prime h
 rw[hp.size,Fintype.card_fin] at h₀
 have h₁:dim (Z₀.map j)=2:=by unfold j;omega
 have h₂:=_root_.baw.baA.svu (hFc fza hp.prime h).1 h₁
  ((gdo 1 1).rSJ (Generic 1) j)
  ((gdo 2 2).rSJ (Generic 1) j) (hGD.rSJ (Generic 1) j)
 have he {A B:System} (ha:amg A) (hb:amg B):
   mixed (Z₀.map j) [e A,e B]=mixed Z₀ [A,B,S]:=
  (rSS hp.prime hs ((gdW hb).cons ha) hp.size.le).symm.trans
   (rTt hp.size.le geD ha hb)
 have ht {A:System} (ha:amg A):
   mixed (Z₀.map j) [e A,e T]=mixed Z₀ [A,S,T]:=
  (he ha hGD).trans (ptn (((gdW geD).cons hGD).cons ha)
   hp.size.le ((List.Perm.swap _ _ []).cons _))
 rw[ht (gdo 1 1),ht (gdo 2 2),
  he (gdo 1 1) (gdo 1 1),he (gdo 1 1) (gdo 2 2),
  he (gdo 2 2) (gdo 2 2)] at h₂
 exact h₂ hu (sv4 hp.size geD).1 (sv4 hp.size geD).2
theorem svr(hp:Parent Z₀ false)(hu:0<mixed Z₀ [B₁,S,T]):
  mixed Z₀ [B₁,B₁,T]*(mixed Z₀ [B₂,S,T]+mixed Z₀ [B₁,S,T]) ≤
   mixed Z₀ [B₂,B₂,T]*mixed Z₀ [B₁,S,T]:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 let j:=dIt fAI Ω
 let e:=fyZ (Generic 1) j
 have hs:=srz hp.dGM
 have h:=rY1 hp.prime hs
 have h₀:=hE9 fAI hp.prime h
 rw[hp.size,Fintype.card_fin] at h₀
 have h₁:dim (Z₀.map j)=2:=by unfold j;omega
 have h₂:=_root_.baw.baA.svu (hFc fAI hp.prime h).1 h₁
  ((gdo 1 1).rSJ (Generic 1) j)
  ((gdo 2 2).rSJ (Generic 1) j) (geD.rSJ (Generic 1) j)
 have he {A B:System} (ha:amg A) (hb:amg B):
   mixed (Z₀.map j) [e A,e B]=mixed Z₀ [A,B,T]:=
  (sro hp.prime hs ((gdW hb).cons ha) hp.size.le).symm.trans
   (rTt hp.size.le hGD ha hb)
 rw[he (gdo 1 1) geD,he (gdo 2 2) geD,
  he (gdo 1 1) (gdo 1 1),he (gdo 1 1) (gdo 2 2),
  he (gdo 2 2) (gdo 2 2)] at h₂
 exact h₂ hu (sv4 hp.size hGD).1 (sv4 hp.size hGD).2
private theorem svt{a b c d u v m p:ℚ}(hp:0≤p)
  (h₁:a*(u+v)≤c*v)(h₂:b*(u+v)≤d*v):
  (p*a+b)*(2*(u/2)+v)≤(2*((p*c+d-m)/2)+m)*v:=by
 calc
  _=p*(a*(u+v))+b*(u+v):=by ring
  _≤p*(c*v)+d*v:=add_le_add (mul_le_mul_of_nonneg_left h₁ hp) h₂
  _=_:=by ring
theorem ggo.agt(q:ggo P z Z₀ F d Γ)(hy:bbi F=1):
  0≤geH Z₀ B₁ B₁ ∧
  2*geH Z₀ B₁ B₁≤geL Z₀ ∧
  geH Z₀ B₁ B₁*(2*geE Z₀+geF Z₀*bbh F) ≤
   (2*geK Z₀+geL Z₀)*(geF Z₀*bbh F) ∧
  0<geF Z₀∧geF Z₀*bbh F≤geE Z₀:=by
 have h:geF Z₀=(d:ℚ):=by rw[ggv q.law,hy,Nat.cast_one,mul_one]
 rw[h]
 have hn:0<(d:ℚ):=by exact_mod_cast q.law.pos
 refine⟨suo q.parent.size (gdo _ _) (gdo _ _),
  suv q.parent.prime q.parent.size q.view,?_,hn,ss7 q.parent.size q.law⟩
 have hu:0<mixed Z₀ [B₁,S,T]:=by
  rw[q.law.total]
  exact mul_pos hn (by exact_mod_cast q.total)
 have h₁:=svq q.parent hu
 have h₂:=svr q.parent hu
 rw[←q.law.total]
 unfold geK geH geE
 exact svt (m:=geL Z₀) (Nat.cast_nonneg (α:=ℚ) bb9) h₁ h₂
end
section
section
open baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{Z₀ C:Ideal R}{F:R}{d:ℕ}{P:Phase}{z:Entry}{Γ:Finset K}
theorem ggo.proper(q:ggo P z Z₀ F d Γ)(h:1≤bbi F∨2≤bbh F):
  srW P z:=by
 have hm:=ggw q.parent.size q.law
 have hn:=ggs q.law
 have hg:=(ggy q.parent.size).trans q.size
 have hi:=ggz q.parent.size
 by_cases hy:1≤bbi F
 · have hv:1≤geF Z₀:=le_trans (by exact_mod_cast hy) hn
   obtain⟨M,hM⟩:=ggt q.parent.size
   obtain⟨N,hN⟩:=depth_nat' q.law
   exact q.aav (.high hv M N hM hN) (gc6.nkT Dual.slope _).le
    (nkS hi hm hn (ggu q.parent.size) hv hg.le)
 have hx:=h.resolve_left hy
 have hy':bbi F=0:=by omega
 have he:geF Z₀=0:=by rw[ggv q.law,hy',Nat.cast_zero,mul_zero]
 have hv:2≤geE Z₀:=le_trans (by exact_mod_cast hx) hm
 rw[he] at hg hn
 exact q.aav (.scalar he hv) (gc6.nkT Dual.slope _).le (avI hi hm hn hv hg.le)
section
variable{x m n g D:ℚ}
open Plane gc6
theorem svd{Q b w ma1 A v:ℚ}
  (hi:Index b Q)(hw:0≤w)(hw':2*w≤Q)
  (hm:w*(2*m+n*x)≤(2*b+Q)*(n*x))(hn:0≤n)
  (hx:x≤ ma1)(hX:ma1≤6)(hd:7≤D)(hA:10≤A)
  (hr:3*D/2≤A ∨
   (0≤v∧v*(2*m+n*ma1)≤D∧3*D/2+v*(3*n*ma1/2-m)≤A∧2*v*n*ma1≤183/1000*A)):
  (D-1)*(Q+w)+(1/8)*(b+x*Q)≤(A/a θ)*gc6.jet θ b Q:=by
 have hnn:0≤A:=by linarith only[hA]
 have h₁:D*(Q+w)≤A*Q+183/1000*A*(b-Q/2):=by
  rcases hr with ht|⟨hv,hD,hu,hr⟩
  · linarith only[mul_le_mul_of_nonneg_left hw' (show 0≤D by linarith only[hd]),
     mul_le_mul_of_nonneg_right ht hi.pos,mul_nonneg hnn hi.base]
  have h₂:w*(2*m+n*ma1)≤(2*b+Q)*(n*ma1):=by
   linarith only[hm,mul_nonneg (show 0≤2*b+Q-w by linarith only[hi.cap,hi.pos,hw'])
    (mul_nonneg hn (sub_nonneg.mpr hx))]
  have h₃:=mul_le_mul_of_nonneg_left h₂ hv
  have h₄:=mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hw')
  linarith only[h₃,h₄,mul_le_mul_of_nonneg_right hu hi.pos,mul_le_mul_of_nonneg_right hr hi.base]
 have h₂:(1/8+183/1000*A)/c θ≤A/a θ:=by
  norm_num[θ,a,c];linarith only[hA]
 apply le_trans _ (hi.factor Dual.slope h₂ (le_refl _))
 linarith only[h₁,hw,hi.pos,mul_le_mul_of_nonneg_right (hx.trans hX) hi.pos]
theorem sve{Q b w:ℚ}
  (hi:Index b Q)(hw:0≤w)(hw':2*w≤Q)
  (hm:w*(2*m+n*x)≤(2*b+Q)*(n*x))(hn:0<n)(hm':0≤ m)
  (hx:x≤4)(hg:Plane.fee θ m n≤g):
  ∃D:ℚ,7≤D∧D≤gbL g∧2*m+max 0 (x-2)*n≤D ∧
   (D-1)*(Q+w)+(1/8)*(b+x*Q)≤((1304/1000*gbL g)/a θ)*gc6.jet θ b Q:=by
 have h₀:10≤gbL g:=le_max_left _ _
 have h₁:val 610000000*g≤gbL g:=le_max_right _ _
 norm_num[Plane.fee,θ,val,Certificate.rat,unit] at hg h₁
 let D:ℚ:=max 7 (2*m+2*n)
 have hd:7≤D:=le_max_left _ _
 refine⟨D,hd,max_le (by linarith only[h₀]) (by linarith only[hg,h₁,hn,hm']),?_,?_⟩
 · have h₂:max 0 (x-2)≤(2:ℚ):=max_le (by norm_num) (by linarith only[hx])
   exact(add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h₂ hn.le)).trans (le_max_right _ _)
 apply svd (v:=390/1000) hi hw hw' hm hn.le hx (by norm_num) hd (by linarith only[h₀])
 by_cases he:3*D/2≤1304/1000*gbL g
 · exact Or.inl he
 right
 have he':7≤2*m+2*n:=by
  by_contra! ha
  rw[show D=7 from max_eq_left ha.le] at he
  linarith only[he,h₀]
 rw[show D=2*m+2*n from max_eq_right he'] at he ⊢
 exact⟨by norm_num,by linarith only[he,hg,h₁,hn,hm'],
  by linarith only[he,hg,h₁,hn,hm'],by linarith only[he,hg,h₁,hn,hm']⟩
theorem svf{Q b w:ℚ}
  (hi:Index b Q)(hw:0≤w)(hw':2*w≤Q)
  (hm:w*(2*m+n*x)≤(2*b+Q)*(n*x))(hn:0<n)(hm':0≤ m)
  (hx:x≤5)(hg:Plane.fee θ m n≤g):
  ∃D:ℚ,7≤D∧D≤gbL g∧2*m+max 0 (x-2)*n≤D ∧
   (D-1)*(Q+w)+(1/8)*(b+x*Q)≤((1413/1000*gbL g)/a θ)*gc6.jet θ b Q:=by
 have h₀:10≤gbL g:=le_max_left _ _
 have h₁:val 610000000*g≤gbL g:=le_max_right _ _
 norm_num[Plane.fee,θ,val,Certificate.rat,unit] at hg h₁
 let D:ℚ:=max 7 (2*m+3*n)
 have hd:7≤D:=le_max_left _ _
 refine⟨D,hd,max_le (by linarith only[h₀]) (by linarith only[hg,h₁,hn,hm']),?_,?_⟩
 · have h₂:max 0 (x-2)≤(3:ℚ):=max_le (by norm_num) (by linarith only[hx])
   exact(add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h₂ hn.le)).trans (le_max_right _ _)
 apply svd (v:=171/1000) hi hw hw' hm hn.le hx (by norm_num) hd (by linarith only[h₀])
 by_cases he:3*D/2≤1413/1000*gbL g
 · exact Or.inl he
 right
 have he':7≤2*m+3*n:=by
  by_contra! ha
  rw[show D=7 from max_eq_left ha.le] at he
  linarith only[he,h₀]
 rw[show D=2*m+3*n from max_eq_right he'] at he ⊢
 exact⟨by norm_num,by linarith only[he,hg,h₁,hn,hm'],
  by linarith only[he,hg,h₁,hn,hm'],by linarith only[he,hg,h₁,hn,hm']⟩
end
theorem ggo.m64(q:ggo P z Z₀ F d Γ)(hx:bbh F≤4)(hy:bbi F=1):
  a5d (P.L₀*gbL z.G)*z.N*aae.scale ≤
   inflate*aae.p*z.I*((1304/1000*gbL z.G)/Plane.a θ):=by
 obtain⟨hw,hw',hm,hn,hm'⟩:=q.agt hy
 have hv:=(mul_nonneg hn.le (Nat.cast_nonneg _)).trans hm'
 have hg:=(ggy q.parent.size).trans q.size
 obtain⟨D,hD,hd,hf,hr⟩:=sve (ggz q.parent.size) hw hw' hm hn hv
  (by exact_mod_cast hx) hg.le
 have hp:=(gbO z.G).le
 exact q.m9q hy (.cut (by omega) hy.le hD hd hf) (div_nonneg (by positivity) Dual.slope.ap.le) hr
theorem ggo.m65(q:ggo P z Z₀ F d Γ)(hx:bbh F≤5)(hy:bbi F=1):
  a5d (P.L₀*gbL z.G)*z.N*aae.scale ≤
   inflate*aae.p*z.I*((1413/1000*gbL z.G)/Plane.a θ):=by
 obtain⟨hw,hw',hm,hn,hm'⟩:=q.agt hy
 have hv:=(mul_nonneg hn.le (Nat.cast_nonneg _)).trans hm'
 have hg:=(ggy q.parent.size).trans q.size
 obtain⟨D,hD,hd,hf,hr⟩:=svf (ggz q.parent.size) hw hw' hm hn hv
  (by exact_mod_cast hx) hg.le
 have hp:=(gbO z.G).le
 exact q.m9q hy (.cut (by omega) hy.le hD hd hf) (div_nonneg (by positivity) Dual.slope.ap.le) hr
theorem ggo.low(q:ggo P z Z₀ F d Γ)(hx:bbh F≤6)(hy:bbi F≤1):
  srV P z:=by
 have hD:10≤gbL z.G:=le_max_left _ _
 have hp:0≤gbL z.G:=le_trans (by norm_num) hD
 exact q.aav (.low hx hy) (div_nonneg (by positivity) Dual.slope.ap.le)
  (svc (ggz q.parent.size) (by exact_mod_cast hx) (by exact_mod_cast hy) hD)
end
section
open baw baw.baA abk.Geometry ahk.Height ahk.Dual MvPolynomial
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
section
variable{C Z₀ J:Ideal R}{P:Phase}{s:K}
variable{G:a5j}{Γ t:Finset K}{h:ℕ}{m n:ℚ}
local notation "v" => MvPolynomial.X
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem ggJ{h₀:ℕ}(hb:sr0 C m n)(h:Parent Z₀ false)(hf:gc9 Z₀)
  (hl:Z₀≤C)(hi:¬ gc9 C)(hz:On G s C Γ)(hr:Clear C G s Γ)
  (pk:gc8 G s t h₀)(ht:gdb P h₀)(hΓ:Γ⊆t)(hm:m≤20000):
  (Γ.card:ℚ)≤ggp m*mixed C [B₂,S]:=by
 have hs:=gdr hb.size.le (gdo 2 2) geD
 have hm₀:=(hb.lower.trans hb.value).trans hb.order
 rcases Γ.eq_empty_or_nonempty with he|he
 · rw[he,Finset.card_empty,Nat.cast_zero,ggp];positivity
 obtain⟨f,hn,he',hw⟩:=sxo hb h hf hl hi hz hr he
 have h₁:=hw.trans hb.jet
 have h₂:2*(bbh (st3 f):ℚ)≤mixed C [B₂,S]:=
  (mul_le_mul_of_nonneg_left hw (by norm_num:(0:ℚ)≤2)).trans
   (geM (gdW geD) hb.size.le)
 have hd:bbh (st3 f)<bb9:=by
  exact_mod_cast ((h₁.trans hm).trans_lt (show(20000:ℚ)<bb9 by norm_num[bb9]))
 apply(nkH pk ⟨ht.low,ht.high⟩ hΓ hn (svV f 2 le_rfl)
  ⟨svV f 3 Dp,svV f 4 Dp⟩ hd
  (fun z h'=>hz z h' _ he')).trans
 unfold ggp
 linarith only[mul_le_mul h₁ h₂ (by positivity) hm₀,sq_nonneg (bbh (st3 f):ℚ)]
end
section
variable{C Z₀ J:Ideal R}{P:Phase}{s:K}{F:R}
variable{G:a5j}{Γ t:Finset K}{h d:ℕ}{k u l g η:ℚ}
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem m7r(q:baC Z₀ F d)(hp:Parent Z₀ false)(hv:dim (ggH Z₀)=3)
  (hx:1≤bbh F)(ha:bbf F<bb9)(hb:1≤bbg F)
  (hg:a7k Z₀=g)(h₁:g≤3400)(hj:ggq Z₀≤300000)
  (h₂:(bbh F:ℚ)*ggq Z₀≤570000000)(hp':ggn Z₀ F)
  (pk:gc8 G s t h)(ht:gdb P h)(hc:2*max (59883+(P.L₀:ℚ)) ((513+P.L₀)/θ)≤P.L₂)(hΓ:Γ⊆t)
  (hz:On G s Z₀ Γ)(hr:Clear Z₀ G s Γ)
  (hf:srP P (geE Z₀) (geF Z₀) g (bbh F) (bbi F) k u l):
  a5d k*Γ.card ≤
   row (bbh F) (bbi F) (m7Q F) k u l (ggp (geE Z₀)) (geH Z₀):=by
 obtain⟨L,hL⟩:=gds hp.prime (ggA hp.dGM) (show dim Z₀=2+1 from hp.size)
 have hfee:=((ggy hp.size).trans hg).le
 have hd:=ggu hp.size
 have h₀:=(Nat.cast_nonneg _).trans (ggs q)
 have hpos:=hf.dSc hd (h₀.trans ((Dual.slope.gdq hd).trans hfee))
 have hpos':=(m7R k).trans hpos.2.2
 have hpos'':=(m7S k).trans hpos'
 have hw:0≤ggp (geE Z₀):=mul_nonneg (by norm_num) (h₀.trans hd)
 have hm:=(ggr q hp.size (hg.le.trans h₁)).trans (show(3400:ℚ)/θ≤20000 by norm_num[θ])
 have hx':(1:ℚ)≤bbh F:=by exact_mod_cast hx
 have ha':0≤ m7Q F:=by unfold m7Q;positivity
 apply m7K hL hp.prime hp.size hp.dGM hz hx' (Nat.cast_nonneg _) ha'
  hpos.2.1 hpos'' hw
 intro C hC Γ' hsub h'
 obtain⟨hc',hl,he,hs⟩:=hL.has C hC
 have hvac:=m7U (k:=k) (y:=bbi F) hs.le hx' (Nat.cast_nonneg _) ha'
  hpos.2.1 hpos'' hw
 by_cases hs':gdy C 3
 · have hb':=ggB hL hp.prime hp.size hp.dGM hC hs'
    (le_refl _) (show mixed Z₀ [B₂,S,T]≤2*geE Z₀ by unfold geE;linarith) hd
   have hr':=hr.weaken hl hsub
   by_cases hi:gc9 C
   · have hu:=ggI q hp hv hj h₂ hc' hs hs' hl hi he hp'
     obtain⟨H,Q,b,hX,hY,hA⟩:=ggE q hp hl hb' (hg.le.trans h₁) ha hi hu
     exact b.ssA h' pk ht (hsub.trans hΓ) hr' hc hfee hX hY hf hA hw
   have hu:=ggJ hb' hp (ggF q hb) hl hi h' hr' pk ht (hsub.trans hΓ) hm
   exact((mul_le_mul_of_nonneg_left hu (m7S k)).trans
    (le_add_of_nonneg_left (mul_nonneg hpos'' (gdr hs.le (gdo ..) (gdo ..))))).trans hvac
 have hu:=ggC hp (ggF q hb) hc' hs hl he hs' h'
 exact((mul_le_mul hpos' hu (Nat.cast_nonneg _) hpos'').trans
  (le_add_of_nonneg_right (mul_nonneg (m7S k)
   (mul_nonneg hw (gdr hs.le (gdo ..) geD))))).trans hvac
end
section
open scoped Classical
variable{Z₀ J J':Ideal R}{f:lI2}{a b:ℕ}
variable{G:a5j}{s x y:K}{Γ t:Finset K}{h:ℕ}{P:Phase}
local notation "std" => standard (Fin 3) Ω
local notation "v" => MvPolynomial.X
theorem swA(pk:gc8 G s t h)(ht:gdb P h)(hΓ:Γ⊆t)
  (Z₀:Ideal R)(W:Ideal lI2):(swz Z₀ G s Γ W).card≤1:=by
 obtain⟨r,B,V,F,a,hp,_⟩:=pk.input ht.low ht.high
 apply Finset.card_le_one.mpr
 intro x hx y hy
 obtain⟨hx₀,J,q,hx₁,hx₂⟩:=Finset.mem_filter.mp hx
 obtain⟨hy₀,J',_,hy₁,hy₂⟩:=Finset.mem_filter.mp hy
 have hh:=q.common hx₁ hy₁ (hx₂.trans hy₂.symm)
 exact a6I.Curve.qqQ hp a6I.Curve.value (hΓ hx₀) (hΓ hy₀)
  ((algebraMap dVZ Ω).injective hh)
theorem m7C(hp:Parent Z₀ false)(hf:m7k Z₀ f b a)
  (hw:0<degreeOf 2 f)(hd:f.totalDegree<bb9)
  (pk:gc8 G s t h)(ht:gdb P h)(hΓ:Γ⊆t):
  ((m7B Z₀ G s Γ).card:ℚ)≤(f.totalDegree:ℚ)^2:=by
 obtain⟨hn,hm⟩:=sxl hf hw hd
 have hd₀:dim (psN Z₀)=1+1:=hp.jets
 obtain⟨L,hL⟩:=gds (hp.prime.comap pxe) hn hd₀
 apply le_trans _ (sxj hp hf hL hm)
 rw[←one_mul ((m7B Z₀ G s Γ).card:ℚ)]
 apply su5 (f:=swz Z₀ G s Γ) _ zero_le_one
 · intro W hW
   obtain⟨hw,_,_,hd'⟩:=hL.has W hW
   rw[one_mul]
   exact le_trans (by exact_mod_cast swA pk ht hΓ Z₀ W) (rTH hw hd')
 intro z hz
 obtain⟨hz',J,q,hj⟩:=Finset.mem_filter.mp hz
 have hi:=(stQ q.prime q.graph q.seed).trans q.lHR
 exact⟨psN J,hL.full _ (q.prime.comap pxe) (fun _ h=>q.parent h)
  (q.cut hf) hi,Finset.mem_filter.mpr ⟨hz',J,q,hj,rfl⟩⟩
theorem m8F(hp:Parent Z₀ false)(hf:m7k Z₀ f b a)
  (hw:0<degreeOf 2 f)(hi:0<hDJ Z₀)(hu:hDJ Z₀≤19000)
  (pk:gc8 G s t h)(ht:gdb P h)(hΓ:Γ⊆t):
  ∃Γ'⊆Γ,Clear Z₀ G s Γ' ∧
   (Γ.card:ℚ)≤(Γ':Finset K).card+(hDJ Z₀/gc6.c θ)^2:=by
 have hj:=m7t hf hi
 have hd:f.totalDegree<bb9:=by
  have he:=hj.trans (div_le_div_of_nonneg_right hu (gc6.hGw Dual.slope).le)
  exact_mod_cast he.trans_lt (show(19000:ℚ)/gc6.c θ<bb9 by norm_num[gc6.c,θ,bb9])
 have hh:=(m7C hp hf hw hd pk ht hΓ).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2)
 refine⟨_,Finset.sdiff_subset,m7l Z₀ G s Γ,?_⟩
 have ha:m7B Z₀ G s Γ⊆Γ:=Finset.filter_subset _ _
 have he:=congrArg (Nat.cast (R:=ℚ)) (Finset.card_sdiff_add_card_eq_card ha)
 rw[Nat.cast_add] at he
 exact he.symm.le.trans (add_le_add (le_refl _) hh)
end
end
end
end ahk.Geo.Flow
end
noncomputable section
namespace ahk.Certificate.a9e.a9c
set_option backward.isDefEq.respectTransparency false
open ahk.Dual ahk.Geo ahk.aae ahk.gc6 ahk.Plane
open abk.Geometry
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
def m8I(r:Entry):Entry:=
 {r with H:=r.G/2+hDi.B*(r.H-r.G/2)/B,J:=r.G/2+hDi.A*(r.J-r.G/2)/Dual.A}
theorem m8H(r:Entry):(m8I r).I=4*hDi.B*(r.H-r.G/2):=by
 norm_num[Entry.I,m8I,hDi.B,B]
<;>ring
theorem m8J(r:Entry):(m8I r).R=4*hDi.A*(r.J-r.G/2):=by
 norm_num[Entry.R,m8I,hDi.A,Dual.A]
<;>ring
structure m8D(p:af2):Prop where
 balance:2*max (59883+(p.phase.L₀:ℚ)) ((513+p.phase.L₀)/θ)≤p.phase.L₂
 low:p.tax.low=6823
 high:p.tax.high=37301
 limit:p.phase.L₂≤276686
 aTa:(p.phase.L₀≤11712∧p.tax.g₁=215494)∨p.tax.g₁=218732
 second:p.tax.g₂=4368
 arP:p.tax.g₃=358
 linear:p.tax.d₁=560653
 quiet:(p.phase.L₀≤11712∧p.tax.d₂=149729)∨p.tax.d₂=150308
 weight:(p.phase.L:ℚ)≤p.phase.L₂*Plane.a θ
variable{r:Entry}{p:af2}{x:ℚ}
theorem m8D.gbr(b:m8D p)(hn:0≤r.N)(hg:0≤r.G)(hf:r.G/2≤r.H)
  (hh:srW p.phase (m8I r))(hx:r.G≤x):
  r.G/2+p.tax.gbq x*r.N≤r.H:=by
 have h₀:=m7e (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg p.tax.L₂))
 unfold srW at hh
 rw[m8H] at hh
 have hi:=mul_nonneg (show 0≤4*hDi.B by norm_num[hDi.B]) (sub_nonneg.mpr hf)
 have h₁:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hn)
  gj8.le).trans hh
 have h₂:=(nkT Dual.slope _).trans_le (nkR hg hx)
 have h₃:=h₁.trans (mul_le_mul_of_nonneg_left (nkR hg hx)
  (mul_nonneg (mul_nonneg m66.le p_pos.le) hi))
 have h₄:37301*inflate*aae.p*(4*hDi.B)≤ scale:=by norm_num[inflate,aae.p,hDi.B,scale]
 rw[add_comm,←le_sub_iff_add_le,Tax.gbq,b.high,Nat.cast_ofNat,div_mul_eq_mul_div]
 apply(div_le_iff₀ h₂).mpr
 apply le_of_mul_le_mul_right _ gj8
 linarith only[h₃,mul_le_mul_of_nonneg_right h₄ (mul_nonneg (sub_nonneg.mpr hf) h₂.le)]
theorem m8D.sva(b:m8D p)(hn:0≤r.N)(hf:r.G/2≤r.H)
  (hh:a5d (p.phase.L₀*gbL r.G)*r.N*aae.scale ≤
   inflate*aae.p*(m8I r).I*((1304/1000*gbL r.G)/a θ)) (hx:r.G≤x):
  r.G/2+p.tax.gbQ 11 x*r.N≤r.H:=by
 have hd:gbL r.G≤gbL x:=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left hx (gcn _))
 have h₀:=m7e (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p.tax.L₀))
 rw[m8H] at hh
 have hi:=mul_nonneg (show 0≤4*hDi.B by norm_num[hDi.B]) (sub_nonneg.mpr hf)
 have h₁:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hn)
  gj8.le).trans hh
 have hd':(1304/1000*gbL r.G)/a θ≤(1304/1000*gbL x)/a θ:=by
  apply div_le_div_of_nonneg_right _ Dual.slope.ap.le
  linarith only[hd]
 have h₂:=h₁.trans (mul_le_mul_of_nonneg_left hd'
  (mul_nonneg (mul_nonneg m66.le p_pos.le) hi))
 have h₃:7848*inflate*aae.p*(4*hDi.B)*(1304/1000)≤ scale*a θ:=by
  norm_num[inflate,aae.p,hDi.B,a,θ,scale]
 have htax:p.tax.gbK 11=7848:=by rw[Tax.gbK,b.low];decide
 rw[add_comm,←le_sub_iff_add_le,Tax.gbQ,htax,Nat.cast_ofNat,div_mul_eq_mul_div]
 apply(div_le_iff₀ (gbO _)).mpr
 apply le_of_mul_le_mul_right _ (mul_pos gj8 Dual.slope.ap)
 rw[←mul_div_assoc] at h₂
 have h₄:=(le_div_iff₀ Dual.slope.ap).mp h₂
 linarith only[h₄,mul_le_mul_of_nonneg_right h₃
  (mul_nonneg (sub_nonneg.mpr hf) (gbO x).le)]
theorem m8D.svb(b:m8D p)(hn:0≤r.N)(hf:r.G/2≤r.H)
  (hh:a5d (p.phase.L₀*gbL r.G)*r.N*aae.scale ≤
   inflate*aae.p*(m8I r).I*((1413/1000*gbL r.G)/a θ)) (hx:r.G≤x):
  r.G/2+p.tax.gbQ 10 x*r.N≤r.H:=by
 have hd:gbL r.G≤gbL x:=
  max_le_max le_rfl (mul_le_mul_of_nonneg_left hx (gcn _))
 have h₀:=m7e (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p.tax.L₀))
 rw[m8H] at hh
 have hi:=mul_nonneg (show 0≤4*hDi.B by norm_num[hDi.B]) (sub_nonneg.mpr hf)
 have h₁:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hn)
  gj8.le).trans hh
 have hd':(1413/1000*gbL r.G)/a θ≤(1413/1000*gbL x)/a θ:=by
  apply div_le_div_of_nonneg_right _ Dual.slope.ap.le
  linarith only[hd]
 have h₂:=h₁.trans (mul_le_mul_of_nonneg_left hd'
  (mul_nonneg (mul_nonneg m66.le p_pos.le) hi))
 have h₃:7242*inflate*aae.p*(4*hDi.B)*(1413/1000)≤ scale*a θ:=by
  norm_num[inflate,aae.p,hDi.B,a,θ,scale]
 have htax:p.tax.gbK 10=7242:=by rw[Tax.gbK,b.low];decide
 rw[add_comm,←le_sub_iff_add_le,Tax.gbQ,htax,Nat.cast_ofNat,div_mul_eq_mul_div]
 apply(div_le_iff₀ (gbO _)).mpr
 apply le_of_mul_le_mul_right _ (mul_pos gj8 Dual.slope.ap)
 rw[←mul_div_assoc] at h₂
 have h₄:=(le_div_iff₀ Dual.slope.ap).mp h₂
 linarith only[h₄,mul_le_mul_of_nonneg_right h₃
  (mul_nonneg (sub_nonneg.mpr hf) (gbO x).le)]
end ahk.Certificate.a9e.a9c
end
namespace ahk.Certificate.a9e.a9c
open ahk.Dual
theorem svz{k:ℕ}{l:List Bin}{i:Bin}
  (h:m8D (gaj k i).ag9.law)
  (next:∀j∈l,m8D (gaj k j).ag9.law):
  ∀j∈i::l,m8D (gaj k j).ag9.law:=by
 intro j hj
 rcases List.mem_cons.mp hj with rfl|u
 · exact h
 exact next j u
theorem ssM:2*max (59883+((11186:ℕ):ℚ)) ((513+((11186:ℕ):ℚ))/θ)≤((267738:ℕ):ℚ):=by norm_num[θ]
theorem syg:((51301:ℕ):ℚ)≤((267738:ℕ):ℚ)*Plane.a θ:=by norm_num[Plane.a,θ]
theorem ssN:2*max (59883+((11712:ℕ):ℚ)) ((513+((11712:ℕ):ℚ))/θ)≤((268674:ℕ):ℚ):=by norm_num[θ]
theorem syh:((51769:ℕ):ℚ)≤((268674:ℕ):ℚ)*Plane.a θ:=by norm_num[Plane.a,θ]
theorem ssO:2*max (59883+((15488:ℕ):ℚ)) ((513+((15488:ℕ):ℚ))/θ)≤((276686:ℕ):ℚ):=by norm_num[θ]
theorem syi:((55775:ℕ):ℚ)≤((276686:ℕ):ℚ)*Plane.a θ:=by norm_num[Plane.a,θ]
theorem svE:∀i∈f8Q.aQ9 0,m8D (gaj 0 i).ag9.law:=
 fun _ h=>by simp[f8Q.aQ9] at h
theorem svF:∀i∈f8Q.aQ9 1,m8D (gaj 1 i).ag9.law:=
 svz (i:=j1N) (show m8D f9X.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j1O) (show m8D f97.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j1S) (show m8D f9F.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j1T) (show m8D f9O.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j1U) (show m8D f9Y.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j1V) (show m8D f98.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j1W) (show m8D f9G.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j1X) (show m8D f9P.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j1Y) (show m8D f9Z.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j1Z) (show m8D f99.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j1P) (show m8D f9H.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j1Q) (show m8D f9Q.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j1R) (show m8D f90.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 (by simp)
theorem svG:∀i∈f8Q.aQ9 2,m8D (gaj 2 i).ag9.law:=
 svz (i:=j2s) (show m8D gaa.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j2t) (show m8D f9I.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j2v) (show m8D f9R.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j2w) (show m8D f91.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j2x) (show m8D gab.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j2y) (show m8D f9J.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j2z) (show m8D f9S.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j2A) (show m8D f92.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j2B) (show m8D gac.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j2C) (show m8D f9K.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 svz (i:=j2u) (show m8D f9T.ag9.law from ⟨ssM,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syg⟩) <|
 (by simp)
theorem svH:∀i∈f8Q.aQ9 3,m8D (gaj 3 i).ag9.law:=
 svz (i:=j21) (show m8D f93.ag9.law from ⟨ssN,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syh⟩) <|
 svz (i:=j22) (show m8D gad.ag9.law from ⟨ssN,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syh⟩) <|
 svz (i:=j26) (show m8D f9L.ag9.law from ⟨ssN,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syh⟩) <|
 svz (i:=j27) (show m8D f9U.ag9.law from ⟨ssN,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syh⟩) <|
 svz (i:=j28) (show m8D f94.ag9.law from ⟨ssN,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syh⟩) <|
 svz (i:=j29) (show m8D f9C.ag9.law from ⟨ssN,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syh⟩) <|
 svz (i:=j3a) (show m8D f9M.ag9.law from ⟨ssN,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syh⟩) <|
 svz (i:=j3b) (show m8D f9V.ag9.law from ⟨ssN,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syh⟩) <|
 svz (i:=j3c) (show m8D f95.ag9.law from ⟨ssN,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syh⟩) <|
 svz (i:=j3d) (show m8D f9D.ag9.law from ⟨ssN,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syh⟩) <|
 svz (i:=j23) (show m8D f9N.ag9.law from ⟨ssN,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syh⟩) <|
 svz (i:=j24) (show m8D f9W.ag9.law from ⟨ssN,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syh⟩) <|
 svz (i:=j25) (show m8D f96.ag9.law from ⟨ssN,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syh⟩) <|
 (by simp)
theorem svI:∀i∈f8Q.aQ9 4,m8D (gaj 4 i).ag9.law:=
 svz (i:=j3G) (show m8D f9E.ag9.law from ⟨ssO,rfl,rfl,by decide+kernel,by decide+kernel,rfl,rfl,rfl,by decide+kernel,syi⟩) <|
 (by simp[ahk.Certificate.a9e.f9B])
theorem svD{k:ℕ}(hk:k≤4){i:Bin}(hi:i∈f8Q.aQ9 k):
  m8D (gaj k i).ag9.law:=by
 interval_cases k
 · exact svE i hi
 · exact svF i hi
 · exact svG i hi
 · exact svH i hi
 · exact svI i hi
end ahk.Certificate.a9e.a9c
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.Flow
open baw baw.baA abk.Geometry ahk.Height ahk.Dual MvPolynomial
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
/- IrisDrowsyClear -/
section
open scoped Classical
variable{Z₀ J J':Ideal R}{f:lI2}{a b:ℕ}
variable{G:a5j}{s x y:K}{Γ t:Finset K}{h:ℕ}{P:Phase}
variable{d:ℕ}{F:R}
theorem stn(q:baC Z₀ F d)(hb:1≤bbf F):gc9 Z₀:=by
 apply bot_unique
 intro f hf
 rw[Ideal.mem_bot]
 by_contra hn
 have h₁:=(q.test (st3 f) (svV f 2 le_rfl)).mp hf
 have h₂:=syc 3 h₁ ((map_ne_zero_iff _ (rename_injective _ pair_inj)).mpr hn)
 rw[svV f 3 Dp] at h₂
 exact(not_le_of_gt hb) h₂
theorem suO(hf:m7k Z₀ f b a)(hi:0<ggq Z₀):
  (f.totalDegree:ℚ)≤ggq Z₀/gc6.c θ:=by
 have hp:0<a:=by
  by_contra! hb
  rw[hf.ssY,Nat.eq_zero_of_le_zero hb,Nat.cast_zero,zero_mul] at hi
  exact lt_irrefl _ hi
 apply(le_div_iff₀ (gc6.hGw Dual.slope)).mpr
 rw[mul_comm,hf.ssY]
 exact(pxF f).trans (le_mul_of_one_le_left (pvx ..) (by exact_mod_cast hp))
theorem nkU(hf:m7k Z₀ f b a)(q:baC Z₀ F d)(hb:1≤bbf F):
  0<degreeOf 2 f:=by
 by_contra! h₀
 have hw:degreeOf 2 (pxe f)=0:=by
  change degreeOf (rqG slots 2) (rename (rqG slots) f)=0
  rw[degreeOf_rename_of_injective nsx]
  exact Nat.eq_zero_of_le_zero h₀
 have hh:=syc 3 ((q.test _ hw).mp hf.mem) hf.prime.ne_zero
 rw[(nkx f).1] at hh
 exact(not_le_of_gt hb) hh
theorem nkP(hp:Parent Z₀ false)(hf:m7k Z₀ f b a)
  (hw:0<degreeOf 2 f)(hi:0<ggq Z₀)(hu:ggq Z₀≤247000)
  (pk:gc8 G s t h)(ht:gdb P h)(hΓ:Γ⊆t):
  ∃Γ'⊆Γ,Clear Z₀ G s Γ' ∧
   (Γ.card:ℚ)≤(Γ':Finset K).card+(ggq Z₀/gc6.c θ)^2:=by
 have hj:=suO hf hi
 have hd:f.totalDegree<bb9:=by
  have he:=hj.trans (div_le_div_of_nonneg_right hu (gc6.hGw Dual.slope).le)
  exact_mod_cast he.trans_lt (show(247000:ℚ)/gc6.c θ<bb9 by norm_num[gc6.c,θ,bb9])
 have hh:=(m7C hp hf hw hd pk ht hΓ).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2)
 refine⟨_,Finset.sdiff_subset,m7l Z₀ G s Γ,?_⟩
 have ha:m7B Z₀ G s Γ⊆Γ:=Finset.filter_subset _ _
 have he:=congrArg (Nat.cast (R:=ℚ)) (Finset.card_sdiff_add_card_eq_card ha)
 rw[Nat.cast_add] at he
 exact he.symm.le.trans (add_le_add (le_refl _) hh)
end
/- IrisDrowsyFare -/
section
variable{C Z₀ J:Ideal R}{P:Phase}{s:K}{F:R}
variable{G:a5j}{Γ t:Finset K}{h d:ℕ}{k u l g η:ℚ}
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem nkQ(q:baC Z₀ F d)(hp:Parent Z₀ false)(hv:dim (ggH Z₀)=3)
  (hx:1≤bbh F)(ha:bbf F<bb9)(hb:1≤bbf F)
  (hg:a7k Z₀=g)(h₁:g≤3400)(hj:ggq Z₀≤300000)
  (h₂:(bbh F:ℚ)*ggq Z₀≤570000000)(hp':ggn Z₀ F)
  (pk:gc8 G s t h)(ht:gdb P h)(hc:2*max (59883+(P.L₀:ℚ)) ((513+P.L₀)/θ)≤P.L₂)(hΓ:Γ⊆t)
  (hz:On G s Z₀ Γ)(hr:Clear Z₀ G s Γ)
  (hf:srP P (geE Z₀) (geF Z₀) g (bbh F) (bbi F) k u l):
  a5d k*Γ.card ≤
   row (bbh F) (bbi F) (m7Q F) k u l (ggp (geE Z₀)) (geH Z₀):=by
 obtain⟨L,hL⟩:=gds hp.prime (ggA hp.dGM) (show dim Z₀=2+1 from hp.size)
 have hfee:=((ggy hp.size).trans hg).le
 have hd:=ggu hp.size
 have h₀:=(Nat.cast_nonneg _).trans (ggs q)
 have hpos:=hf.dSc hd (h₀.trans ((Dual.slope.gdq hd).trans hfee))
 have hpos':=(m7R k).trans hpos.2.2
 have hpos'':=(m7S k).trans hpos'
 have hw:0≤ggp (geE Z₀):=mul_nonneg (by norm_num) (h₀.trans hd)
 have hm:=(ggr q hp.size (hg.le.trans h₁)).trans (show(3400:ℚ)/θ≤20000 by norm_num[θ])
 have hx':(1:ℚ)≤bbh F:=by exact_mod_cast hx
 have ha':0≤ m7Q F:=by unfold m7Q;positivity
 apply m7K hL hp.prime hp.size hp.dGM hz hx' (Nat.cast_nonneg _) ha'
  hpos.2.1 hpos'' hw
 intro C hC Γ' hsub h'
 obtain⟨hc',hl,he,hs⟩:=hL.has C hC
 have hvac:=m7U (k:=k) (y:=bbi F) hs.le hx' (Nat.cast_nonneg _) ha'
  hpos.2.1 hpos'' hw
 by_cases hs':gdy C 3
 · have hb':=ggB hL hp.prime hp.size hp.dGM hC hs'
    (le_refl _) (show mixed Z₀ [B₂,S,T]≤2*geE Z₀ by unfold geE;linarith) hd
   have hr':=hr.weaken hl hsub
   by_cases hi:gc9 C
   · have hu:=ggI q hp hv hj h₂ hc' hs hs' hl hi he hp'
     obtain⟨H,Q,b,hX,hY,hA⟩:=ggE q hp hl hb' (hg.le.trans h₁) ha hi hu
     exact b.ssA h' pk ht (hsub.trans hΓ) hr' hc hfee hX hY hf hA hw
   have hu:=ggJ hb' hp (stn q hb) hl hi h' hr' pk ht (hsub.trans hΓ) hm
   exact((mul_le_mul_of_nonneg_left hu (m7S k)).trans
    (le_add_of_nonneg_left (mul_nonneg hpos'' (gdr hs.le (gdo ..) (gdo ..))))).trans hvac
 have hu:=ggC hp (stn q hb) hc' hs hl he hs' h'
 exact((mul_le_mul hpos' hu (Nat.cast_nonneg _) hpos'').trans
  (le_add_of_nonneg_right (mul_nonneg (m7S k)
   (mul_nonneg hw (gdr hs.le (gdo ..) geD))))).trans hvac
end
end ahk.Geo.Flow
/- IrisDrowsyTrial -/
section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{Z₀ J:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F Q N D₀:R}{d:ℕ}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
variable{family:Family}{top ρ:ℕ}
namespace Flow
variable{P:Phase}{k u l v:ℚ}
structure nkO(P:Phase) (z:Entry) (Z₀:Ideal R) (F:R) (d:ℕ) (Γ:Finset K):Prop where
 parent:Parent Z₀ false
 view:dim (ggH Z₀)=3
 law:baC Z₀ F d
 total:1≤bbh F
 suA:bbg F=0
 size:a7k Z₀=z.G
 left:hDJ Z₀=0
 right:ggq Z₀=z.R
 cap:z.R≤300000
 ahF:z.N=0∨z.N*aae.scale+m7n z.G≤Γ.card
 aKV:∀k u l:ℚ,srP P (geE Z₀) (geF Z₀) z.G (bbh F) (bbi F) k u l →
  a5d k*Γ.card ≤
   row (bbh F) (bbi F) (m7Q F) k u l (ggp (geE Z₀)) (geH Z₀)
theorem nkO.factor(q:nkO P z Z₀ F d Γ):
  gc6.jet θ (geK Z₀) (geL Z₀)≤z.R:=by
 have hh:=gbo q.parent.size
 rwa[q.left,q.right,mul_zero,zero_add] at hh
theorem nkO.ajE(q:nkO P z Z₀ F d Γ):
  extra (bbh F) (bbi F) (geE Z₀) (geF Z₀)
   (ggp (geE Z₀))≤ m7n z.G:=by
 have hx:=ggw q.parent.size q.law
 have hy:=ggs q.law
 have ho:=ggu q.parent.size
 have hm:=(show(1:ℚ)≤bbh F by exact_mod_cast q.total).trans hx
 have hm':=le_trans (by norm_num:(0:ℚ)≤1) hm
 apply(stJ ho hx (hy.trans ho) ((Nat.cast_nonneg _).trans hy)).trans
 have hh:=pow_le_pow_left₀ hm' (ggr q.law q.parent.size q.size.le) 2
 unfold ggp m7n
 linarith only[hh,mul_le_mul_of_nonneg_left hm hm',hm']
theorem nkO.aav(q:nkO P z Z₀ F d Γ)
  (hf:srP P (geE Z₀) (geF Z₀) z.G (bbh F) (bbi F) k u l)(hv:0≤v)
  (hr:u*((bbi F+1/2:ℚ)*geL Z₀)+l*(geK Z₀+bbh F*geL Z₀) ≤
   v*gc6.jet θ (geK Z₀) (geL Z₀)):
  a5d k*z.N*aae.scale≤z.R*v:=by
 have ho:=ggu q.parent.size
 have hg:=(ggy q.parent.size).trans q.size
 have hn:=(Nat.cast_nonneg _).trans (ggs q.law)
 have h₀:=hf.dSc ho (hn.trans ((Dual.slope.gdq ho).trans hg.le))
 have hh:=(q.aKV k u l hf).trans (fDQ q.law q.parent.prime q.parent.size
  q.parent.dGM q.view q.total h₀.2.1 (by linarith only[h₀.2.2]))
 have hi:=(ggz q.parent.size).ggD Dual.slope
 have ht:=mul_le_mul_of_nonneg_left q.factor hv
 rcases q.ahF with he|he
 · rw[he,mul_zero,zero_mul]
   exact mul_nonneg (hi.trans q.factor) hv
 linarith only[hr,ht,hh,mul_le_mul_of_nonneg_left (add_le_add_right q.ajE
  (z.N*aae.scale) |>.trans he) (m7S k)]
end Flow
end ahk.Geo
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.srO
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open MvPolynomial
variable{g:a5j}{s z:K}{Γ t:Finset K}{h:ℕ}{c:Phase}
/- IrisEchoCycle -/
section
def swD:dVZ ≃+* dVZ:=
 IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv (frobeniusEquiv L K1.p))
def rotate:Ω ≃+* Ω:=IsAlgClosure.equivOfEquiv Ω Ω swD
theorem swF(u:Polynomial L):
  rotate (algebraMap dVZ Ω (algebraMap (Polynomial L) dVZ u)) =
   algebraMap dVZ Ω (algebraMap (Polynomial L) dVZ (u.map (frobenius L K1.p))):=by
 rw[rotate,IsAlgClosure.equivOfEquiv_algebraMap,swD,
  IsFractionRing.ringEquivOfRingEquiv_algebraMap]
 rfl
theorem swE(z:K):rotate (label z)=label (a6J.a6M.σ z):=by
 simp only[label,RingHom.comp_apply,swF,Polynomial.map_C]
 change algebraMap dVZ Ω (algebraMap (Polynomial L) dVZ
  (Polynomial.C ((algebraMap K L z)^K1.p))) =
  algebraMap dVZ Ω (algebraMap (Polynomial L) dVZ
  (Polynomial.C (algebraMap K L (z^K1.p))))
 rw[map_pow (algebraMap K L)]
def rev:Equiv.Perm (Fin 5):=Equiv.swap 3 4
theorem lN9(p:gc8 g s t h)(q:nku h)(hz:z∈t)
  (i:Fin 5)(hi:i≠4):point g s z (rev i)=rotate (point g s z i):=by
 obtain⟨r,B,V,F,a,b,_⟩:=p.input q.low q.high
 have h₀:=b.sjr hz
 have h₁:=congrArg Polynomial.derivative h₀
 have h₂:=congrArg (Polynomial.hasseDeriv 2) h₀
 rw[Polynomial.derivative_map] at h₁
 rw[Polynomial.hasseDeriv_map] at h₂
 let f:=(algebraMap dVZ Ω).comp (algebraMap (Polynomial L) dVZ)
 have hu (u:Polynomial L) (hu:u.map (frobenius L K1.p)=u):f u=rotate (f u):=by
  rw[show f u=algebraMap dVZ Ω (algebraMap (Polynomial L) dVZ u) from rfl,
   swF,hu]
 fin_cases i
 · exact hu _ h₀
 · exact hu _ h₁
 · exact hu _ h₂
 · rw[show rev (Fin.mk 3 Dp)=4 by decide]
   change point g s z 4=rotate (point g s z 3)
   rw[arP,aum,map_sub,swE,swE]
 exact(hi rfl).elim
end
/- IrisEchoLaw -/
section
def twist:R ≃+* R:=
 (MvPolynomial.mapEquiv (Fin 5) rotate).trans (renameEquiv Ω rev).toRingEquiv
theorem sx0(F:R):twist F=rename rev (MvPolynomial.map rotate.toRingHom F):=rfl
theorem sx1(a:Ω):twist (C a)=C (rotate a):=by
 rw[sx0,map_C,rename_C]
 rfl
theorem sx5(i:Fin 5):twist (MvPolynomial.X i)=MvPolynomial.X (rev i):=by
 rw[sx0,map_X,rename_X]
theorem sx2(F:R)(i:Fin 5):degreeOf (rev i) (twist F)=degreeOf i F:=by
 rw[sx0,degreeOf_rename_of_injective rev.injective,degreeOf_eq_sup,
  support_map_of_injective _ rotate.toRingHom.injective,←degreeOf_eq_sup]
theorem sx6(F:R):bbh (twist F)=bbh F:=by
 unfold bbh wt
 rw[sx0,support_rename_of_injective rev.injective,
  support_map_of_injective _ rotate.toRingHom.injective,Finset.sup_image]
 apply Finset.sup_congr rfl
 intro m _
 change Finsupp.mapDomain rev m (rev 0)+Finsupp.mapDomain rev m (rev 1) +
   Finsupp.mapDomain rev m (rev 2)=m 0+m 1+m 2
 simp only[Finsupp.mapDomain_apply_of_injective rev.injective]
theorem l4p(p:gc8 g s t h)(q:nku h)(hz:z∈t)(F:R)
  (hb:bbg F=0):
  aeval (point g s z) (twist F)=rotate (aeval (point g s z) F):=by
 let a:=(aeval (R:=Ω) (point g s z)).toRingHom
 change ((a.comp twist.toRingHom) F=(rotate.toRingHom.comp a) F)
 apply hom_congr_vars _ _ rfl
 · ext u
   simp only[RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    sx1,a,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,
    Algebra.algebraMap_self_apply]
 intro i hi _
 have he:i≠4:=by rintro rfl;exact(mem_vars_iff_degreeOf_ne_zero.mp hi) hb
 change aeval (point g s z) (twist (MvPolynomial.X i))=rotate (aeval (point g s z) (MvPolynomial.X i))
 rw[sx5,aeval_X,aeval_X]
 exact lN9 p q hz i he
end
end ahk.Geo.srO
end
end
end
noncomputable section
namespace abk.Geometry.rGN
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
open aj0 rGM
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
  {v r:ι→k}{B:MvPolynomial σ k}{G:ℕ→MvPolynomial σ k}
  {m n a d:ℕ}
theorem svn{T:Finset ι}{x:σ→k}{e:ℕ}
  (hv:Function.Injective v)(hn:∀i∈T,v i≠0)
  (ht:e+4177+d≤T.card)(hb:eval x B≠0)
  (H:Finset ι)(he:∀i∈T,eval x (lAZ d v r B G i)=0↔i∈H):
  (mat d e (min e 4177) T v r B G).det∈afE x (e-(T \ H).card) ∧
  ((T \ H).card=e→eval x (mat d e (min e 4177) T v r B G).det≠0):=by
 have he':T.filter (fun i=>eval x (lAZ d v r B G i)≠0)=T \ H:=by
  ext i
  rw[mem_filter,Finset.mem_sdiff]
  exact and_congr_right fun hi=>not_congr (he i hi)
 constructor
 · by_cases heq:(T \ H).card≤e
   · apply aM0 hv hn (min_le_left ..) (by omega) hb
     rw[he']
     omega
   · rw[Nat.sub_eq_zero_of_le (by omega)]
     exact aku.mpr fun _ h=>by omega
 · intro heq
   have hs:=congrArg (eval x)
    (rGM.scale (e:=e) (k:=min e 4177) (d:=d) (c:=r) (B:=B) (G:=G) hv hn (min_le_left ..) (by omega))
   rw[map_mul,map_mul,map_pow (eval x) B (j4M _)] at hs
   intro h
   rw[h,mul_zero] at hs
   refine mul_ne_zero (pow_ne_zero _ hb) (lAm hv hn ?_) hs.symm
   rw[←heq,←he']
   congr 1
   exact filter_congr fun i hi=>by simp[twist,pow_ne_zero _ (hn i hi)]
theorem sxG(v r:ι→k)(hv:Function.Injective v)
  (hn:∀i∈S,v i≠0)(hb:∀z∈c,eval (j z) B≠0)
  (hon:∀g∈P, ∀z∈c,eval (j z) g=0)
  (he:∀z∈c, ∀i∈S,eval (j z) (lAZ d v r B G i)=0↔i∈A z)
  (hc:abo w n B)(hg:∀l≤d,abo w (m+l*n) (G l))
  {T:Finset ι}(ht:T⊆S)
  {e : ℕ} (hsize : e+4177+d ≤ T.card) {z : «Z»} (hz : z ∈ c) (hmiss : (T \ A z).card = e) :
  ∃g:R,g∉P∧abo w (e*m+j4M (e-min e 4177)*n) g ∧
   ∀y∈c,g∈afE (j y) (e-(T \ A y).card):=by
 have hi (y : «Z») (hy : y ∈ c) :=
  svn hv (fun i h=>hn i (ht h)) hsize (hb y hy)
   (A y) (v:=v) (r:=r) (G:=G) (fun i h=>he y hy i (ht h))
 exact⟨_,fun hh=>(hi z hz).2 hmiss (hon _ hh z hz),rGM.agx (min_le_left ..) hc hg,fun y hy=>(hi y hy).1⟩
end abk.Geometry.rGN
end
noncomputable section
namespace abk.Geometry
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Filter
open scoped Classical
variable{σ k:Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
  {w:σ→ℕ}{b:ℚ}{L:ℕ}
section
open r5m
namespace Weights
theorem stO{a m n q:ℕ}{u M:ℚ}(ha:0<a)(hm:m≤10*a)(hn:n≤2*a)
  (hq:q≤83868)(ht:259989*(a:ℚ)≤M)(hu:0≤u)
  (he:u*M≤ ↑(q*m+aj0.j4M (q-min q 4177)*n)+1):
  u/262144≤131072/264237*((q:ℚ)/262144-450/262144)^2+1/81000:=by
 have ha':(1:ℚ)≤a:=by exact_mod_cast ha
 have hh:4*(q*m+aj0.j4M (q-min q 4177)*n)≤4*(83868*(10*a))+ (q-min q 4177)*(q-min q 4177)*(2*a):=by
  rw[mul_add,←mul_assoc 4 (aj0.j4M (q-min q 4177)),mul_comm 4 (aj0.j4M (q-min q 4177))]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq hm))
   (Nat.mul_le_mul (aj0.span_le (q-min q 4177)) hn)
 have hh':4*((q:ℚ)*m+aj0.j4M (q-min q 4177)*(n:ℚ)) ≤
   4*(83868*(10*(a:ℚ)))+ ((q-min q 4177:ℕ):ℚ)*↑(q-min q 4177:ℕ)*(2*a):=by exact_mod_cast hh
 have lower:((q-min q 4177:ℕ):ℚ)*↑(q-min q 4177:ℕ)≤(96/100:ℚ)^2*((q:ℚ)-450)^2:=by
  rcases le_total q 4177 with h|h
  · rw[min_eq_left h,Nat.sub_self,Nat.cast_zero,mul_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · rw[min_eq_right h,Nat.cast_sub h,←mul_pow]
    have h₁:(4177:ℚ)≤q:=by exact_mod_cast h
    have h₂:(q:ℚ)≤83868:=by exact_mod_cast hq
    rw[←pow_two]
    push_cast
    apply pow_le_pow_left₀ _ _ 2<;>linarith only[h₁,h₂]
 have lm:=mul_le_mul_of_nonneg_right lower (by positivity:(0:ℚ)≤2*a)
 push_cast at he
 apply(mul_le_mul_iff_right₀ (show 0<(a:ℚ) by positivity)).mp
 linarith only[ha',hh',lm,he,mul_le_mul_of_nonneg_left ht hu,
  mul_nonneg (Nat.cast_nonneg (α:=ℚ) a) (sq_nonneg ((q:ℚ)-450))]
end Weights
end
section
open r5m aj0
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
  {v r:ι→k}{B:MvPolynomial σ k}{G:ℕ→MvPolynomial σ k}
  {m n a d:ℕ}
theorem Weights.ssJ(W:Weights c j w P 262144)(h:rGL c S A)
  (ha:0<a)(hm:m≤10*a)(hn:n≤2*a)
  (htot:259989*(a:ℚ)≤W.total)(ha':∀z∈c,20000*W.m z≤W.total)
  (v r:ι→k)(hv:Function.Injective v)(hv':∀i∈S,v i≠0)
  (hb:∀z∈c,eval (j z) B≠0)
  (hon:∀g∈P, ∀z∈c,eval (j z) g=0)
  (he:∀z∈c, ∀i∈S,eval (j z) (lAZ 132932 v r B G i)=0↔i∈A z)
  (hc:abo w n B)(hg:∀l≤132932,abo w (m+l*n) (G l)):False:=by
 have hp:0<W.total:=lt_of_lt_of_le (by positivity) htot
 let D:=W.r5E hp ha'
 apply r5m.force h D
 intro z hz T ht e hs he'
 obtain⟨g,hg',hc',ho⟩:=rGN.sxG v r hv hv' hb hon he hc hg ht (by omega) hz he'
  -- A test can only miss coordinates outside the anchor's own agreement set.
 have hq:e≤83868:=by
  have hsmall:T \ A z⊆S \ A z:=by
   intro x hx
   exact mem_sdiff.mpr ⟨ht (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have hbound:=card_le_card hsmall
  rw[he',card_sdiff_of_subset (h.contained z hz),h.size] at hbound
  have hmany:=h.many z hz
  omega
 let t (y : «Z») := e - (T \ A y).card
 have hd:0≤D.expect (fun y=>(t y:ℚ)):=
  sum_nonneg fun i hi=>mul_nonneg (D.nonneg i hi) (Nat.cast_nonneg _)
 exact stO ha hm hn hq htot hd (W.r5C hp ha' hg' hc' t
  (fun y _=>(Nat.sub_le _ _).trans (hq.trans Dp)) ho)
end
end abk.Geometry
end
noncomputable section
namespace ahk.Geo.baE.gip
set_option backward.isDefEq.respectTransparency false
section
open abk.Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative abk.aj0
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Polynomial Classical
open r5n
variable{r:I→K}{g:a5j}{t u:Finset K}{a d h:ℕ}{s z:K}
variable{σ:Type}{x:K→σ→Ω}
variable{B:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (MvPolynomial σ Ω)}{v:σ→ℕ}
theorem hFF.swR(hg:Agreement g s t h)(hd:h≤1861)(hs:u⊆t)
  (hc:hFF x g u B G 136659)(hb:∀z∈u,eval (x z) B≠0)
  (hB:abo v 2 B)(hG:∀l≤136659,abo v (10+l*2) (G l))
  (hon:∀q∈P, ∀z∈u,eval (x z) q=0)
  (i:σ)(hi:v i≤10)(hv:∀y:K,MvPolynomial.X i-C (x y i)∉P)
  (W:Weights u x v P 262144):W.total<260000:=by
 by_contra! hw
 obtain⟨r,U,V,F,a,H,hfull,hdeg⟩:=hg
 have hcap:131071+U.natDegree-a≤136659:=by omega
 have hcap₂:131071+U.natDegree-a≤132932:=by omega
 obtain⟨y,hy⟩:=rGW H.toPacket hcap
 let c:=u.filter fun z=>z≠y
 have hu:c⊆u:=filter_subset _ _
 have h:abk.r5m.rGL c univ (fun z=>marks r (g z)):=by
  refine⟨by rw[card_univ,IRSProfile.card_index],fun _ _=>subset_univ _,
   fun z hz=>hfull _ (hs (hu hz)),fun z hz=>hy z (hs (hu hz)) (mem_filter.mp hz).2,
   fun z hz z' hz' hne=>rG8 H.toPacket hcap (hs (hu hz)) (hs (hu hz')) hne⟩
 have hL (z:K):abo v 10 (MvPolynomial.X i-C (x z i)):=
  ((abo.var (w:=v) _).mono hi).sub ((abo.const _).mono (Nat.zero_le _))
 let D:=W.trim hu
 have ht:259989*(↑(1:ℕ):ℚ)≤D.total:=by
  have hq:=W.ank hu Dp (hv y) (hL y) (by
   intro z hz hu'
   have hzy:z=y:=by
    by_contra hne
    exact hu' (mem_filter.mpr ⟨hz,hne⟩)
   rw[map_sub,eval_X,eval_C,hzy,sub_self])
  change W.total-((↑(10:ℕ):ℚ)+1)≤D.total at hq
  norm_num at hq ⊢
  linarith only[hw,hq]
 have ha (z:K) (hz:z∈c):20000*D.m z≤D.total:=by
  have he:=D.atom Dp (hv z) (hL z) hz (by rw[map_sub,eval_X,eval_C,sub_self])
  norm_num at he ht
  linarith only[he,ht]
 refine D.ssJ h Dp Dp Dp ht ha
  offset (embedK ∘ r) r5t (fun i _=>nsH i)
  (fun z hz=>hb _ (hu hz)) (fun q hq z hz=>hon _ hq _ (hu hz)) ?_ hB (fun l hl=>hG l (by omega))
 intro z hz i _
 have hd₂:hFF x g u B G 132932:=fun z hz l hl=>hc z hz l (by omega)
 rw[hd₂.test (hu hz) ((H.degree _ (hs (hu hz))).trans hcap₂),mul_eq_zero,
  map_eq_zero_iff _ embedK.injective,sub_eq_zero,marks,mem_filter]
 simp only[mem_univ,true_and,pow_ne_zero _ (hb _ (hu hz)),false_or]
end
/- IrisRulingTariff -/
section
open abk.Geometry MvPolynomial Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
open r5n
variable{g:a5j}{t u:Finset K}{h:ℕ}{s z:K}
variable{σ:Type}{x:K→σ→Ω}
variable{B U:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}
variable{P:Ideal (MvPolynomial σ Ω)}{v:σ→ℕ}{μ:K→ℚ}{b:ℚ}
theorem hFF.sxA(hg:Agreement g s t h)(hd:h≤1861)(hs:u⊆t)
  (hc:hFF x g u B G 136659)(hb:∀z∈u,eval (x z) B≠0)
  (hB:abo v 2 B)(hG:∀l≤136659,abo v (10+l*2) (G l))
  (hon:∀q∈P, ∀z∈u,eval (x z) q=0)
  (i:σ)(hi:v i≤10)(hv:∀y:K,MvPolynomial.X i-C (x y i)∉P)
  (hm:∀z∈u,0≤μ z)(hn:0≤b)(ha:dZr u x v P μ b):
  ∑z∈u,μ z≤65000*b:=by
 by_contra! hl
 let M:= ∑z∈u,μ z
 have hM:0<M:=(mul_nonneg (by norm_num) hn).trans_lt hl
 let W:Weights u x v P 262144:={
  m:=fun z=>260000/M*μ z
  pos:=fun z hz=>mul_nonneg (by positivity) (hm z hz)
  cut:=by
   intro f n hf hc t ht ho
   simp only[mul_assoc,←Finset.mul_sum]
   rw[div_mul_eq_mul_div,div_le_iff₀ hM]
   have h₀:65000*b≤M:=hl.le
   linarith only[mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) n),ha hf hc t ht ho,hM]
  }
 have hl':=hc.swR hg hd hs hb hB hG hon i hi hv W
 apply(lt_irrefl (260000:ℚ))
 apply lt_of_eq_of_lt _ hl'
 change 260000= ∑z∈u,260000/M*μ z
 rw[←Finset.mul_sum]
 exact(div_mul_cancel₀ _ hM.ne').symm
theorem hFF.swq(hg:Agreement g s t h)(hd:h≤1861)(hs:u⊆t)
  (hc:hFF x g u B G 136659)(hb:∀z∈u,eval (x z) B≠0)
  (hon:∀z∈u,x z∈zeroLocus Ω P)(hv:∀y:Ω,U-C y∉P)
  (hm:∀z∈u,0≤μ z)(hn:0≤b)
  (ha:dZr u (fun z i=>eval (x z) (inputs U B G i)) ticket
   (P.comap (aeval (R:=Ω) (inputs U B G))) μ b):
  ∑z∈u,μ z≤65000*b:=by
 refine hFF.sxA (B:=MvPolynomial.X (some none)) (G:=fun l=>MvPolynomial.X (some (rHl l)))
  hg hd hs ?_ ?_ (abo.var (w:=ticket) (some none))
  (fun l _=>(abo.var (w:=ticket) _).mono (rHj 10 2 l)) ?_
  none Dp ?_ hm hn ha
 · intro z hz l hl
   simp only[eval_X,r5q hl]
   exact hc z hz _ hl
 · intro z hz
   rw[eval_X]
   exact hb z hz
 · intro f hf z hz
   rw[←lBw (F:=inputs U B G) (x:=x z) (fun _=>rfl),←aeval_eq_eval]
   exact hon z hz _ hf
 · intro z he
   rw[Ideal.mem_comap,map_sub,aeval_X,aeval_C] at he
   exact hv _ he
end
/- IrisRulingLadder -/
section
open abk.Geometry MvPolynomial Finset baw baw.baA
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{σ:Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable{x:K→σ→Ω}{P J:Ideal (MvPolynomial σ Ω)}
variable{n h:ℕ}{B:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}{t u:Finset K}
variable{D:Submodule Ω (MvPolynomial σ Ω)}{s:K}{g:a5j}
theorem rQ6.svl(q:rQ6 P D B G)
  (hg:Agreement g s t h)(hd:h≤1861)(hs:u⊆t)
  (hc:hFF x g u B G 136659)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n):
  mass x u n J≤65000^n*mixed J (List.replicate n D):=by
 induction n generalizing J u with
 | zero=>
  rw[pow_zero,one_mul,List.replicate_zero]
  exact r5s hp hdim hi
 | succ n ih=>
  obtain⟨U,hv,hfit⟩:=q.aIu J hp hle (by omega)
  let m z:=(fAl (x z)).mass (n+1) J
  let v:=u.filter (fun z=>x z∈zeroLocus Ω J)
  have hu:v⊆u:=filter_subset _ _
  have hon:∀z∈v,x z∈zeroLocus Ω J:=fun _ hz=>(mem_filter.mp hz).2
  have he:mass x u (n+1) J= ∑z∈v,m z:=by
   symm
   refine Finset.sum_subset hu ?_
   intro z hz hn
   exact kfu (fun h=>hn (mem_filter.mpr ⟨hz,h⟩))
  have hm:∀z∈v,0≤ m z:=fun _ _=>hJd.nonneg _ hdim.le
  have hl:hEW (List.replicate n D):=hEW.replicate q.good n
  have hpos:0≤65000^n*mixed J (D :: List.replicate n D):=
   mul_nonneg (by positivity) (gdM (hl.cons q.good) (by simp[hdim]))
  have hc':hFF x g v B G 136659:=fun z hz=>hc z (hu hz)
  rw[he,List.replicate_succ,pow_succ',mul_assoc]
  refine hc'.swq hg hd (hu.trans hs) (fun z hz=>hb z (hu hz)) hon hv hm hpos ?_
  intro f k hf hf' τ _ hτ
  let a:=aeval (R:=Ω) (inputs U B G) f
  have ha:a∉J:=hf
  have ha':a^4∉J:=fun h=>ha (hp.mem_of_pow_mem 4 h)
  have hτ':∀z∈v,a^4∈afE (x z) (4*τ z):=
   fun z hz=>r5v (am2 (F:=inputs U B G) (fun _=>rfl) (hτ z hz))
  have H:=r5r hp hdim hl (List.length_replicate ..) q.good ha' (hfit hf')
   (fun J' hp' hj' hd'=>ih (u:=v) (J:=J') (hu.trans hs) hc'
    (fun z hz=>hb z (hu hz)) (hi.mono hu) hp' (hle.trans hj') hd')
   (by positivity) (fun z=>4*τ z) hτ'
  refine le_trans (le_of_eq ?_) H
  rw[Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _=>by dsimp[m];push_cast;ring
end
end ahk.Geo.baE.gip
end
noncomputable section
namespace ahk.Geo.baE
set_option backward.isDefEq.respectTransparency false
variable{κ₀:ℕ}
section
open abk.Geometry MvPolynomial Finset Flow baw
open baw.baA (mixed)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
local notation "v" => MvPolynomial.X
variable{H f:Raw}{d w n h:ℕ}{a:Fin 2→ℕ}{M:bbU}
variable{P J:Ideal R}{g:a5j}{s:K}{t Γ Λ:Finset K}{x:K→Fin 5→Ω}
theorem sjm.suB(e:sjm x g s Γ)(hg:gip.Agreement g s t h)(hs:Γ⊆t):
  Set.InjOn x ↑Γ:=by
 intro z hz y hy he
 apply gip.rTL hg hs hz hy
 rw[←e z hz,←e y hy,he]
theorem srY.swp(q:srY f P x g s Γ)(r:srI f P d w):
  gip.hFF x g Γ (bb4 (rTA f).B)
   (fun i=>bb4 ((rTA f).num i)) 136659:=by
 have he:=rTC q.static (fun z hz=>(rTE _).mpr (q.sep z hz))
 intro z hz i hi
 rw[q.mJW.static (r.speed.rT2 i) z hz,q.mJW.static r.speed.rT1 z hz]
 exact he z hz i hi
theorem srY.sr2(q:srY f P x g s Γ)(r:srI f P d w)(p:Graph P H):
  gip.hFF x g Γ (bb4 (sr3 H).B)
   (fun i=>bb4 ((sr3 H).num i)) 136659:=
 fun z hz i hi=>p.recover r.main r.akE (q.on z hz) (q.akE r z hz) i _
  (q.swp r z hz i hi)
theorem nPq.svk(q:nPq M d w a)
  (ha:∀i,0<a i∨ ∃c:Ω,v (rqv slots i)-C c∈J)
  (hp:J.IsPrime)(hn:dim J=n)
  (hg:gip.Agreement g s t h)(hh:h≤5588)(hf:κ₀=66062∨κ₀=65000∧h≤1861)(hs:Γ⊆t)(hi:Set.InjOn x ↑Γ)
  (hc:gip.hFF x g Γ (bb4 M.B) (fun i=>bb4 (M.num i)) 136659)
  (hb:∀z∈Γ,eval (x z) (bb4 M.B)≠0):
  baE.mass x Γ n J≤(κ₀:ℚ)^n*mixed J (List.replicate n (afH slots d w a 2)):=by
 have u:=(gip.Coverage.rTS q.positive (q.positive.trans q.range) ha).akA
  q.range q.rT1 (fun i _=>q.rT2 i)
 rcases hf with rfl|⟨rfl,ht⟩
 · exact u.rTM hg hh hs hc hb hi hp le_rfl hn
 exact u.svl hg ht hs hc hb hi hp le_rfl hn
end
section
open abk.Geometry MvPolynomial Finset baw baw.baA
open ProximityPrize.Benchmark abk.Protocol
open scoped Classical
local notation "v" => MvPolynomial.X
variable{P J:Ideal R}{L:List (Ideal R)}{u:Finset K}{x:K→Fin 5→Ω}
variable{g:R}{D E:System}{c:Ω}
theorem sw9(hp:Parent P false)(hD:amg D)(hs:∀z∈u,x z 3=c)
  (hz:∀z∈u,x z∈zeroLocus Ω P)
  (h:∀J:Ideal R,J.IsPrime→dim J=2→mass x u 2 J≤(κ₀:ℚ)^2*mixed J [D,D]):
  (u.card:ℚ)≤(κ₀:ℚ)^2*mixed P [S,D,D]:=by
 obtain⟨L,H⟩:=gds (n:=2) hp.prime (geO hp.dGM c) hp.size
 have hl:hEW [D,D]:=by simpa[hEW] using hD
 have hh:=rTP H hl rfl geD (sxc c)
  (fun J hj=>h J (H.has J hj).1 (H.has J hj).2.2.2) (by positivity) (sxb hs)
 rw[Nat.cast_one,one_mul] at hh
 exact(rTN hp.prime hp.size hz).trans hh
theorem sw7(hp:Parent P false)(hD:amg D)(hE:amg E)
  (hs:∀z∈u,x z 3=c)(hz:∀z∈u,x z∈zeroLocus Ω P)
  (H:Divisor P (g^2) 2 L)(hq:g^2∈D)(hg:∀z∈u,eval (x z) g=0)
  (he:∀J∈L,J.IsPrime→v 3-C c∉J)
  (h:∀J:Ideal R,J.IsPrime→dim J=1→mass x u 1 J≤(κ₀:ℚ)*mixed J [E]):
  2*(u.card:ℚ)≤(κ₀:ℚ)*mixed P [D,S,E]:=by
 have hl:hEW [E]:=by simpa[hEW] using hE
 have hh:∀J∈L,mass x u 2 J≤(κ₀:ℚ)*mixed J [S,E]:=by
  intro J hj
  obtain⟨hj',_,_,hd⟩:=H.has J hj
  obtain⟨L',H'⟩:=gds (n:=1) hj' (he J hj hj') hd
  have ht:=rTP H' hl rfl geD (sxc c)
   (fun J' hj=>h J' (H'.has J' hj).1 (H'.has J' hj).2.2.2) (by positivity) (sxb hs)
  simpa only[Nat.cast_one,one_mul] using ht
 have hτ (z:K) (hz:z∈u):g^2∈afE (x z) 2:=by
  rw[anC]
  exact Ideal.pow_mem_pow (afF.mpr (by rw[aeval_eq_eval];exact hg z hz)) _
 have hu:=rTP H (hl.cons geD) rfl hD hq hh (by positivity) hτ
 rw[Nat.cast_ofNat] at hu
 exact(mul_le_mul_of_nonneg_left (rTN hp.prime hp.size hz) (by norm_num)).trans hu
end
section
open abk.Geometry MvPolynomial Finset baw baw.baA Flow
open ProximityPrize.Benchmark abk.Protocol
open scoped Classical
local notation "v" => MvPolynomial.X
variable{P J:Ideal R}{L:List (Ideal R)}{Γ t:Finset K}{x:K→Fin 5→Ω}
variable{g:abk.a5m.a5j}{s:K}{d w a b h k l:ℕ}
variable{H f:Raw}{M:bbU}{c:Ω}{e:Fin 2→ℕ}
theorem srY.svh(q:srY f P x g s Γ)(hp:Parent P false)
  (r:srI f P d w)(p:Graph P H)
  (b₀:nPq (sr3 H) k l e)(ha:∀i,0<e i)
  (hg:gip.Agreement g s t h)(hh:h≤5588)(hf:κ₀=66062∨κ₀=65000∧h≤1861)(hs:Γ⊆t)(hx:∀z∈Γ,x z 3=c)
  (hn:∀z∈Γ,eval (x z) (bb4 (Flow.slope H))≠0):
  (Γ.card:ℚ)≤(κ₀:ℚ)^2*mixed P [S,afH slots k l e 2,afH slots k l e 2]:=by
 apply sw9 (κ₀:=κ₀) hp (fyC ..) hx q.on
 intro J hj hd
 exact b₀.svk (fun i=> .inl (ha i)) hj hd hg hh hf hs (q.mJW.suB hg hs) (q.sr2 r p) hn
theorem srY.stE(q:srY f P x g s Γ)(hp:Parent P false)
  (r:srI f P d w)(b₀:nPq (sr3 H) k l e)
  (hg:gip.Agreement g s t h)(hh:h≤5588)(hf:κ₀=66062∨κ₀=65000∧h≤1861)(hs:Γ⊆t)(hx:∀z∈Γ,x z 3=c)
  (hL:Divisor P (bb4 (Flow.slope H)^2) 2 L)
  (he:∀J∈L,J.IsPrime→v 3-C c∉J)
  (hn:∀z∈Γ,eval (x z) (bb4 (Flow.slope H))=0):
  2*(Γ.card:ℚ)≤(κ₀:ℚ)*mixed P [afH slots k l e 2,S,afH slots d w ![1,1] 2]:=by
 apply sw7 (κ₀:=κ₀) hp (fyC ..) (fyC ..) hx q.on hL b₀.square hn he
 intro J hj hd
 have ha:∀i,0<(![1,1]: Fin 2→ℕ) i:=by intro i;fin_cases i<;>decide
 have hc:=r.speed.weaken.svk (fun i=> .inl (ha i)) hj hd hg hh hf hs (q.mJW.suB hg hs)
  (q.swp r) (q.akE r)
 rw[pow_one] at hc;exact hc
def srK(κ₀:ℕ)(P:Ideal R)(d w k l:ℕ)(e:Fin 2→ℕ):=
 (κ₀:ℚ)^2*mixed P [S,afH slots k l e 2,afH slots k l e 2] +
  (κ₀:ℚ)/2*mixed P [afH slots k l e 2,S,afH slots d w ![1,1] 2]
theorem srY.ssK(q:srY f P x g s Γ)(hp:Parent P false)
  (r:srI f P d w)(p:Graph P H)
  (b₀:nPq (sr3 H) k l e)(ha:∀i,0<e i)
  (hg:gip.Agreement g s t h)(hh:h≤5588)(hf:κ₀=66062∨κ₀=65000∧h≤1861)(hs:Γ⊆t)(hx:∀z∈Γ,x z 3=c)
  (hL:Divisor P (bb4 (Flow.slope H)^2) 2 L)
  (he:∀J∈L,J.IsPrime→v 3-C c∉J):
  (Γ.card:ℚ)≤ srK κ₀ P d w k l e:=by
 let u z:=eval (x z) (bb4 (Flow.slope H))=0
 let Λ:=Γ.filter u
 let Λ':=Γ.filter fun z=> ¬u z
 have hl:Λ⊆Γ:=filter_subset _ _
 have hl':Λ'⊆Γ:=filter_subset _ _
 have h₁:=(q.weaken hl').svh hp r p b₀ ha hg hh hf (hl'.trans hs)
  (fun z hz=>hx z (hl' hz)) (fun _ hz=>(mem_filter.mp hz).2)
 have h₂:=(q.weaken hl).stE hp r b₀ hg hh hf (hl.trans hs)
  (fun z hz=>hx z (hl hz)) hL he (fun _ hz=>(mem_filter.mp hz).2)
 have hc:(Λ.card:ℚ)+Λ'.card=Γ.card:=by exact_mod_cast card_filter_add_card_filter_not u
 unfold srK
 linarith only[hc,h₁,h₂]
end
end ahk.Geo.baE
end
noncomputable section
namespace ahk.Geo
set_option backward.isDefEq.respectTransparency false
open abk.Geometry MvPolynomial Finset baw baw.baA
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{g:a5j}{w₀:K}{Γ Γ':Finset K}{h:ℕ}{P:Ideal R}{F:R}{d:ℕ}
theorem stS(hp:Parent P false)(_hd:dim (ggH P)=3)
  (q:baC P F d)(hb:1≤bbg F)(pk:gc8 g w₀ Γ h)(ht:nku h)
  (hd:bbh F<bb9)(hs:Γ'⊆Γ)(hz:On g w₀ P Γ')(bad:Finset Ω):
  ∃a:Ω,a∉bad∧ ∃Λ:Finset K,Λ⊆Γ'∧Γ'.card≤Λ.card+550802*(bbh F)^2 ∧
   ∀z∈Λ, ∃b:Ω, ![point g w₀ z 0,point g w₀ z 1,point g w₀ z 2,a,b] ∈
    MvPolynomial.zeroLocus Ω P:=by
 let H:=pxe (sxQ F)
 let ok:=fun z=>aeval (point g w₀ z) H≠0
 let Λ:=Γ'.filter ok
 let holes:Finset Ω:=Λ.biUnion fun z=>(sxO F (point g w₀ z)).roots.toFinset
 obtain⟨a,ha⟩:=Infinite.exists_notMem_finset (bad ∪ holes)
 refine⟨a,fun h=>ha (mem_union_left _ h),Λ,filter_subset ..,?_,?_⟩
 · obtain⟨hn,hw,hx⟩:=sxR q
   have hc:=nkH pk ht
    (show Γ'.filter (fun z=> ¬ok z)⊆Γ from (filter_subset ..).trans hs)
    hn hw (nkx _) (hx.trans_lt hd) (fun z h=>not_ne_iff.mp (mem_filter.mp h).2)
   have hl:(Γ'.filter fun z=> ¬ok z).card≤550802*(bbh F)^2:=by
    exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left
     (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx) _) (by norm_num))
   exact(card_filter_add_card_filter_not ok).symm.trans_le (Nat.add_le_add_left hl _)
 intro z h
 obtain⟨hu,hm⟩:=mem_filter.mp h
 refine q.st2 hp hb (hz z hu) ?_
 intro he
 have ht':=(Polynomial.mem_roots (sxP (F:=F) (ξ:=point g w₀ z) hm)).mpr he
 exact ha (mem_union_right _ (mem_biUnion.mpr ⟨z,h,Multiset.mem_toFinset.mpr ht'⟩))
end ahk.Geo
end
noncomputable section
namespace ahk.Geo.baE
set_option backward.isDefEq.respectTransparency false
section
open abk.Geometry MvPolynomial Finset baw baw.baA Flow
open ProximityPrize.Benchmark abk.Protocol abk.a5m
open scoped Classical
local notation "v" => MvPolynomial.X
variable{P:Ideal R}{F:R}{Γ t:Finset K}{g:a5j}{s:K}
variable{d w j h:ℕ}{H f:Raw}{c:Dual.Phase}
theorem swr{κ₀:ℕ}(hf:κ₀=66062∨κ₀=65000∧h≤1861)(hx₀:bbh F<bb9)(hp:Parent P false)(hd:dim (ggH P)=3)
  (q:baC P F j)(hy:1≤bbi F)(hb:1≤bbg F)
  (p:Graph P H)(l:Lift F H)(r:srI f P d w)
  (hg:Geo.gc8 g s t h)(ht:nku h)
  (hs:Γ⊆t)(hz:On g s P Γ)
  (he:∀z∈Γ,aeval (point g s z) (pderiv 2 (bb4 f))≠0):
  (Γ.card:ℚ)≤ srK κ₀ P d w (bbh F) (bbi F) (lLg F)+550802*(bbh F:ℚ)^2:=by
 have hn:bb4 (Flow.slope H)^2∉P:=fun h=>p.akE (hp.prime.mem_of_pow_mem 2 h)
 obtain⟨L,hL⟩:=gds (n:=2) hp.prime hn hp.size
 obtain⟨bad,hbad⟩:=ssB L
 obtain⟨a,ha,Λ,hl,hc,hx⟩:=stS hp hd q hb hg ht hx₀ hs hz bad
 choose! b hb' using hx
 let x (z:K):= ![point g s z 0,point g s z 1,point g s z 2,a,b z]
 have hq:srY f P x g s Λ:=by
  refine⟨?_,hb',fun z hm=>hz z (hl hm) _ r.main,fun z hm=>he z (hl hm)⟩
  intro z hm
  ext i
  fin_cases i<;>rfl
 have hu:∀i,0<lLg F i:=by
  intro i
  fin_cases i
  · exact Nat.succ_pos _
  exact hb
 have hl':=hq.ssK hp r p (suu q l hy) hu hg ht.high hf (hl.trans hs)
  (c:=a) (fun _ _=>rfl) hL (hbad a ha)
 refine le_trans ?_ (add_le_add hl' (le_refl _))
 exact_mod_cast hc
end
section
open abk.Geometry baw baw.baA Flow ahk.Dual
open ahk.Height ahk.Plane ahk.gc6
open scoped Classical
variable{P:Ideal R}{i j d:ℕ}{F:R}{f:lI2}{axis:Bool}
variable{g u:ℚ}
open ahk.Certificate.a9e.a9c
def sud(k:ℕ)(g u:ℚ):=
 let z:=u/(4*hDi.B)
 10000000*z*(k*g^2+4368*z^2+358*(g*z))
def srH(κ₀ k:ℕ):=(κ₀=66062∧k=218732)∨(κ₀=65000∧k=215494)
variable{κ₀ k:ℕ}
theorem ssI(t:srH κ₀ k)(hg:0≤g)(hu:1/2≤u):
  (κ₀:ℚ)^2*(4*(3/4*u*(g/a θ)^2)) +
  (κ₀:ℚ)/2*(8*g*u^2*(1/(θ*c θ)+1/(2*a θ*c θ))+4*g^2/θ) +
  66063/4*(16*u^3/V^2)≤ sud k g u:=by
 have hi:=(show(0:ℚ)≤1/2 by norm_num).trans hu
 have h₁:=mul_le_mul_of_nonneg_right hu (sq_nonneg g)
 have h₂:=mul_nonneg hi (sq_nonneg (u-g))
 have h₃:=mul_nonneg hi (sq_nonneg g)
 have h₄:=pow_nonneg hi 3
 rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
  norm_num[sud,hDi.B,a,c,V,θ] <;>
  linarith only[h₁,h₂,h₃,h₄,sq_nonneg g]
theorem sut(t:srH κ₀ k)(hp:Parent P axis)(hv:dim (ggH P)=3)
  (p:baC P F d)(q:m7k P f i j)(hb:1≤bbg F)(hw:1≤depth f):
  srK κ₀ P (2*extent f) (2*depth f) (bbh F) (bbi F) (lLg F) +
   66063/4*mixed (psN P) [d3a (extent f) (depth f),d3a (extent f) (depth f)] ≤
   sud k (a7k P) (hDJ P):=by
 have h₀:=sv2 hp hv p
 have hu:1/2≤hDJ P:=by
  have hl:(1:ℚ)≤bbg F:=by exact_mod_cast hb
  norm_num[a,θ] at h₀
  linarith only[hl,h₀]
 have hi:0<hDJ P:=lt_of_lt_of_le (by norm_num) hu
 have hg:0≤a7k P:=((Nat.cast_nonneg _).trans
  (Dual.slope.gdq (Nat.cast_le.mpr p.xy))).trans (p.hJt hp.size)
 have hD:=diagonal hp hv p
 have hC:=swG hp hv p q hi
 have hS:=ss6 q hi hw
 unfold srK extent
 unfold extent at hC
 exact(add_le_add (add_le_add (mul_le_mul_of_nonneg_left
  ((div_le_iff₀' (show(0:ℚ)<4 by norm_num)).mp hD) (by positivity))
  (mul_le_mul_of_nonneg_left hC (by positivity)))
  (mul_le_mul_of_nonneg_left hS (by positivity))).trans (ssI t hg hu)
end
section
open abk.Geometry MvPolynomial Finset baw baw.baA Flow ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m
open scoped Classical
variable{P:Ideal R}{F:R}{Γ t:Finset K}{g:a5j}{s:K}
variable{d w j h:ℕ}{H:Raw}{c:Phase}
theorem suh{κ₀ k:ℕ}(t₀:srH κ₀ k)(hf:κ₀=66062∨κ₀=65000∧h≤1861)(hx₀:bbh F<bb9)(hp:Parent P false)(hd:dim (ggH P)=3)
  (q:baC P F j)(hy:1≤bbi F)(hb:1≤bbg F)
  (p:Graph P H)(l:Lift F H)(hi:0<hDJ P)(hl:hDJ P≤19000)
  (hg:Geo.gc8 g s t h)(ht:nku h)
  (hs:Γ⊆t)(hz:On g s P Γ):
  (Γ.card:ℚ)≤ sud k (a7k P) (hDJ P) +
   (Flow.m7n (a7k P)+(hDJ P/gc6.c θ)^2):=by
 obtain⟨f,i,k,A,r,he⟩:=suk hp p
 have hx:=m7u r q hb
 have hw:=pxb hx
 have hc:=sxk r hi hl
 have hu:=(sxl r hx hc).1
 have ha:=sxn r he hw hu
 let test z:=aeval (point g s z) (pderiv 2 (bb4 A))=0
 let U:=Γ.filter test
 let V:=Γ.filter (fun z=> ¬test z)
 have hU:U⊆Γ:=filter_subset _ _
 have hV:V⊆Γ:=filter_subset _ _
 have hn:∀z∈U,jets g s z∈zeroLocus Ω (psN P):=by
  intro z h m hm
  rw[←pxm]
  exact hz z (hU h) _ hm
 have h₁:=gip.pxx (J:=psN P) hw (show depth f≤extent f from le_max_right ..) he (pxA he)
  (hp.prime.comap pxe) (show dim (psN P)=2 from hp.jets)
  r.equation hu hc hg ht.high (hU.trans hs) hn (fun _ h=>(mem_filter.mp h).2)
 have h₂:=swr hf hx₀ hp hd q hy hb p l ha hg ht (hV.trans hs)
  (fun _ h=>hz _ (hV h)) (fun _ h=>(mem_filter.mp h).2)
 have h₃:=sut t₀ hp hd q r hb hw
 have h₄:=pow_le_pow_left₀ (Nat.cast_nonneg _) (m7t r hi) 2
 have h₅:=pow_le_pow_left₀ (Nat.cast_nonneg _) (sv3 hp.size q).1 2
 have h₆:(Γ.card:ℚ)=U.card+(V.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not test).symm
 rw[Flow.m7n]
 linarith only[h₁,h₂,h₃,h₄,h₅,h₆,sq_nonneg (bbh F:ℚ)]
end
end ahk.Geo.baE
end
noncomputable section
namespace ahk.Geo.Pin
set_option backward.isDefEq.respectTransparency false
section
open abk.Geometry MvPolynomial Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open scoped Classical
variable{x:Fin 5→Ω}{a:Fin 5→dVZ}{H:Raw}{M:bbU}
variable{y:Polynomial L}{i:ℕ}{g:a5j}{s z:K}
local notation "ι" => algebraMap (Polynomial L) dVZ
local notation "j" => algebraMap dVZ Ω
section
theorem rTX(hx:x 0=j (ι y))(hr:M.Regular)
  (hs:∀f,read x f=0→ read x (M.aNz f)=0)(hi:i≤136659):
  read x (M.num i)=read x M.B^i*j (ι (Polynomial.hasseDeriv i y)):=by
 induction i with
 | zero=>rw[bbU.num,shT,hx,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
 | succ i ih=>
  have hv:=ih (by omega)
  have he:=hs (M.num i-M.B^i*C (ι (Polynomial.hasseDeriv i y)))
   (by rw[map_sub,map_mul,map_pow,shQ,hv,sub_self])
  rw[M.sxY,M.sxW,M.sxX,show M.aNz M.B=_ from hr,
   sxV,bbU.rRq,map_sub,sub_eq_zero] at he
  rw[bbU.num,map_mul,shQ,map_sub,he]
  simp only[map_mul,map_add,map_pow,shQ,hv]
  have hv':j (↑(i+1:ℕ):dVZ)≠0:=fun h=>bbU.rT0 hi ((j).injective (h.trans (map_zero _).symm))
  apply mul_left_cancel₀ hv'
  rw[←mul_assoc,←map_mul,mul_inv_cancel₀ (bbU.rT0 hi),map_one,one_mul]
  cases i with
  | zero=>simp
  | succ i=>
   simp only[Nat.add_sub_cancel,Nat.cast_succ,pow_succ,map_add,map_one,map_natCast]
   ring
end
section
theorem suZ{u:dVZ}{b:Ω}{P:Ideal R}
  (p:Graph P H)(hu:dX u=0)
  (hz:afd g s z u b∈zeroLocus Ω P)
  (ht:read (afd g s z u b) (pderiv 4 H)≠0)(hi:i≤136659):
  eval (afd g s z u b) (bb4 ((sr3 H).num i)) =
   eval (afd g s z u b) (bb4 (sr3 H).B)^i *
   gip.embed (Polynomial.hasseDeriv i (g z)):=by
 have hh (A:Raw) (h:bb4 A∈P):read (afd g s z u b) A=0:=
  by rw[read,RingHom.comp_apply,←aeval_eq_eval];exact hz _ h
 have hs:=(suY hu g s z b).aAn p.free (hh _ p.main) (hh _ p.law) ht
 have hr:=rTX (x:=afd g s z u b) (y:=a7X (g z)) rfl (sr4 p.free) hs hi
 rw[a7X,Polynomial.hasseDeriv_map] at hr
 exact hr
end
end
section
open abk.Geometry MvPolynomial Flow baE Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open scoped Classical
variable{P:Ideal R}{Γ t:Finset K}{F:R}{i h:ℕ}{g:a5j}{s:K}{c:Dual.Phase}
local notation "ι" => algebraMap (Polynomial L) dVZ
local notation "j" => algebraMap dVZ Ω
theorem sv0(hp:Parent P false)(q:baC P F i)
  (hx:bbh F<bb9)(hb:1≤bbg F)(hg:Geo.gc8 g s t h)
  (ht:nku h)(hs:Γ⊆t)(hz:On g s P Γ)(bad:Finset Ω):
  ∃u:dVZ,dX u=0∧j u∉bad∧ ∃Λ:Finset K,Λ⊆Γ ∧
   Γ.card≤Λ.card+550802*(bbh F)^2 ∧
   ∀z∈Λ, ∃b:Ω,afd g s z u b∈zeroLocus Ω P:=by
 let ok:K→ Prop:=fun z=>aeval (point g s z) (pxe (sxQ F))≠0
 let Λ:=Γ.filter ok
 let holes:=Λ.biUnion fun z=>(sxO F (point g s z)).roots.toFinset
 obtain⟨u,hu,ha⟩:=constants (bad ∪ holes)
 refine⟨u,hu,fun h=>ha (mem_union_left _ h),Λ,filter_subset ..,?_,?_⟩
 · obtain⟨hn,hw,hx'⟩:=sxR q
   have hc:=nkH hg ht
    (show Γ.filter (fun z=> ¬ok z)⊆t from (filter_subset ..).trans hs)
    hn hw (nkx _) (hx'.trans_lt hx) (fun z h=>not_ne_iff.mp (mem_filter.mp h).2)
   have hl:(Γ.filter fun z=> ¬ok z).card≤550802*(bbh F)^2:=by
    exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left
     (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx') _) (by norm_num))
   exact(card_filter_add_card_filter_not ok).symm.trans_le (Nat.add_le_add_left hl _)
 intro z h
 obtain⟨h',hm⟩:=mem_filter.mp h
 simp only[su1]
 refine q.st2 hp hb (hz z h') ?_
 intro he
 have ht':=(Polynomial.mem_roots (sxP (F:=F) (ξ:=point g s z) hm)).mpr he
 exact ha (mem_union_right _ (mem_biUnion.mpr ⟨z,h,Multiset.mem_toFinset.mpr ht'⟩))
end
section
open abk.Geometry MvPolynomial Flow baE Finset baw baw.baA
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{P:Ideal R}{Γ t:Finset K}{F:R}{i h:ℕ}{x:K→Fin 5→Ω}
variable{g:a5j}{s:K}{c:Dual.Phase}{D:System}{M:ℚ}
local notation "B₁" => frame 1 1
section
theorem ssU(hp:P.IsPrime)(hd:dim P=1)(hD:amg D)(ha:ifa D)
  (hg:Geo.gc8 g s t h)(ht:nku h)(hs:Γ⊆t)
  (hx:sjm x g s Γ)(hz:∀z∈Γ,x z∈zeroLocus Ω P)
  (hm:mixed P [B₁]≤M)(hM:M<bb9):
  (Γ.card:ℚ)≤(550802*M)*mixed P [B₁]+mixed P [D]:=by
 have h₀:=svK hp hd hD ha
 have h₁:=gdM (gdW (gdo 1 1)) hd.le
 by_cases hu:gdy P 0
 · obtain⟨f,hf,he,hl⟩:=svU hp hd (Or.inl hu)
   have h₂:bbh (st3 f)<bb9:=Nat.cast_lt (α:=ℚ) |>.mp (hl.trans_lt (hm.trans_lt hM))
   have hh:=nkH hg ht hs hf (svV f 2 le_rfl)
    ⟨svV f 3 Dp,svV f 4 Dp⟩ h₂ (fun z h=>by
     rw[svW hx h];exact hz z h _ he)
   apply hh.trans
   rw[mul_assoc 550802 M,sq]
   exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
    (mul_le_mul (hl.trans hm) hl (Nat.cast_nonneg _) (h₁.trans hm)) (by norm_num))
    ((by norm_num:(0:ℚ)≤1).trans h₀)
 obtain⟨a,hv⟩:=not_forall_not.mp hu
 have he (z) (h:z∈Γ):point g s z 0=a:=by
  have hh:=hz z h _ hv
  rw[map_sub,aeval_X,aeval_C,sub_eq_zero,Algebra.algebraMap_self_apply] at hh
  exact(show x z 0=point g s z 0 from congrFun (hx z h) 0).symm.trans hh
 obtain⟨r,B,V,Y₀,b,q,_⟩:=hg
 have hc:Γ.card≤1:=Finset.card_le_one.mpr fun z h y hy=>
  q.inj (hs h) (hs hy) (gip.embed_injective ((he z h).trans (he y hy).symm))
 exact(show(Γ.card:ℚ)≤1 by exact_mod_cast hc).trans
  (le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (by norm_num) (h₁.trans hm)) h₁) h₀)
end
section
variable{L:List (Ideal R)}{A:System}{u:Ω}
section
theorem stH(hp:Parent P false)(hF:F∉P)(hL:Divisor P F 2 L)
  (hA:amg A)(hf:F∈A)(hD:amg D)(ha:ifa D)(hM:M<bb9)
  (hm:mixed P [A,S,B₁]≤M)
  (hk:∀J∈L,J.IsPrime→MvPolynomial.X 3-C u∉J)
  (hg:Geo.gc8 g s t h)(ht:nku h)(hs:Γ⊆t)
  (hx:sjm x g s Γ)(hz:∀z∈Γ,x z∈zeroLocus Ω P)
  (hu:∀z∈Γ,x z 3=u)(he:∀z∈Γ,aeval (x z) F=0):
  (Γ.card:ℚ)≤550802*M^2+mixed P [A,S,D]:=by
 have hl:=(gdW (gdo 1 1)).cons geD
 have hr:=(gdW hD).cons geD
 have hn:=(gdM (hl.cons hA) hp.size.le).trans hm
 have hb:0≤550802*M:=mul_nonneg (by norm_num) hn
 refine le_trans ?_ (add_le_add (show 550802*M*mixed P [A,S,B₁]≤550802*M^2 by
  rw[sq,←mul_assoc];exact mul_le_mul_of_nonneg_left hm hb) (le_refl _))
 apply sw8 hp.prime hp.size hF hL hA hf hl rfl hr rfl hb hm hz he
 intro J hj hJ hd hm' Λ hs' hz'
 obtain⟨K',hk'⟩:=gds (n:=1) hJ (hk J hj hJ) hd
 have hv (z) (h:z∈Λ):aeval (x z) (MvPolynomial.X 3-C u)=0:=by
  rw[map_sub,aeval_X,aeval_C,Algebra.algebraMap_self_apply,hu z (hs' h),sub_self]
 apply sw8 hJ hd (hk J hj hJ) hk' geD (sxc u)
  (gdW (gdo 1 1)) rfl (gdW hD) rfl hb hm' hz' hv
 intro W _ hw hd' hh Λ' hΛ' he'
 exact ssU hw hd' hD ha hg ht (hΛ'.trans (hs'.trans hs))
  (fun _ h=>hx _ (hs' (hΛ' h))) he' hh hM
end
section
variable{d:ℕ}{H:Raw}
variable{r:dVZ}{b:K→Ω}{Q:R}
local notation "j" => algebraMap dVZ Ω
section
theorem svi(hp:Parent P false)(q:baC P F d)(v:bay P F H)
  (hy:0<bbi F)(hb:0<bbg F)(hr:dX r=0)
  (hg:Geo.gc8 g s t h)(ht:nku h)(hs:Γ⊆t)
  (hz:∀z∈Γ,afd g s z r (b z)∈zeroLocus Ω P)
  (h₀:∀z∈Γ,read (afd g s z r (b z)) (pderiv 4 H)≠0)
  (h₁:∀z∈Γ,read (afd g s z r (b z)) (Flow.slope H)≠0):
  (Γ.card:ℚ)≤66062^2*mixed P [S,screen F,screen F]:=by
 have ha (i:Fin 2):0<lLg F i:=by
  fin_cases i
  · exact Nat.succ_pos _
  exact hb
 apply sw9 (κ₀:=66062) hp (swT F) (c:=j r) (fun _ _=>rfl) hz
 intro J hJ hd
 exact(suu q v.lift hy).svk (κ₀:=66062) (fun i=> .inl (ha i)) hJ hd hg ht.high (Or.inl rfl) hs
  ((mJW g s r b Γ).suB hg hs) (fun z h i hi=>suZ v.graph hr (hz z h) (h₀ z h) hi) h₁
theorem stG(hp:Parent P false)(hv:dim (ggH P)=3)
  (q:baC P F d)(v:bay P F H)(hy:0<bbi F)(hb:0<bbg F)
  (hM:2*bbh F*(bbg F:ℚ)<bb9)
  (hQ:Q∉P)(hL:Divisor P Q 2 L)(hf:Q∈sxB F)
  (hk:∀J∈L,J.IsPrime→MvPolynomial.X 3-C (j r)∉J)
  (hg:Geo.gc8 g s t h)(ht:nku h)(hs:Γ⊆t)
  (hz:∀z∈Γ,afd g s z r (b z)∈zeroLocus Ω P)
  (he:∀z∈Γ,aeval (afd g s z r (b z)) Q=0):
  (Γ.card:ℚ)≤550802*(2*bbh F*(bbg F:ℚ))^2+mixed P [S,screen F,screen F]:=by
 have hD:=swT F
 apply(stH hp hQ hL (shh F) hf hD (swS q hy hb) hM
  (rHn hp hv q (suq hp q v hy)).le hk hg ht hs (mJW g s r b Γ) hz
  (fun _ _=>rfl) he).trans
 rw[sxL hp.size geD hD hD]
 exact add_le_add le_rfl (hJu ((gdW hD).cons geD) hp.size.le (shh F) hD (nmp q))
end
section
def svZ(F:R)(P:Ideal R):=
 (66062^2+2)*mixed P [S,screen F,screen F]+2*550802*(2*bbh F*(bbg F:ℚ))^2
theorem sxa(hp:Parent P false)(hv:dim (ggH P)=3)
  (q:baC P F d)(v:bay P F H)(hy:0<bbi F)(hb:0<bbg F)
  (hM:2*bbh F*(bbg F:ℚ)<bb9)
  (hg:Geo.gc8 g s t h)(ht:nku h)(hs:Γ⊆t)(hz:On g s P Γ):
  (Γ.card:ℚ)≤ svZ F P+550802*(bbh F:ℚ)^2:=by
 have hx:=hy.trans_le q.xy
 have h':2*bbh F*bbg F<bb9:=by exact_mod_cast hM
 have hl:=(Nat.le_mul_of_pos_left (bbg F) (show 0<2*bbh F by omega)).trans_lt h'
 have hl':=(Nat.le_mul_of_pos_right _ hb).trans_lt h'
 have hQ:=swe q v hb hl
 obtain⟨L₁,hL₁⟩:=gds (n:=2) hp.prime hQ hp.size
 obtain⟨L₂,hL₂⟩:=gds (n:=2) hp.prime v.graph.akE hp.size
 obtain⟨bad,hbad⟩:=ssB (L₁++L₂)
 obtain⟨u,hu,hu',Λ,hl₀,hc,hζ⟩:=sv0 hp q (by omega) hb hg ht hs hz bad
 choose! b hb' using hζ
 let p z:=read (afd g s z u (b z)) (pderiv 4 H)=0
 let e z:=read (afd g s z u (b z)) (Flow.slope H)=0
 let Λ':=Λ.filter fun z=> ¬p z
 let E₁:=Λ.filter p
 let E₂:=Λ'.filter e
 let U:=Λ'.filter fun z=> ¬e z
 have ha:E₁⊆Λ:=filter_subset _ _
 have hk:Λ'⊆Λ:=filter_subset _ _
 have ha':E₂⊆Λ':=filter_subset _ _
 have he:U⊆Λ':=filter_subset _ _
 have hs':=hl₀.trans hs
 have hh₁:=stG hp hv q v hy hb hM hQ hL₁ (sxE q v.lift 4)
  (fun J hj=>hbad (j u) hu' J (List.mem_append_left L₂ hj))
  hg ht (ha.trans hs') (b:=b) (fun z h=>hb' z (ha h)) (by
   intro z h;rw[aeval_eq_eval];exact(mem_filter.mp h).2)
 have hh₂:=stG hp hv q v hy hb hM v.graph.akE hL₂ (sxF q v.lift)
  (fun J hj=>hbad (j u) hu' J (List.mem_append_right L₁ hj))
  hg ht (ha'.trans (hk.trans hs')) (b:=b) (fun z h=>hb' z (hk (ha' h))) (by
   intro z h;rw[aeval_eq_eval];exact(mem_filter.mp h).2)
 have hm:=svi hp q v hy hb hu hg ht (he.trans (hk.trans hs')) (b:=b)
  (fun z h=>hb' z (hk (he h))) (fun _ h=>(mem_filter.mp (he h)).2) (fun _ h=>(mem_filter.mp h).2)
 have h₁:(Λ.card:ℚ)=E₁.card+(Λ'.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not p).symm
 have h₂:(Λ'.card:ℚ)=E₂.card+(U.card:ℚ):=by
  exact_mod_cast (card_filter_add_card_filter_not e).symm
 have h₃:(Γ.card:ℚ)≤Λ.card+550802*(bbh F:ℚ)^2:=by exact_mod_cast hc
 unfold svZ
 linarith only[h₁,h₂,h₃,hh₁,hh₂,hm]
end
end
end
end
end ahk.Geo.Pin
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
/- IrisPinClear -/
section
namespace ahk.Geo.Pin
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
variable{axis:Bool}
theorem sv1(hp:Parent P false)(hv:dim (ggH P)=3)
  (q:baC P F d)(v:bay P F H)
  (hy:bbi F=1)(hx:bbh F≤5)(hb:(bbg F:ℚ)≤15907):
  svZ F P≤4400000000000*hDJ P:=by
 have hG:=srR hp q v hy hx
 have h₁:=sv2 hp hv q
  -- Here the graph has degree one. Keep the exact second depth in
  -- the diagonal identity to preserve its linear dependence on depthM.
 have hn:geF P=1:=by rw[ggv q,suq hp q v hy.ge,hy];norm_num
 have hm:geE P≤71/10:=by
  have he:=ggy hp.size
  rw[hn] at he
  norm_num[Plane.fee,θ] at he
  linarith only[he,hG]
 have ht:(bbh F:ℚ)≤5:=by exact_mod_cast hx
 have h₂:=svS hp q.xy (lLg F)
 rw[hy,hn,show lLg F 1=bbg F from rfl] at h₂
 have hi:=ssw hp
 have hX:=ssy hp.size
 have hY:=ssz hp.size
 have hbX:=ssx hp hv q
 have hw:=mul_le_mul_of_nonneg_right ht hX
 have hmB:=mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℚ) (bbg F))
 have hxB:=mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℚ) (bbg F))
 have h₃:(2*bbh F*(bbg F:ℚ))^2≤100*(15907*bbg F):=by
  have hu:2*bbh F*(bbg F:ℚ)≤10*bbg F:=by
   apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
   exact_mod_cast (show 2*bbh F≤10 by omega)
  linarith only[pow_le_pow_left₀ (by positivity) hu 2,
   mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (bbg F))]
 unfold svZ screen
 rw[hy]
 norm_num[Plane.a,gc6.c,θ] at h₁ h₂ hi
 linarith only[h₁,h₂,h₃,hi,hX,hY,hbX,hw,hmB,hxB]
end ahk.Geo.Pin
end
namespace ahk.Geo.baE.gip
section
open abk.Geometry MvPolynomial Finset baw baw.baA
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
section
variable{σ:Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable{x:K→σ→Ω}{P J:Ideal (MvPolynomial σ Ω)}
variable{n h:ℕ}{B:MvPolynomial σ Ω}{G:ℕ→MvPolynomial σ Ω}{t u:Finset K}
variable{D:Submodule Ω (MvPolynomial σ Ω)}{s:K}{g:a5j}
theorem rQ6.sxS(q:rQ6 P D B G)
  (hg:Agreement g s t h)(hd:h≤1861)(hs:u⊆t)
  (hc:hFF x g u B G 136659)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n)
  (hon:∀z∈u,x z∈zeroLocus Ω J):
  (u.card:ℚ)≤65000^n*mixed J (List.replicate n D):=by
 refine le_trans ?_ (q.svl hg hd hs hc hb hi hp hle hdim)
 calc
  (u.card:ℚ)= ∑_z∈u,(1:ℚ):=by simp
  _≤ mass x u n J:=Finset.sum_le_sum (fun z hz=>r5u hp hdim (hon z hz))
end
section
variable{σ ι:Type} [Fintype σ][Fintype ι]
local notation "A" => MvPolynomial σ Ω
variable{P J:Ideal (MvPolynomial σ Ω)}{B U:MvPolynomial σ Ω}
variable{G:ℕ→MvPolynomial σ Ω}{d w n h:ℕ}
variable{a:ι→ℕ}{E:(Fin 3 ⊕ ι) ≃ σ}
variable{x:K→σ→Ω}{t u:Finset K}{s:K}{g:a5j}
theorem Coverage.sv9(q:Coverage P E d w a)(hw:w≤d)
  (hB:B∈afH E d w a 1)(hG:∀l≤136659,G l∈afH E d w a (5+l))
  (hg:Agreement g s t h)(hd:h≤1861)(hs:u⊆t)
  (hc:hFF x g u B G 136659)(hb:∀z∈u,eval (x z) B≠0)
  (hi:Set.InjOn x ↑u)(hp:J.IsPrime)(hle:P≤J)(hdim:dim J=n)
  (hon:∀z∈u,x z∈zeroLocus Ω J):
  (u.card:ℚ)≤65000^n*mixed J (List.replicate n (afH E d w a 2)):=
 (q.akA hw hB hG).sxS hg hd hs hc hb hi hp hle hdim hon
end
end
section
open abk.Geometry MvPolynomial Finset Flow baw
open baw.baA (mixed)
open baw.avW (fzd)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
local notation "v" => MvPolynomial.X
variable{H:Raw}{d w n h:ℕ}{M:bbU}
variable{J:Ideal lI2}{g:a5j}{s:K}{t Γ:Finset K}{F:R}
theorem suN(q:nPq M d w ![0,0])(hp:J.IsPrime)(hn:dim J=n)
  (hg:Agreement g s t h)(hh:h≤1861)(hs:Γ⊆t)
  (hon:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hc:hFF (point g s) g Γ (bb4 M.B) (fun i=>bb4 (M.num i)) 136659)
  (hb:∀z∈Γ,eval (point g s z) (bb4 M.B)≠0):
  (Γ.card:ℚ)≤65000^n*mixed J (List.replicate n (afH fzd d w (fun _=>0) 2)):=by
 obtain⟨A,hA,ha⟩:=rTW q.rT1
 choose G hG hg' using fun i=>rTW (q.rT2 i)
 have he:Coverage J fzd d w (fun _=>0):=
  Coverage.rTS q.positive (q.positive.trans q.range) (fun i=>Fin.elim0 i)
 refine he.sv9 q.range hA (fun i _=>hG i) hg hh hs ?_ ?_
  (rTL hg hs) hp le_rfl hn hon
 · intro z hz i hi
   rw[rTK,rTK,hg',ha];exact hc z hz i hi
 intro z hz
 rw[rTK,ha];exact hb z hz
theorem sxm(hw:1≤w)(hd:w≤d)
  (hF:bb4 H∈ba8 slots Ω d w ![0,0])(hp:J.IsPrime)(hn:dim J=n)
  (hg:Agreement g s t h)(hh:h≤1861)(hs:Γ⊆t)
  (hon:∀z∈Γ,jets g s z∈zeroLocus Ω J)
  (hz:∀z∈Γ,aeval (point g s z) (bb4 H)=0)
  (hb:∀z∈Γ,aeval (point g s z) (pderiv 2 (bb4 H))≠0):
  (Γ.card:ℚ)≤65000^n *
   mixed J (List.replicate n (afH fzd (2*d) (2*w) (fun _=>0) 2)):=by
 have he:∀z∈Γ,eval (point g s z) (bb4 (rTA H).B)≠0:=
  fun z hz=>(rTE _).mpr (hb z hz)
 have hq:=rTF (qse.mpr hF) hw hd
 have h₂:(fun i=>2*(![0,0]:Fin 2→ℕ) i)= ![0,0]:=by
  ext i;fin_cases i<;>simp
 rw[h₂] at hq
 exact suN hq hp hn hg hh hs hon (rTC hz he) he
end
end ahk.Geo.baE.gip
section
namespace ahk.Geo.baE
open abk.Geometry MvPolynomial Finset baw baw.baA Flow ahk.Dual
open baw.avW (fzd)
open ProximityPrize.Benchmark abk.Protocol abk.a5m
open scoped Classical
variable{H:Raw}{f:lI2}{g:a5j}{s:K}{t Γ:Finset K}
variable{J:Ideal lI2}{d w h:ℕ}
variable{c:Phase}{P:Ideal R}{i j:ℕ}
namespace gip
variable{κ₀:ℕ}
def sxi(κ₀:ℕ):ℚ:=(4*(2*(κ₀:ℚ))^2+400520)/Dual.V^2
theorem suR(hκ:κ₀=66062∨κ₀=65000){b x y u v:ℚ}
  (hb:1≤b)(he:gc6.c θ*b≤x)
  (hk:y≤16*x^3/Dual.V^2)
  (hi:u≤66063/4*y+b^2)(hj:v≤(κ₀:ℚ)^2*y):
  u+v≤ sxi κ₀*x^3:=by
 have hh:=pow_le_pow_left₀ (mul_nonneg (gc6.hGw Dual.slope).le
  (zero_le_one.trans hb)) he 3
 have hx:b^2≤b^3:=by nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg b)]
 rcases hκ with rfl|rfl<;>norm_num[sxi,gc6.c,θ,Dual.V] at hh hk hi hj ⊢ <;>
  linarith only[hi,hj,hk,hh,hx,sq_nonneg b]
theorem svY(hκ:κ₀=66062∨κ₀=65000∧h≤1861)(he:bb4 H=pxe f)
  (hp:J.IsPrime)(hd:dim J=2)(hq:J=Ideal.span {f})
  (hw:0<degreeOf 2 f)(hl:owe slots (pxe f)≤247000)
  (pk:Agreement g s t h)(hh:h≤5588)(hs:Γ⊆t)
  (hz:∀z∈Γ,aeval (point g s z) (pxe f)=0):
  (Γ.card:ℚ)≤ sxi κ₀*owe slots (pxe f)^3:=by
 let test z:=aeval (point g s z) (pderiv 2 (bb4 H))=0
 let U:=Γ.filter test
 let W:=Γ.filter fun z=> ¬test z
 have hU:U⊆Γ:=filter_subset _ _
 have hW:W⊆Γ:=filter_subset _ _
 have hon (z:K) (hm:z∈Γ):jets g s z∈zeroLocus Ω J:=by
  intro p h
  rw[hq,Ideal.mem_span_singleton] at h
  obtain⟨r,rfl⟩:=h
  rw[map_mul,←pxm,hz z hm,zero_mul]
 have hw':=pxb hw
 have he':depth f≤extent f:=le_max_right ..
 have hc:=pxD hl
 have hn:=pxl hw hc
 have hl₀:=pxx hw' he' he (pxA he) hp hd hq (hq.symm ▸ hn) hc
  pk hh (hU.trans hs) (fun z h=>hon z (hU h)) (fun z h=>(mem_filter.mp h).2)
 have hl₁:(W.card:ℚ)≤(κ₀:ℚ)^2*mixed J [d3a (extent f) (depth f),d3a (extent f) (depth f)]:=by
  rcases hκ with rfl|⟨rfl,hr⟩
  · exact rTZ hw' he' (qse.mp (pxA he)) hp hd pk hh (hW.trans hs)
     (fun z h=>hon z (hW h)) (fun z h=>by rw[he,hz z (hW h)])
     (fun z h=>(mem_filter.mp h).2)
  exact sxm hw' he' (qse.mp (pxA he)) hp hd pk hr (hW.trans hs)
    (fun z h=>hon z (hW h)) (fun z h=>by rw[he,hz z (hW h)])
    (fun z h=>(mem_filter.mp h).2)
 have hk:=pxi hw
 rw[←hq] at hk
 have hb:(1:ℚ)≤f.totalDegree:=by
  exact_mod_cast (show 1≤f.totalDegree from hw.trans_le (degreeOf_le_totalDegree ..))
 refine le_trans (le_of_eq ?_) (suR (hκ.imp_right And.left) hb (pxF f) hk hl₀ hl₁)
 exact_mod_cast (card_filter_add_card_filter_not test).symm
theorem suS(hκ:κ₀=66062∨κ₀=65000∧h≤1861)(hp:Parent P false)(q:m7k P f i j)(he:bb4 H=pxe f)
  (hw:0<degreeOf 2 f)(hl:owe slots (pxe f)≤247000)
  (pk:Agreement g s t h)(hh:h≤5588)(hs:Γ⊆t)
  (hz:On g s P Γ):
  (Γ.card:ℚ)≤ sxi κ₀*owe slots (pxe f)^3:=
 svY hκ he (hp.prime.comap pxe) (show dim (psN P)=2 from hp.jets)
  q.equation hw hl pk hh hs (fun z h=>hz z h _ q.mem)
end gip
end ahk.Geo.baE
end
end
end
/- IrisLinkSleep -/
section
namespace ahk.Dual
open gc6 Plane aae
open ahk.Geo.baE.gip
open ahk.Certificate.a9e.a9c
def Entry.swv(z:Entry):=4*hDi.A*(z.J-z.G/2)
structure srU(z:Entry):Prop where
 degree:0≤z.G
 afs:0≤z.N
 sww:z.G/2≤z.J
theorem srU.srX{z:Entry}(h:srU z):0≤z.swv:=
 mul_nonneg (by norm_num[hDi.A]) (sub_nonneg.mpr h.sww)
variable{κ₀ t:ℕ}
def srZ(κ₀ t:ℕ):Prop:=κ₀=66062∧t=150308∨κ₀=65000∧t=149729
def srM(κ₀:ℕ)(P:Phase)(z:Entry):Prop:=
 ∃M:ℚ,0≤M∧z.N*scale≤(p+1)*z.swv*z.G/c θ+M ∧
  M^4*a5d (P.L₂*z.G)^3 ≤
   sxi κ₀*((p+1)*z.G^2*z.swv/a θ)^3
variable{P:Phase}{z:Entry}{g h x y:ℚ}
theorem sti(hg:0≤g)(hh:0≤h):
  (p+1)*(4*hDi.A*h)*g/c θ≤val 560653*g*h*scale:=by
 have h₀:(p+1)*(4*hDi.A)/c θ≤val 560653*scale:=by
  norm_num[p,hDi.A,c,θ,val,unit,Certificate.rat,scale]
 simp only[div_eq_mul_inv] at h₀ ⊢
 linarith only[mul_le_mul_of_nonneg_right h₀ (mul_nonneg hg hh)]
theorem stj(cost:srZ κ₀ t)(g:ℚ)(hh:0≤h):
  sxi κ₀*((p+1)*g^2*(4*hDi.A*h)/a θ)^3 ≤
   (val t*scale)^4*(g^2*h)^3:=by
 have h₀:sxi κ₀*((p+1)*(4*hDi.A)/a θ)^3≤(val t*scale)^4:=by
  rcases cost with ⟨rfl,rfl⟩|⟨rfl,rfl⟩<;>norm_num[sxi,V,p,hDi.A,a,θ,val,unit,Certificate.rat,scale]
 simp only[div_eq_mul_inv] at h₀ ⊢
 linarith only[mul_le_mul_of_nonneg_right h₀ (pow_nonneg (mul_nonneg (sq_nonneg g) hh) 3)]
theorem srM.agx{b:af2}(h:srM κ₀ b.phase z)
  (hc:srU z)(cost:srZ κ₀ b.tax.d₂)(he:b.tax.d₁=560653):
  b.gaZ z:=by
 obtain⟨M,hm,hN,hM⟩:=h
 intro x hx y hy hu v hv hv'
 rw[he]
 have h₀:=sub_nonneg.mpr hc.sww
 have hx':=hc.degree.trans hx
 have hy':=h₀.trans hy
 have h₁:=mul_le_mul hx hy h₀ hx'
 have h₂:=mul_le_mul (pow_le_pow_left₀ hc.degree hx 2) hy h₀ (sq_nonneg x)
 have h₃:=hM.trans (stj cost z.G h₀)
 have h₄:=m7e (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg b.tax.L₂))
 have h₅:=(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h₄ 3) (pow_nonneg hm 4)).trans h₃
 have h₆:=h₅.trans (mul_le_mul_of_nonneg_left
  (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) h₀) h₂ 3) (by positivity))
 rw[div_pow] at hv'
 have h₇:=(div_le_iff₀ (pow_pos hu 3)).mp hv'
 have hv₀:=gcn b.tax.d₂
 have hs:=gj8
 have h₈:M≤val b.tax.d₂*v*scale:=by
  by_contra! hlt
  have h₉:=pow_lt_pow_left₀ hlt (by positivity) (show 4≠(0:ℕ) by decide)
  linarith only[h₆,mul_le_mul_of_nonneg_left h₇ (show 0≤(val b.tax.d₂*scale)^4 by positivity),
   mul_lt_mul_of_pos_right h₉ (pow_pos hu 3)]
 apply le_of_mul_le_mul_right _ hs
 unfold Entry.swv at hN
 linarith only[hN,sti hc.degree h₀,h₈,
  mul_le_mul_of_nonneg_left h₁ (mul_nonneg (gcn 560653) hs.le)]
end ahk.Dual
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.srO
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
section
open a6C (L a7X)
open MvPolynomial
variable{P:Ideal R}{F:R}{H:Raw}{x y a d:ℕ}
/- IrisEchoDues -/
section
open Module Submodule
variable{κ₀:ℕ}
structure srN(κ₀:ℕ) (c:Phase) (z:Entry) (u v r:ℚ):Prop where
 rate:r≤z.G
 static:0≤v
 order:0≤u
 product:z.swv=u*v
 cubic:z.N*aae.scale≤gip.sxi κ₀*v^3
 trimmed:v<11→z.N≤16/10000*v^3
 aPw:a5d (c.L₂*z.G) *
  (z.N*aae.scale-(aae.p+1)*z.G*z.swv/gc6.c θ)≤(aae.p+1)*z.G*r*u/Plane.a θ
theorem srN.aav{r:ℚ}{c:Phase}{z:Entry}{u v:ℚ}(q:srN κ₀ c z u v r)
  (hc:srU z):srM κ₀ c z:=by
 let L:=(aae.p+1)*z.G*z.swv/gc6.c θ
 let M:=max 0 (z.N*aae.scale-L)
 have hm:0≤M:=le_max_left _ _
 have hr:=hc.srX
 have hg:=hc.degree
 have hh:=aae.p_pos
 have ha:=gc6.hGw Dual.slope
 have h₀:0≤L:=by unfold L;positivity
 have hv:=q.static
 have hu:=q.order
 have hc':0≤gip.sxi κ₀:=by unfold gip.sxi V;positivity
 have h₁:M≤gip.sxi κ₀*v^3:=max_le (by positivity)
  ((sub_le_self _ h₀).trans q.cubic)
 have h₂:M*a5d (c.L₂*z.G)≤(aae.p+1)*z.G^2*u/Plane.a θ:=by
  have hp:=Dual.slope.ap
  rw[mul_comm]
  rcases le_total (z.N*aae.scale-L) 0 with he|he
  · rw[show M=0 from max_eq_left he,mul_zero]
    positivity
  rw[show M=_ from max_eq_right he]
  apply q.aPw.trans
  rw[sq,←mul_assoc (aae.p+1)]
  exact div_le_div_of_nonneg_right
   (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q.rate (by positivity)) hu) hp.le
 refine⟨M,hm,?_,?_⟩
 · rw[show(aae.p+1)*z.swv*z.G/gc6.c θ=L from by unfold L;ring]
   exact(sub_le_iff_le_add'.mp (le_max_right _ _))
 have h₃:=mul_le_mul h₁
  (pow_le_pow_left₀ (mul_nonneg hm (m7S _)) h₂ 3)
  (pow_nonneg (mul_nonneg hm (m7S _)) 3) (by positivity)
 rw[q.product]
 convert h₃ using 1<;>ring
end
/- IrisEchoPolynomial -/
section
def cap(t v:ℚ):=(65/10000)*t*v+(264/10000)*t
theorem myF{t:ℚ}(ht:0<t)(v:ℚ)(hv:0≤v):0<cap t v:=by
 unfold cap
 positivity
theorem af5{t t' v:ℚ}(hv:0≤v)(ht:0≤t)(h:t≤t'):
  cap t v≤cap t' v:=by
 exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hv)
  (mul_le_mul_of_nonneg_left h (by norm_num))
def Balance(l t:ℚ):= ∀v:ℚ,0≤v →
 16/10000*v^3*(cap t v-303/10000*v)≤303/10000*l/2*cap t v
theorem ssd:Balance (1) (5/2):=by
 intro v hv
 unfold cap
 apply sub_nonneg.mp
 rw[show 303/10000*(1:ℚ)/2*(65/10000*(5/2)*v+264/10000*(5/2)) -
   16/10000*v^3*(65/10000*(5/2)*v+264/10000*(5/2)-303/10000*v) =
   (v-327/100)^2*(281/12500000*v^2+25887/625000000*v+3813147/125000000000)+
   17499921/6250000000000*v+842139004437/1250000000000000 by ring]
 positivity
theorem ssc:Balance (5/2) (3):=by
 intro v hv
 unfold cap
 apply sub_nonneg.mp
 rw[show 303/10000*(5/2:ℚ)/2*(65/10000*(3)*v+264/10000*(3)) -
   16/10000*v^3*(65/10000*(3)*v+264/10000*(3)-303/10000*v) =
   (v-509/100)^2*(27/1562500*v^2+3843/78125000*v+829161/15625000000)+
   27172953/6250000000000*v+253883263959/156250000000000 by ring]
 positivity
theorem Balance.aid{l t v N h G:ℚ}(b:Balance l t)
  (hl:0<l)(hl':l≤G)(ht:G≤t)
  (hv:0≤v)(hn:0≤N)(hh:0≤h)
  (hc:N≤16/10000*v^3)(hu:N*v≤cap G v*h):
  N≤303/10000*(h+G/2):=by
 have h₁:=hu.trans (mul_le_mul_of_nonneg_right (af5 hv (hl.le.trans hl') ht) hh)
 have h₂:=myF (hl.trans_le (hl'.trans ht)) v hv
 by_contra! h₃
 have h₄:303/10000*l/2*cap t v<N*(cap t v-303/10000*v):=by
  linarith only[h₁,mul_lt_mul_of_pos_right h₃ h₂,mul_le_mul_of_nonneg_right hl' h₂.le]
 have h₅:0≤cap t v-303/10000*v:=by
  by_contra! h₆
  exact(not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hn h₆.le))
   ((show 0<303/10000*l/2*cap t v by positivity).trans h₄)
 exact(not_lt_of_ge ((mul_le_mul_of_nonneg_right hc h₅).trans (b v hv))) h₄
end
end
/- IrisEchoSmall -/
section
variable{κ₀:ℕ}{c:Phase}{z:Entry}{u v:ℚ}
variable{r:ℚ}
theorem srN.f8l(b:srN κ₀ c z u v r)(hc:srU z)(hl:c.L₂≤276686)
  (hg:z.G≤3)(hr:r≤232/100):z.N*v≤cap z.G v*(z.J-z.G/2):=by
 have h₁:a5d (c.L₂*z.G)=10/89:=by
  apply le_antisymm (min_le_left _ _)
  apply le_trans _ (m7e (mul_le_mul
   (show(c.L₂:ℚ)≤276686 by exact_mod_cast hl) hg hc.degree (by norm_num)))
  norm_num[a5d,min_def,max_def]
 have h₂:=mul_le_mul_of_nonneg_right b.aPw b.static
 rw[div_mul_eq_mul_div,mul_assoc _ u v,←b.product,h₁] at h₂
 let h:=z.J-z.G/2
 have h₃:0≤h:=sub_nonneg.mpr hc.sww
 have h₄:z.swv=4*Certificate.a9e.a9c.hDi.A*h:=rfl
 rw[h₄] at h₂
 change z.N*v≤cap z.G v*h
 norm_num[aae.scale,aae.p,Certificate.a9e.a9c.hDi.A,θ,gc6.c,Plane.a,cap] at h₂ ⊢
 linarith only[h₂,mul_nonneg hc.degree h₃,
  mul_le_mul_of_nonneg_right hr (mul_nonneg hc.degree h₃),
  mul_nonneg (mul_nonneg hc.degree b.static) h₃]
theorem srN.low(b:srN κ₀ c z u v r)(hc:srU z)(hl:c.L₂≤276686)
  (h₁:1≤z.G)(hg:z.G≤3)(hr:r≤232/100):z.N≤val 3030000*z.J:=by
 have hn:=b.f8l hc hl hg hr
 have h₂:=sub_nonneg.mpr hc.sww
 by_cases hv:11≤v
 · have hcap:cap 3 v≤303/10000*v:=by
    unfold cap
    linarith only[hv]
   have ht:=(af5 b.static hc.degree hg).trans hcap
   have hu:=hn.trans (mul_le_mul_of_nonneg_right ht h₂)
   have hv':0<v:=by linarith only[hv]
   apply le_of_mul_le_mul_right _ hv'
   norm_num[val,unit,Certificate.rat]
   linarith only[hu,mul_nonneg hc.degree b.static]
 have h₃:=b.trimmed (lt_of_not_ge hv)
 rw[show val 3030000=303/10000 by norm_num[val,unit,Certificate.rat],
  show z.J=z.J-z.G/2+z.G/2 by ring]
 rcases le_total z.G (5/2) with h|h
 · exact ssd.aid (by norm_num) h₁ h b.static hc.afs h₂ h₃ hn
 exact ssc.aid (by norm_num) h hg b.static hc.afs h₂ h₃ hn
end
end ahk.Geo.srO
namespace baw.baA.External
open Finset Module abk.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable{K ι τ σ κ:Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable{A D:Submodule K (MvPolynomial ι K)}{B E:Submodule K (MvPolynomial τ K)}
variable{P:Ideal (MvPolynomial ι K)}{Q:Ideal (MvPolynomial τ K)}
variable{l:List (Submodule K (MvPolynomial ι K))}{r:List (Submodule K (MvPolynomial τ K))}
variable{n m k j:ℕ}
open ahk.Geo.baE
variable{f:MvPolynomial ι K}{x:ι→K}
variable{S:List (Ideal (MvPolynomial ι K))}{l₀:List (MvPolynomial ι K)}
variable[Finite ι][Infinite K]
/- AtlasSlicesCut71 -/
section
theorem svj{T:Type}{f g:T→ℚ}{t:List T}
  (h:∀i∈t,f i≤g i):(t.map f).sum≤(t.map g).sum:=by
 induction t with
 | nil=>exact le_rfl
 | cons a l ih=>
  rw[List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
  exact add_le_add (h a (.head _)) (ih fun i hi=>h i (.tail _ hi))
theorem mgU(hp:P.IsPrime)(hd:dim P=n+l₀.length):∃S,n5E P n l₀ S:=by
 induction l₀ generalizing n P with
 | nil=>
  refine⟨[P],?_,?_,?_⟩
  · intro J h
    obtain rfl:=List.mem_singleton.mp h
    exact⟨hp,le_rfl,hd,by simp⟩
  · intro x hx _
    exact .inl ⟨P,.head _,hx⟩
  · intro r _ _
    simp
 | cons f l ih=>
  have he:dim P=n+l.length+1:=by simpa[Nat.add_assoc] using hd
  by_cases hh:f∈P
  · obtain⟨C,hC⟩:=ih (n:=n+1) hp (by omega)
    refine⟨[],by simp,?_,?_⟩
    · intro x hx hz
      right
      rcases hC.covers x hx (fun g hg=>hz g (.tail _ hg)) with ⟨J,hj,hxj⟩|⟨J,hj,hl,hdj,hm,hxj⟩
      · obtain⟨hj',hl,hdj,hm⟩:=hC.has J hj
        exact⟨J,hj',hl,by omega,by simpa only[List.forall_mem_cons] using And.intro (hl hh) hm,hxj⟩
      · exact⟨J,hj,hl,by omega,by simpa only[List.forall_mem_cons] using And.intro (hl hh) hm,hxj⟩
    · intro r hr h
      exact gdM (swb (swd _) hr) (by simp only[hd,List.length_append,List.length_map,h];omega)
  obtain⟨C,hC⟩:=gds hp hh he
  have hex:∀J, ∃S,J∈C→n5E J n l S:=by
   intro J
   by_cases hj:J∈C
   · obtain⟨h0,_,_,h1⟩:=hC.has J hj
     obtain⟨S,hS⟩:=ih h0 h1
     exact⟨S,fun _=>hS⟩
   · exact⟨[],fun h=>(hj h).elim⟩
  choose F hF using hex
  refine⟨C.flatMap F,?_,?_,?_⟩
  · intro J hJ
    obtain⟨M,hm,h⟩:=List.mem_flatMap.mp hJ
    obtain⟨_,hl,hf,_⟩:=hC.has M hm
    obtain⟨hj,hl',hdj,hg⟩:=(hF M hm).has J h
    exact⟨hj,hl.trans hl',hdj,by simpa only[List.forall_mem_cons] using And.intro (hl' hf) hg⟩
  · intro x hx hz
    obtain⟨M,hm,hx'⟩:=aCG hp he hC hx (hz f (.head _))
    obtain⟨_,hl,hf,_⟩:=hC.has M hm
    rcases (hF M hm).covers x hx' (fun g hg=>hz g (.tail _ hg)) with ⟨J,hj,hxj⟩|⟨J,hj,hl',hdj,hg,hxj⟩
    · exact .inl ⟨J,List.mem_flatMap.mpr ⟨M,hm,hj⟩,hxj⟩
    · exact .inr ⟨J,hj,hl.trans hl',hdj,by
       simpa only[List.forall_mem_cons] using And.intro (hl' hf) hg,hxj⟩
  · intro r hr h
    rw[stV]
    refine le_trans ?_ (hC.ptj (l.map (j4Q K) ++ r) (j4Q K f)
     (swb (swd _) hr) (by simp[h,Nat.add_comm]) (m6V _)
      (Submodule.subset_span (by simp)))
    exact svj fun J hj=>(hF J hj).bound r hr h
end
section
local notation "Z₁" => MvPolynomial (ι ⊕ ι) K
variable{J:Ideal (MvPolynomial (ι ⊕ ι) K)}{Q₁:Ideal (MvPolynomial ι K)}
variable{C:List (Ideal (MvPolynomial (ι ⊕ ι) K))}
variable{v:List ι} [IsAlgClosed K]
/- AtlasIdentify71 -/
section
def eqn(K:Type)[Field K](i:ι):MvPolynomial (ι ⊕ ι) K:=
 lmap K ι ι («X» i) - rmap K ι ι («X» i)
def base(J:Ideal Z₁):=J.comap (lmap K ι ι)
def collapse(K ι:Type)[Field K]:
  MvPolynomial (ι ⊕ ι) K →ₐ[K] MvPolynomial ι K:=rename (Sum.elim id id)
theorem values_eq(h:∀i,eqn K i∈J)(y:pts J):
  y.val=Sum.elim (y.val ∘ Sum.inl) (y.val ∘ Sum.inl):=by
 funext i
 cases i with
 | inl i=>rfl
 | inr i=>
  have e:=y.property _ (h i)
  simpa[eqn,lmap,rmap,sub_eq_zero] using (sub_eq_zero.mp
   (show y.val (Sum.inl i)-y.val (Sum.inr i)=0 by simpa[eqn,lmap,rmap] using e)).symm
theorem aoV(hj:J.IsPrime)(h:∀i,eqn K i∈J):dim (base J)=dim J:=by
 have he:(base J).comap (collapse K ι)=J:=by
  ext f
  change lmap K ι ι (collapse K ι f)∈J↔f∈J
  rw[←acv hj,←acv hj]
  apply forall_congr'
  intro y
  rw[lmap,collapse,aeval_rename,aeval_rename]
  have hh:y.val ∘ Sum.inl ∘ (Sum.elim id id:ι ⊕ ι→ι)=y.val:=by
   conv=>rhs;rw[values_eq h y]
   ext i
   cases i<;>rfl
  rw[Function.comp_assoc,hh]
 exact le_antisymm (ie7 _ hj) (by
  conv=>lhs;rw[←he]
  exact ie7 _ (hj.comap _))
theorem ssg(hj:J.IsPrime)(hl:outer P Q₁≤J)(h:∀i,eqn K i∈J):
  P≤base J∧Q₁≤base J:=by
 constructor
 · intro f hf
   apply hl
   exact svO.mpr fun x y=>by rw[lmap,aeval_rename];exact x.property f hf
 intro f hf
 have hr:rmap K ι ι f∈J:=hl (svO.mpr fun x y=>by
  rw[rmap,aeval_rename];exact y.property f hf)
 apply(acv hj).mp
 intro y
 have he:=y.property _ hr
 rw[lmap,aeval_rename]
 rw[values_eq h y,rmap,aeval_rename] at he
 exact he
theorem ssh(hx:Sum.elim x x∈zeroLocus K J):x∈zeroLocus K (base J):=by
 intro f hf
 have he:=hx (lmap K ι ι f) hf
 rw[lmap,aeval_rename] at he
 exact he
end
/- AtlasShared71 -/
section
theorem ssi(hj:J.IsPrime)(h:∀i,eqn K i∈J)
  (ha:amg A)(hd:dim J=1):
  mixed (base J) [A]≤mixed J [m5w ι A]:=by
 letI:=Fintype.ofFinite ι
 have he:=aoV hj h
 obtain⟨d,hd',hm⟩:=rPp hj (lmap K ι ι) he.symm
 have hn:hEW [A]:=by simpa[hEW] using ha
 have hle:dim (base J)≤[A].length:=by rw[he,hd];exact le_rfl
 refine le_trans ?_ (hm [A] hn hle).ge
 exact le_mul_of_one_le_left (gdM hn hle) (by exact_mod_cast hd')
theorem stu{I:Type}{a:List I}{b:I→ℚ}
  (h:∀i∈a,0≤b i): ∑i∈a.toFinset,b i≤(a.map b).sum:=by
 induction a with
 | nil=>simp
 | cons i t ih=>
  rw[List.toFinset_cons,List.map_cons,List.sum_cons]
  have ht:=ih fun j hj=>h j (.tail _ hj)
  by_cases e:i∈t.toFinset
  · rw[Finset.insert_eq_of_mem e]
    exact ht.trans (le_add_of_nonneg_left (h i (.head _)))
  rw[Finset.sum_insert e]
  exact add_le_add le_rfl ht
structure rZc(P Q:Ideal L) (v:List ι) (S:Finset (Ideal L)):Prop where
 has:∀J∈S,J.IsPrime∧P≤J∧Q≤J∧dim J=1
 covers:∀x∈zeroLocus K P,x∈zeroLocus K Q →
  (∃J∈S,x∈zeroLocus K J) ∨
  ∃J:Ideal L,J.IsPrime∧P≤J∧Q≤J∧2≤dim J∧x∈zeroLocus K J
 bound:∀A,amg A→ ∑J∈S,mixed J [A] ≤
  mixed (outer P Q) (((v.map (eqn K)).map (j4Q K)) ++ [m5w ι A])
theorem shared(hp:P.IsPrime)(hq:Q₁.IsPrime)
  (hv:∀i,i∈v)(hd:dim P+dim Q₁=1+v.length):∃S,rZc P Q₁ v S:=by
 obtain⟨C,hC⟩:=mgU (n:=1) (l₀:=v.map (eqn K)) (svQ hp hq)
  (by rw[svN hp hq,List.length_map,hd])
 have he:∀J∈C, ∀i,eqn K i∈J:=fun J hJ i=>
  (hC.has J hJ).2.2.2 _ (List.mem_map.mpr ⟨i,hv i,rfl⟩)
 have hs:∀J∈C.map base,J.IsPrime∧P≤J∧Q₁≤J∧dim J=1:=by
  intro J hj
  obtain⟨M,hm,rfl⟩:=List.mem_map.mp hj
  obtain⟨hm',hl,h1,_⟩:=hC.has M hm
  obtain⟨h₂,h₃⟩:=ssg hm' hl (he M hm)
  exact⟨hm'.comap _,h₂,h₃,(aoV hm' (he M hm)).trans h1⟩
 refine⟨(C.map base).toFinset,fun J hj=>hs J (List.mem_toFinset.mp hj),?_,?_⟩
 · intro x hx hy
   have hx':Sum.elim x x∈zeroLocus K (outer P Q₁):=
    fun f hf=>svO.mp hf ⟨x,hx⟩ ⟨x,hy⟩
   have hz:∀f∈v.map (eqn K),aeval (Sum.elim x x) f=0:=by
    intro f hf
    obtain⟨i,_,rfl⟩:=List.mem_map.mp hf
    simp[eqn,lmap,rmap]
   rcases hC.covers _ hx' hz with ⟨J,hj,hj'⟩|⟨J,hj,hl,hdj,hg,hxj⟩
   · exact .inl ⟨base J,List.mem_toFinset.mpr (List.mem_map.mpr ⟨J,hj,rfl⟩),ssh hj'⟩
   have he':∀i,eqn K i∈J:=fun i=>hg _ (List.mem_map.mpr ⟨i,hv i,rfl⟩)
   obtain⟨h₁,h₂⟩:=ssg hj hl he'
   exact .inr ⟨base J,hj.comap _,h₁,h₂,(aoV hj he').symm ▸ hdj,ssh hxj⟩
 · intro A ha
   have hn:hEW [A]:=by simpa[hEW] using ha
   refine(stu (fun J hj=>gdM hn (I:=J) (by
    rw[(hs _ hj).2.2.2];exact le_rfl))).trans ?_
   rw[List.map_map]
   refine le_trans (svj (g:=fun J=>mixed J [m5w ι A]) fun J hj=>
    ssi (hC.has J hj).1 (he J hj) ha (hC.has J hj).2.2.1) ?_
   exact hC.bound _ (by simpa[hEW] using syj (τ:=ι) ha) rfl
end
/- AtlasStepCost71 -/
section
structure bGG (J : Ideal L) («X» «Y» : Submodule K L) (n : ℕ) : Prop where
 first : amg «X»
 last : amg «Y»
 valid : ∀ l, hEW l → dim J ≤ l.length+1 → n*mixed J («X»::l) ≤ mixed J («Y»::l)
theorem bGG.next(h:bGG P A D n)(hl:hEW l)(hd:dim P≤l.length+1):
  n*mixed P (A::l)≤mixed P (l ++ [D]):=by
 refine(h.valid l hl hd).trans_eq (ptn (hl.cons h.last) hd ?_)
 simpa using (show(D::(l++[])).Perm (l++[D]) from List.perm_middle.symm)
theorem syk (J : Ideal Z₁) (i : ι) (hA : amg A) (hx : «X» i ∈ A) (hD : amg D)
  (hle:A^n≤D):bGG J (j4Q K (eqn K i)) (both D D) n:=by
 refine⟨m6V _,ssl hD hD,?_⟩
 intro l hl hd
 have h₁:(m5w ι A)^n≤ m5w ι D:=by
  rw[m5w,m5w,carry,carry,←Submodule.map_pow]
  exact Submodule.map_mono hle
 have h₂:(m5v ι A)^n≤ m5v ι D:=by
  rw[m5v,m5v,carry,carry,←Submodule.map_pow]
  exact Submodule.map_mono hle
 exact ss9 hl hd (syj ι hA) (stp ι hA) (ssl hD hD)
  ⟨_,hx,rfl⟩ ⟨_,hx,rfl⟩ (h₁.trans le_sup_left) (h₂.trans le_sup_right)
theorem qrw (J : Ideal Z₁) (i : ι) (hA : amg A) (hx : «X» i ∈ A) :
  bGG J (j4Q K (eqn K i)) (dual A A) 1:=by
 refine⟨m6V _,sto hA hA,?_⟩
 intro l hl hd
 rw[Nat.cast_one,one_mul]
 apply hJu hl hd (m6V _) (sto hA hA)
 apply Submodule.span_le.mpr
 rintro _ (rfl|hr)
 · exact(sto hA hA).1
 rw[Set.mem_singleton_iff] at hr
 rw[hr,eqn]
 have hl : lmap K ι ι («X» i) ∈ m5w ι A := ⟨_,hx,rfl⟩
 have hr : rmap K ι ι («X» i) ∈ m5v ι A := ⟨_,hx,rfl⟩
 exact Submodule.sub_mem _
  (by simpa only[dual,mul_one] using Submodule.mul_mem_mul hl (stp ι hA).1)
  (by simpa only[dual,one_mul] using Submodule.mul_mem_mul (syj ι hA).1 hr)
end
/- AtlasStepFees71 -/
section
variable{U V W H G F:Submodule K (MvPolynomial ι K)}
theorem ok3(ha:amg A)(hD:amg D)(hu:amg U):hEW [A,D,U]:=
 (((show hEW [] by simp[hEW]).cons hu).cons hD).cons ha
theorem sxK(h₁:bGG P U D n)(h₂:bGG P V D m)(h₃:bGG P W D k)
  (hh:amg H)(hg:amg G)(ha:amg A)(hd:dim P≤6):
  (k:ℚ)*m*n*mixed P [U,V,W,H,G,A]≤mixed P [H,G,A,D,D,D]:=by
 have he:=h₁.last
 have h₄:=h₁.next (((ok3 hh hg ha).cons h₃.first).cons h₂.first) hd
 have h₅:=h₂.next (((ok3 hg ha he).cons hh).cons h₃.first) hd
 have h₆:=h₃.next (((ok3 ha he he).cons hg).cons hh) hd
 rw[mul_assoc,mul_assoc]
 exact(mul_le_mul_of_nonneg_left
  ((mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg m)).trans h₅)
  (Nat.cast_nonneg k)).trans h₆
theorem lEj(h₁:bGG P U A 1)(h₂:bGG P V D 1)
  (hl:hEW l)(hd:dim P≤l.length+2):
  mixed P (U::V::l)≤mixed P (A::D::l):=by
 have h₃:=h₁.valid _ (hl.cons h₂.first) hd
 have h₄:=h₂.valid _ (hl.cons h₁.last) hd
 rw[Nat.cast_one,one_mul,ptn (I:=P) ((hl.cons h₂.first).cons h₁.last)
  hd (List.Perm.swap V A l)] at h₃
 rw[Nat.cast_one,one_mul,ptn (I:=P) ((hl.cons h₁.last).cons h₂.last)
  hd (List.Perm.swap A D l)] at h₄
 exact h₃.trans h₄
theorem swU(hu:amg U)(ha:amg A)(hd':amg D)
  (hl:hEW l)(hd:dim P≤l.length+2):
  mixed P (U::A*D::l)=mixed P (U::A::l)+mixed P (U::D::l):=by
 rw[ptn ((hl.cons (ha.mul hd')).cons hu) hd (List.Perm.swap (A*D) U l),
  ptm (hl.cons hu) hd ha hd',
  ptn ((hl.cons hu).cons ha) hd (List.Perm.swap U A l),
  ptn ((hl.cons hu).cons hd') hd (List.Perm.swap U D l)]
theorem sxf(hu:amg U)(hv:amg V)(ha:amg A)(hd':amg D)
  (hl:hEW l)(hd:dim P≤l.length+2):
  mixed P (U*V::A*D::l)=(mixed P (U::A::l)+mixed P (U::D::l)) +
   (mixed P (V::A::l)+mixed P (V::D::l)):=by
 rw[ptm (hl.cons (ha.mul hd')) hd hu hv,swU hu ha hd' hl hd,swU hv ha hd' hl hd]
end
end
end baw.baA.External
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.Pairing
open baw baw.baA baw.baA.External abk.Geometry Finset
open scoped Classical Pointwise
open MvPolynomial (zeroLocus)
open ahk.Dual (θ)
local notation "ι" => Fin 5
local notation "B₀" => MvPolynomial (Fin 5 ⊕ Fin 5) Ω
variable{P Q:Ideal R}{A H:System}{U V:Submodule Ω (MvPolynomial (Fin 5 ⊕ Fin 5) Ω)}
variable{d n:ℕ}{i:Fin 5}{C:Finset (Ideal R)}
/- AtlasPairSlot71 -/
section
abbrev suG := both «Y» «Y»
abbrev ae3(i:ι):=j4Q Ω (eqn Ω i)
abbrev row:List ι:=[0,1,2,3,4]
theorem swc:amg suG:=ssl hDM hDM
theorem d4r(hp:Parent P false)(hq:Parent Q false):dim (outer P Q)=6:=by
 rw[svN hp.prime hq.prime,hp.size,hq.size]
theorem atom(J:Ideal B₀)(i:Fin 3)
  (hn:n≤88024)(hd:n*i.val≤28896):
  bGG J (ae3 (rqG slots i)) suG n:=by
 let A:=ba8 slots Ω 1 i.val ![0,0]
 have ha:amg A:=fyC ..
 have hx:(MvPolynomial.X (rqG slots i):R)∈A:=by
  apply(MvPolynomial.monomial_mem_restrictSupport Ω).mpr
  left
  fin_cases i<;>simp[box,rqG,rqv]
 apply syk _ _ ha hx hDM
 intro f hf
 exact hJf slots (show n*1≤88024 by omega) hd
  (show ∀k,n*(![0,0]:Fin 2→ℕ) k≤(![0,0]:Fin 2→ℕ) k by
   intro k;fin_cases k<;>simp) (dJ7 slots hf)
theorem price0'(J:Ideal B₀):bGG J (ae3 0) suG 88024:=
 atom J 0 le_rfl Dp
theorem price1'(J:Ideal B₀):bGG J (ae3 1) suG 28896:=
 atom J 1 Dp Dp
theorem price2'(J:Ideal B₀):bGG J (ae3 2) suG 14448:=
 atom J 2 Dp Dp
theorem price3'(J:Ideal B₀):bGG J (ae3 3) (dual S S) 1:=
 baw.baA.External.qrw J 3 geD (by rw[rOM];exact Submodule.subset_span (by simp))
theorem price4'(J:Ideal B₀):bGG J (ae3 4) (dual T T) 1:=
 baw.baA.External.qrw J 4 hGD (by rw[ps9];exact Submodule.subset_span (by simp))
theorem suM (hp : Parent P false) : mixed P [«Y»,«Y»,«Y»] = 0 := by
 have hm:=Flow.sru hp.prime pxe _
  (ok3 rPg rPg rPg) hp.size.le
  (show dim (psN P)<3 from Nat.lt_succ_of_le (show dim (psN P)=2 from hp.jets).le)
 change mixed P [suI aoc,suI aoc,suI aoc]=0 at hm
 rwa[rPf] at hm
end
/- AtlasPairPrice71 -/
section
def scale:ℚ:=14448*28896*88024
def aav(P Q:Ideal R)(U:Submodule Ω B₀):=
 mixed (outer P Q) [dual S S,dual T T,U,suG,suG,suG]
theorem sw1(hp:Parent P false)(hq:Parent Q false)
  (hc:rZc P Q row C)(ha:amg A):
  scale * ∑J∈C,mixed J [A]≤aav P Q (m5w ι A):=by
 have hd:=(d4r hp hq).le
 let M:=outer P Q
 have h₁:=price3' M
 have h₂:=price4' M
 have hw:=syj ι ha
 have hh:=sxK (price0' M) (price1' M) (price2' M) h₁.first h₂.first hw hd
 push_cast at hh
 have hg:=swc
 refine(mul_le_mul_of_nonneg_left (hc.bound A ha) (show(0:ℚ)≤ scale by
  unfold scale;norm_num)).trans (hh.trans ?_)
 exact lEj h₁ h₂ ((ok3 hg hg hg).cons hw) hd
theorem sxt(hp:Parent P false)(hq:Parent Q false)(hu:amg U):
  aav P Q U =
  mixed (outer P Q) [U,dual S S,dual T T,suG,suG,suG]:=by
 have hg:=swc
 exact ptn ((((ok3 hg hg hg).cons hu).cons (sto hGD hGD)).cons
  (sto geD geD)) (d4r hp hq).le
   (List.perm_middle (l₁:=[dual S S,dual T T]) (l₂:=[suG,suG,suG]))
theorem mnx(hp:Parent P false)(hq:Parent Q false)
  (hc:rZc P Q row C):
  scale * ∑ J ∈ C, mixed J [«Y»] ≤ aav P Q suG := by
 have hg:=swc
 refine(sw1 hp hq hc hDM).trans ?_
 rw[sxt hp hq (syj ι hDM),sxt hp hq hg]
 exact hJu (((ok3 hg hg hg).cons (sto hGD hGD)).cons
  (sto geD geD)) (d4r hp hq).le (syj ι hDM) hg le_sup_left
def part(P Q:Ideal R)(U V W:Submodule Ω B₀):=
 mixed (outer P Q) [U,V,W,suG,suG,suG]
theorem sxg(hp:Parent P false)(hq:Parent Q false)(hu:amg U):
  aav P Q U =
   (part P Q (m5w ι S) (m5w ι T) U+part P Q (m5w ι S) (m5v ι T) U) +
   (part P Q (m5v ι S) (m5w ι T) U+part P Q (m5v ι S) (m5v ι T) U):=by
 have hg:=swc
 exact sxf (syj ι geD) (stp ι geD)
  (syj ι hGD) (stp ι hGD) ((ok3 hg hg hg).cons hu) (d4r hp hq).le
end
/- AtlasPairCollect71 -/
section
variable{W:Submodule Ω (MvPolynomial (Fin 5 ⊕ Fin 5) Ω)}{l r:List System}{m:ℕ}
theorem collect(hp:Parent P false)(hq:Parent Q false)
  (hu:amg U)(hv:amg V)(hw:amg W)
  (n m:ℕ)(hl:hEW l)(hr:hEW r)
  (hn:3=n+l.length)(hm:3=m+r.length)
  (h:[suG,suG,suG,U,V,W].Perm
    (List.replicate (n+m) suG ++ separate l r)):
  part P Q U V W = mixed P (List.replicate n «Y» ++ l) *
   mixed Q (List.replicate m «Y» ++ r) := by
 have hg:=swc
 have h₀:=(List.perm_append_comm (l₁:=[U,V,W]) (l₂:=[suG,suG,suG])).trans h
 exact(ptn ((((ok3 hg hg hg).cons hw).cons hv).cons hu)
  (d4r hp hq).le h₀).trans (svP hp.prime hq.prime hDM hDM hl hr
   (hp.size.trans hn).le (hq.size.trans hm).le (by rw[d4r hp hq];omega))
theorem swB(U V W:Submodule Ω B₀):
  [suG,suG,suG,U,V,W].Perm [suG,suG,suG,W,U,V]:=
 List.Perm.append_left [suG,suG,suG] (List.perm_middle (l₁:=[U,V]) (l₂:=[]))
theorem stX(U V W:Submodule Ω B₀):
  [suG,suG,suG,U,V,W].Perm [suG,suG,suG,W,V,U]:=
 (List.Perm.append_left [suG,suG,suG] (List.Perm.swap V U [W])).trans
  (swB V U W)
theorem ok1(ha:amg A):hEW [A]:=
 (show hEW [] by simp[hEW]).cons ha
theorem svA:hEW ([]:List System):=by simp[hEW]
theorem ssQ(hp:Parent P false)(hq:Parent Q false)(ha:amg A)
  (hj:ggq Q=0):
  aav P Q (m5w ι A) = mixed P [«Y»,A,T]*mixed Q [«Y»,«Y»,S] +
   mixed P [«Y»,«Y»,A]*mixed Q [«Y»,S,T] := by
 have hs:=syj ι geD
 have ht:=syj ι hGD
 have hs':=stp ι geD
 have ht':=stp ι hGD
 have hw:=syj ι ha
 have h₀:part P Q (m5w ι S) (m5w ι T) (m5w ι A) =
   mixed P [A,S,T] * mixed Q [«Y»,«Y»,«Y»] :=
  collect hp hq hs ht hw 0 3 (ok3 ha geD hGD) svA rfl rfl (swB _ _ _)
 have h₁:part P Q (m5w ι S) (m5v ι T) (m5w ι A) =
   mixed P [«Y»,A,S] * mixed Q [«Y»,«Y»,T] :=
  collect hp hq hs ht' hw 1 2 ((ok1 geD).cons ha) (ok1 hGD) rfl rfl (swB _ _ _)
 have h₂:part P Q (m5v ι S) (m5w ι T) (m5w ι A) =
   mixed P [«Y»,A,T] * mixed Q [«Y»,«Y»,S] :=
  collect hp hq hs' ht hw 1 2 ((ok1 hGD).cons ha) (ok1 geD) rfl rfl (stX _ _ _)
 have h₃:part P Q (m5v ι S) (m5v ι T) (m5w ι A) =
   mixed P [«Y»,«Y»,A] * mixed Q [«Y»,S,T] :=
  collect hp hq hs' ht' hw 2 1 (ok1 ha) swZ rfl rfl (swB _ _ _)
 have h₄ : mixed Q [«Y»,«Y»,T] = 0 := by unfold ggq at hj;linarith only [hj]
 rw[sxg hp hq hw,h₀,h₁,h₂,h₃,suM hq,h₄,mul_zero,mul_zero,zero_add,zero_add]
end
/- AtlasPairRates71 -/
section
theorem ssP(hp:Parent P false)(hq:Parent Q false)(hj:ggq Q=0):
  aav P Q suG = mixed P [«Y»,«Y»,T]*mixed Q [«Y»,«Y»,S] := by
 have hs:=syj ι geD
 have ht:=syj ι hGD
 have hs':=stp ι geD
 have ht':=stp ι hGD
 have hw:=swc
 have h₀:part P Q (m5w ι S) (m5w ι T) suG =
   mixed P [«Y»,S,T] * mixed Q [«Y»,«Y»,«Y»] :=
  collect hp hq hs ht hw 1 3 swZ svA rfl rfl (swB _ _ _)
 have h₁:part P Q (m5w ι S) (m5v ι T) suG =
   mixed P [«Y»,«Y»,S] * mixed Q [«Y»,«Y»,T] :=
  collect hp hq hs ht' hw 2 2 (ok1 geD) (ok1 hGD) rfl rfl (swB _ _ _)
 have h₂:part P Q (m5v ι S) (m5w ι T) suG =
   mixed P [«Y»,«Y»,T] * mixed Q [«Y»,«Y»,S] :=
  collect hp hq hs' ht hw 2 2 (ok1 hGD) (ok1 geD) rfl rfl (stX _ _ _)
 have h₃:part P Q (m5v ι S) (m5v ι T) suG =
   mixed P [«Y»,«Y»,«Y»] * mixed Q [«Y»,S,T] :=
  collect hp hq hs' ht' hw 3 1 svA swZ rfl rfl (swB _ _ _)
 have h₄ : mixed Q [«Y»,«Y»,T] = 0 := by unfold ggq at hj;linarith only [hj]
 rw[sxg hp hq hw,h₀,h₁,h₂,h₃,suM hq,suM hp,h₄,
  mul_zero,mul_zero,zero_mul,zero_add,zero_add,add_zero]
theorem aBo(hp:Parent P false)(hq:Parent Q false)(hi:hDJ P=0)
  (hj:ggq Q=0)(hc:rZc P Q row C):
  ∑J∈C,gdJ J≤a7k P*hDJ Q/gc6.c θ:=by
 have hm:=sw1 hp hq hc geD
 have h₄ : mixed P [«Y»,«Y»,S] = 0 := by unfold hDJ at hi;linarith only [hi]
 rw[ssQ hp hq geD hj,h₄,zero_mul,add_zero] at hm
 unfold scale at hm
 unfold gdJ a7k hDJ gc6.c θ
 refine((le_div_iff₀' (show(0:ℚ)<14448*28896*88024 by norm_num)).mpr hm).trans_eq ?_
 ring
theorem aBS(hp:Parent P false)(hq:Parent Q false)
  (hj:ggq Q=0)(hc:rZc P Q row C):
  ∑J∈C,hGL J≤a7k Q*ggq P/gc6.c θ:=by
 have hm:=sw1 hp hq hc hGD
 have h₄ : mixed P [«Y»,T,T] = 0 := (ptn (ok3 hDM hGD hGD)
  hp.size.le (List.Perm.swap T «Y» [T])).trans (Flow.reverse_zero hp hDM)
 rw[ssQ hp hq hGD hj,h₄,zero_mul,zero_add] at hm
 unfold scale at hm
 unfold hGL a7k ggq gc6.c θ
 refine((le_div_iff₀' (show(0:ℚ)<14448*28896*88024 by norm_num)).mpr hm).trans_eq ?_
 ring
theorem sxH(hp:Parent P false)(hq:Parent Q false)
  (hj:ggq Q=0)(hc:rZc P Q row C):
  ∑ J ∈ C, mixed J [«Y»] ≤ 88024*ggq P*hDJ Q / gc6.c θ := by
 have hm:=mnx hp hq hc
 rw[ssP hp hq hj] at hm
 unfold scale at hm
 unfold ggq hDJ gc6.c θ
 refine((le_div_iff₀' (show(0:ℚ)<14448*28896*88024 by norm_num)).mpr hm).trans_eq ?_
 ring
end
/- AtlasDormant71 -/
section
theorem aPw(hp:Parent P false)(hq:Parent Q false)
  (hi:hDJ P=0)(hj:ggq Q=0):
  ∃C:Finset (Ideal R),
   (∀J∈C,J.IsPrime∧P≤J∧Q≤J∧dim J=1) ∧
   (∀x∈zeroLocus Ω P,x∈zeroLocus Ω Q →
    (∃J∈C,x∈zeroLocus Ω J) ∨
    ∃J:Ideal R,J.IsPrime∧P≤J∧Q≤J∧2≤dim J∧x∈zeroLocus Ω J) ∧
   (∑J∈C,gdJ J)≤a7k P*hDJ Q/gc6.c θ ∧
   (∑J∈C,hGL J)≤a7k Q*ggq P/gc6.c θ ∧
   (∑ J ∈ C, mixed J [«Y»]) ≤ 88024*ggq P*hDJ Q / gc6.c θ := by
 obtain⟨C,hc⟩:=shared (v:=row) hp.prime hq.prime
  (by intro i;fin_cases i<;>simp[row]) (by rw[hp.size,hq.size];rfl)
 exact⟨C,hc.has,hc.covers,aBo hp hq hi hj hc,aBS hp hq hj hc,
  sxH hp hq hj hc⟩
end
end ahk.Geo.Pairing
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.srO
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open a6C (L a7X)
open MvPolynomial
/- IrisEchoRank -/
section
variable{A B:Type} [CommRing A][CommRing B][Algebra Ω A][Algebra Ω B]
variable{e:A ≃+* B}{D:Submodule Ω A}{E:Submodule Ω B}
def Linear(e:A ≃+* B):Prop:=
 ∀a:Ω,e (algebraMap Ω A a)=algebraMap Ω B (rotate a)
def srJ(e:A ≃+* B)(D:Submodule Ω A)(E:Submodule Ω B):Prop:=
 ∀f,e f∈E↔f∈D
theorem Linear.rank(h:Linear e)(t:srJ e D E):
  Module.finrank Ω D=Module.finrank Ω E:=by
 let g:D ≃+ E:=
  { toFun:=fun x=>⟨e x,(t _).mpr x.property⟩
    invFun:=fun y=>⟨e.symm y,(t _).mp (by rw[e.apply_symm_apply];exact y.property)⟩
    left_inv:=fun x=>Subtype.ext (e.symm_apply_apply _)
    right_inv:=fun y=>Subtype.ext (e.apply_symm_apply _)
    map_add':=fun x y=>Subtype.ext (map_add e _ _) }
 unfold Module.finrank
 congr 1
 refine rank_eq_of_equiv_equiv rotate g rotate.bijective ?_
 intro r m
 apply Subtype.ext
 change e (r•(m:A))=rotate r•e (m:A)
 rw[Algebra.smul_def,Algebra.smul_def,map_mul,h]
def image(e:A ≃+* B)(I:Ideal A):=I.comap e.symm
theorem mem_image(e:A ≃+* B)(I:Ideal A)(x:A):
  e x∈image e I↔x∈I:=by rw[image,Ideal.mem_comap,e.symm_apply_apply]
theorem Linear.col(h:Linear e)(t:srJ e D E)(I:Ideal A):
  baA.col I D=baA.col (image e I) E:=by
 let J:=image e I
 have he:J=Ideal.map e I:=Ideal.comap_symm e
 let u:=Ideal.quotientEquiv I J e he
 have hu (f:A):u (Ideal.Quotient.mk I f)=Ideal.Quotient.mk J (e f):=
  Ideal.quotientEquiv_mk I J e he f
 have hl:Linear u:=by
  intro a
  change u (Ideal.Quotient.mk I (algebraMap Ω A a))=Ideal.Quotient.mk J (algebraMap Ω B (rotate a))
  rw[hu,h]
 unfold baA.col
 congr 1
 apply hl.rank
 intro z
 constructor
 · rintro ⟨x,hx,hz⟩
   refine⟨e.symm x,(t _).mp (by rw[e.apply_symm_apply];exact hx),u.injective ?_⟩
   change u (Ideal.Quotient.mk I (e.symm x))=u z
   rw[hu,e.apply_symm_apply]
   exact hz
 rintro ⟨x,hx,rfl⟩
 exact⟨e x,(t _).mpr hx,(hu x).symm⟩
end
/- IrisEchoDimension -/
section
open Filter
variable{σ:Type} [Finite σ]
local notation "W" => MvPolynomial σ Ω
theorem dimension{e:W ≃+* W}(h:Linear e)
  (ht:∀f,(e f).totalDegree=f.totalDegree)(P:Ideal W):
  dim P=dim (image e P):=by
 have hd:∀ᶠ m:ℕ in atTop,(affineHilbertPolynomial P).eval (m:ℚ) =
   (affineHilbertPolynomial (image e P)).eval (m:ℚ):=by
  filter_upwards [eventually_eval_affineHilbertPolynomial P,
   eventually_eval_affineHilbertPolynomial (image e P)] with m hm hn
  rw[hm,hn]
  have hu:srJ e (restrictTotalDegree σ Ω m) (restrictTotalDegree σ Ω m):=by
   intro f
   rw[mem_restrictTotalDegree,ht,mem_restrictTotalDegree]
  have hh:=congrArg (Int.cast (R:=ℚ)) (h.col hu P)
  unfold baA.col at hh
  rw[Int.cast_natCast,Int.cast_natCast] at hh
  exact hh
 exact le_antisymm (Polynomial.natDegree_le_of_eventually_eval_natCast_le
  (eventually_eval_affineHilbertPolynomial_nonneg P) (hd.mono (fun _ h=>h.le))).1
  (Polynomial.natDegree_le_of_eventually_eval_natCast_le
   (eventually_eval_affineHilbertPolynomial_nonneg _) (hd.mono (fun _ h=>h.ge))).1
theorem su4:Linear twist:=sx1
theorem sxT(f:W):(MvPolynomial.map rotate.toRingHom f).totalDegree=f.totalDegree:=by
 rw[totalDegree,support_map_of_injective _ rotate.toRingHom.injective,←totalDegree]
theorem sxU(F:R):(twist F).totalDegree=F.totalDegree:=
 (totalDegree_renameEquiv rev (MvPolynomial.map rotate.toRingHom F)).trans (sxT F)
theorem stc(P:Ideal R):dim P=dim (image twist P):=
 dimension su4 sxU P
abbrev part(σ:Type):=MvPolynomial.mapEquiv σ rotate
theorem stb(P:Ideal W):dim P=dim (image (part σ) P):=
 dimension (e:=part σ) (fun _=>map_C ..) sxT P
end
/- IrisEchoMultiply -/
section
variable{A B C D:System}{P:Ideal R}
theorem one:srJ twist 1 1:=by
 intro f
 rw[Submodule.mem_one,Submodule.mem_one]
 constructor
 · rintro ⟨a,ha⟩
   exact⟨rotate.symm a,twist.injective (by rw[su4,rotate.apply_symm_apply,ha])⟩
 rintro ⟨a,rfl⟩
 exact⟨rotate a,(su4 a).symm⟩
theorem srJ.back(h:srJ twist A B)(f:R)(hf:f∈B):twist.symm f∈A:=
 (h _).mp (by rw[twist.apply_symm_apply];exact hf)
theorem srJ.mul(h:srJ twist A B)(g:srJ twist C D):srJ twist (A*C) (B*D):=by
 intro f
 constructor
 · intro hf
   rw[←twist.symm_apply_apply f]
   apply Submodule.mul_induction_on (M:=B) (N:=D) (C:=fun x=>twist.symm x∈A*C) hf
   · intro x hx y hy
     rw[map_mul]
     exact Submodule.mul_mem_mul (h.back x hx) (g.back y hy)
   intro x y hx hy
   rw[map_add]
   exact Submodule.add_mem _ hx hy
 intro hf
 apply Submodule.mul_induction_on (M:=A) (N:=C) (C:=fun x=>twist x∈B*D) hf
 · intro x hx y hy
   rw[map_mul]
   exact Submodule.mul_mem_mul ((h _).mpr hx) ((g _).mpr hy)
 intro x y hx hy
 rw[map_add]
 exact Submodule.add_mem _ hx hy
theorem srJ.pow(h:srJ twist A B)(n:ℕ):srJ twist (A^n) (B^n):=by
 induction n with
 | zero=>rw[pow_zero,pow_zero];exact one
 | succ n ih=>rw[pow_succ,pow_succ];exact ih.mul h
theorem sv8{ι:Type} [Fintype ι]{U V:ι→ System}
  (h:∀i,srJ twist (U i) (V i))(d:G ι):
  srJ twist (d4m U d) (d4m V d):=by
 classical
 unfold baA.d4m
 induction (Finset.univ:Finset ι) using Finset.induction_on with
 | empty=>rw[Finset.prod_empty,Finset.prod_empty];exact one
 | @insert i s hi ih=>
  rw[Finset.prod_insert hi,Finset.prod_insert hi]
  exact((h i).pow (d i)).mul ih
def atG(f g:System→ℤ):= ∀A B,srJ twist A B→f A=g B
theorem atG.shift{f g:System→ℤ}(h:atG f g)(t:srJ twist A B):
  atG (baA.move A f) (baA.move B g):=fun _ _ s=>
 congrArg₂ (· - ·) (h _ _ (s.mul t)) (h _ _ s)
theorem base(P:Ideal R):atG (baA.col P) (baA.col (image twist P)):=
 fun _ _ t=>su4.col t P
end
/- IrisEchoMixed -/
section
variable{A B C D E H:System}{P:Ideal R}
theorem sxh:srJ twist (standard (Fin 5) Ω) (standard (Fin 5) Ω):=by
 intro f
 rw[standard,mem_restrictTotalDegree,sxU,mem_restrictTotalDegree]
theorem svp(hd:dim P=3)(h:srJ twist A D)(g:srJ twist B E)
  (t:srJ twist C H)(hl:hEW [A,B,C])(hr:hEW [D,E,H]):
  mixed P [A,B,C]=mixed (image twist P) [D,E,H]:=by
 have he:∀i,srJ twist (canon [A,B,C] i) (canon [D,E,H] i):=by
  rintro (_|i)
  · exact sxh
  change Fin 3 at i
  fin_cases i
  · exact h
  · exact g
  exact t
 obtain⟨u,hu⟩:=sxv (I:=P) (sso hl)
  (fun _ hm=>ssn hm) hd.le
 obtain⟨v,hv⟩:=sxv (I:=image twist P) (sso hr)
  (fun _ hm=>ssn hm) ((stc P).symm.trans hd).le
 have hw:=(((base P).shift h).shift g).shift t _ _ (sv8 he (u⊔v))
 unfold mixed
 exact_mod_cast ((hu _ le_sup_left).symm.trans (hw.trans (hv _ le_sup_right)))
theorem sx4(F:R):wt (fsP slots) (twist F)=wt (fsP slots) F:=by
 unfold wt
 rw[sx0,support_rename_of_injective rev.injective,
  support_map_of_injective _ rotate.toRingHom.injective,Finset.sup_image]
 apply Finset.sup_congr rfl
 intro m _
 change Finsupp.mapDomain rev m (rev 1)+2*Finsupp.mapDomain rev m (rev 2)=m 1+2*m 2
 simp only[Finsupp.mapDomain_apply_of_injective rev.injective]
theorem ssm(d w a b:ℕ):
  srJ twist (ba8 slots Ω d w ![a,b]) (ba8 slots Ω d w ![b,a]):=by
 intro f
 simp only[ba9,Fin.forall_fin_two,fy9,sx4]
 change bbh (twist f)≤d∧_∧bbf (twist f)≤b∧bbg (twist f)≤a↔
  bbh f≤d∧_∧bbf f≤a∧bbg f≤b
 rw[sx6,show bbf (twist f)=bbg f from sx2 f 4,
  show bbg (twist f)=bbf f from sx2 f 3]
 tauto
theorem jets : srJ twist «Y» «Y» := ssm _ _ _ _
theorem first:srJ twist S T:=ssm _ _ _ _
theorem second:srJ twist T S:=ssm _ _ _ _
theorem ss3(hd:dim P=3):a7k (image twist P)=a7k P:=by
 have h₁ : hEW [«Y»,S,T] := ((gdW hGD).cons geD).cons hDM
 have h₂ : hEW [«Y»,T,S] := ((gdW geD).cons hGD).cons hDM
 unfold a7k
 rw[svp hd jets first second h₁ h₂,
  ptn h₁ ((stc P).symm.trans hd).le
   ((List.Perm.swap _ _ []).cons «Y»)]
theorem ss4(hd:dim P=3):hDJ (image twist P)=ggq P:=by
 unfold hDJ ggq
 rw[svp hd jets jets second (((gdW hGD).cons hDM).cons hDM)
  (((gdW geD).cons hDM).cons hDM)]
theorem ss5(hd:dim P=3):ggq (image twist P)=hDJ P:=by
 unfold hDJ ggq
 rw[svp hd jets jets first (((gdW geD).cons hDM).cons hDM)
  (((gdW hGD).cons hDM).cons hDM)]
end
/- IrisEchoParent -/
section
variable{P:Ideal R}
theorem suK(f:lI2):pxe (part _ f)=twist (pxe f):=by
 change rename _ (MvPolynomial.map rotate.toRingHom f) =
  twist (rename _ f)
 rw[sx0,map_rename,rename_rename]
 congr 2
 funext i
 fin_cases i<;>rfl
theorem suL(P:Ideal R):psN (image twist P)=image (part (Fin 3)) (psN P):=by
 ext f
 obtain⟨f,rfl⟩:=(part (Fin 3)).surjective f
 rw[mem_image]
 change pxe (part _ f)∈image twist P↔pxe f∈P
 rw[suK,mem_image]
abbrev flip:Equiv.Perm (Fin 2):=Equiv.swap 0 1
theorem swW(f:MvPolynomial (Fin 2) Ω):
  rename (rqv slots) (rename flip (part _ f)) =
   twist (rename (rqv slots) f):=by
 change rename _ (rename _ (MvPolynomial.map rotate.toRingHom f)) =
  twist (rename _ f)
 rw[sx0,map_rename,rename_rename,rename_rename]
 congr 2
 funext i
 fin_cases i<;>rfl
theorem swX(hp:lWr P= ⊥):lWr (image twist P)= ⊥ := by
 apply bot_unique
 intro f hf
 obtain⟨u,rfl⟩:=(renameEquiv Ω flip).surjective f
 obtain⟨f,rfl⟩:=(part (Fin 2)).surjective u
 change rename _ (rename flip (part _ f))∈image twist P at hf
 rw[swW,mem_image] at hf
 have hz:f∈lWr P:=hf
 rw[hp,Ideal.mem_bot] at hz
 rw[Ideal.mem_bot,hz,map_zero,map_zero]
theorem sx3(i:Fin 5)(f:R):
  pderiv (rev i) (twist f)=twist (pderiv i f):=by
 rw[sx0,sx0,pderiv_rename rev.injective,pderiv_map]
theorem parent(hp:Parent P false):Parent (image twist P) false:=by
 refine⟨hp.prime.comap _,(stc P).symm.trans hp.size,swX hp.dGM,?_,?_,?_⟩
 · intro a ha
   obtain⟨b,rfl⟩:=rotate.surjective a
   apply hp.value b
   rw[←mem_image twist P,map_sub,sx1,sx5]
   exact ha
 · rw[suL,←stb]
   exact hp.jets
 obtain⟨f,hf,hh⟩:psy P:=hp.asH
 change psy _
 refine⟨twist f,(mem_image _ _ _).mpr hf,?_⟩
 rw[←mem_image twist P,←mem_image twist P,←sx3,←sx3] at hh
 exact hh.symm
end
section
variable{P:Ideal R}{F:R}{H:Raw}{x y a d:ℕ}
local notation "v" => MvPolynomial.X
/- IrisEchoCyl -/
section
theorem sxN(hf:bbg F=0):∃f,nUE.incl Ω 4 f=F:=by
 apply exists_rename_eq_of_vars_subset_range F Fin.castSucc (Fin.castSucc_injective 4)
 intro i hi
 have h:i≠4:=by rintro rfl;exact(mem_vars_iff_degreeOf_ne_zero.mp hi) hf
 exact⟨i.castPred (by exact h),by simp⟩
theorem syf{P:Ideal R}(hf:bbg F=0):
  F∈RingHom.ker (nUE.rOO (nUE.base P))↔F∈P:=by
 obtain⟨f,rfl⟩:=sxN hf
 change f∈nUE.base (RingHom.ker (nUE.rOO (nUE.base P)))↔f∈nUE.base P
 rw[nUE.rOP]
theorem swl(u:ajh H x y a 0):
  bbg (bb4 H)=0∧bbg (bb4 (Flow.slope H))=0 ∧
   bbg (bb4 (Flow.move H))=0:=by
 have hv {G:Raw} {m n:ℕ} (w:ajh G m n a 0):degreeOf 4 G=0:=
  Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun i hi=>(w i hi).2.2.2.2)
 have hD:degreeOf 4 (Flow.slope H)=0:=by
  rw[Flow.slope,two_mul]
  exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans
   (max_le (hv u.vertical).le (hv u.vertical).le))
 simp only[bbg,bca]
 refine⟨hv u,hD,?_⟩
 rw[Flow.move]
 apply Nat.eq_zero_of_le_zero
 exact(degreeOf_add_le ..).trans (max_le (hv u.aaE).le
  ((degreeOf_mul_le ..).trans (by rw[hD,degreeOf_X_of_ne (by decide:(4:Fin 5)≠2)])))
theorem syd(p:baC P F d)(b:bay P F H)(hb:bbg F=0):
  P≤RingHom.ker (nUE.rOO (nUE.base P)):=by
 let J:=RingHom.ker (nUE.rOO (nUE.base P))
 have hp:(nUE.base P).IsPrime:=b.graph.prime.comap _
 have hj:J.IsPrime:=RingHom.ker_isPrime _
 obtain⟨hu,hd,hm⟩:=swl (show ajh H _ _ _ 0 by simpa only[hb] using b.lift.fits p.free)
 intro f hf
 obtain⟨n,A,B,he⟩:=b.graph.ab6 hf
 have hh:f*(bb4 (Flow.slope H))^n∈J:=by
  rw[←map_pow,he]
  exact J.add_mem (J.mul_mem_left A ((syf hm).mpr b.graph.law))
   (J.mul_mem_left B ((syf hu).mpr b.graph.main))
 exact(hj.mem_or_mem hh).resolve_right
  (fun h=>b.graph.akE ((syf hd).mp (hj.mem_of_pow_mem n h)))
theorem aoV(h:Parent P false)(p:baC P F d)(b:bay P F H)
  (hb:bbg F=0):dim (nUE.base P)=2:=by
 have hp:(nUE.base P).IsPrime:=h.prime.comap _
 have hj:=RingHom.ker_isPrime (nUE.rOO (nUE.base P))
 have hd:=nUE.fQz h.prime
 have he:=h.size
 by_contra hn
 have hu:=hJX h.prime hj.ne_top (syd p b hb)
  (by rw[nUE.rOR hp];omega)
 have ht:v 4∈P:=by
  rw[hu,RingHom.mem_ker,nUE.rOS]
  change Polynomial.eval 0 (nUE.ga6 _ (v (Fin.last 4)))=0
  rw[nUE.rOW,Polynomial.eval_X]
 have h₀:v 1∈lWr P:=by rw[lWr,Ideal.mem_comap,rename_X];exact ht
 rw[h.dGM,Ideal.mem_bot] at h₀
 exact MvPolynomial.X_ne_zero _ h₀
end
/- IrisEchoSamples -/
section
abbrev Four:=MvPolynomial (Fin 4) Ω
abbrev suP:=nUE.incl Ω 3
abbrev stZ:=nUE.incl Ω 4
theorem compose:stZ.comp suP=pxe:=by
 ext i
 simp only[AlgHom.comp_apply,stZ,suP,nUE.incl,pxe,rename_X]
 fin_cases i<;>rfl
theorem twice(P:Ideal R):nUE.base (nUE.base P)=psN P:=by
 ext f
 change stZ.comp suP f∈P↔pxe f∈P
 rw[compose]
theorem expand(u:R):
  u= ∑i∈(nUE.roll Ω 4 u).support,stZ ((nUE.roll Ω 4 u).coeff i)*v 4^i:=by
 apply(nUE.roll Ω 4).injective
 rw[map_sum]
 have ht:nUE.roll Ω 4 (v 4)=Polynomial.X:=nUE.rPu
 simp only[map_mul,map_pow,ht,stZ,nUE.incl,nUE.rPx]
 exact Polynomial.as_sum_support_C_mul_X_pow _
theorem svJ(u:Four):bbg (stZ u)=0:=by
 by_contra hn
 obtain⟨i,_,he⟩:=mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hn)
 fin_cases i<;>revert he<;>decide
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{c:Phase}
theorem afs(hp:Parent P false)(hd:dim (nUE.base P)=2)
  (p:gc8 g s t h)(q:gdb c h)(hs:Γ⊆t)(hΓ:On g s P Γ):
  On g s (image twist P) Γ:=by
 intro z hz u hu
 obtain⟨u,rfl⟩:=twist.surjective u
 rw[mem_image] at hu
 have hc:=nUE.rO4 hp.prime (by rw[hp.size,hd];decide)
 have hv:=(nUE.rO3 u).mp (show u∈nUE.cyl (nUE.base P) by rw[hc];exact hu)
 rw[expand u,map_sum,map_sum]
 apply Finset.sum_eq_zero
 intro i _
 rw[map_mul,map_mul,l4p p ⟨q.low,q.high⟩ (hs hz) _ (svJ _),hΓ z hz _ (hv i),map_zero,zero_mul]
end
/- IrisEchoFloor -/
section
theorem sxZ(A:Submodule Ω lI2):
  carry stZ (carry suP A)=suI A:=by
 rw[carry,carry,←Submodule.map_comp,suI,carry,←compose]
 rfl
theorem floor(hp:Parent P false)(hd:dim (nUE.base P)=2)
  {f:lI2}{b:ℕ}(j:m7k P f b a):
  ¬ rOK suP (nUE.base P) (a+1) 3:=by
 intro h
 have hc:(nUE.base P).IsPrime:=hp.prime.comap _
 have he:dim (nUE.base P)=dim ((nUE.base P).comap suP):=by
  change _=dim (nUE.base (nUE.base P))
  rw[twice,hd]
  exact(show dim (psN P)=2 from hp.jets).symm
 obtain⟨d,hu,hq⟩:=rPq hc suP he h
 let A:=standard (Fin 3) Ω
 let B:=carry suP A
 let D:=suI A
 have ha:amg A:=ptD ..
 have hb:amg B:=rOX _ ha
 have hD:amg D:=rOX _ ha
 have ht:=hq [A,A] (((show hEW [] by simp[hEW]).cons ha).cons ha) (by rw[←he,hd];exact le_rfl)
 change mixed (nUE.base P) [B,B]=(d:ℚ)*mixed (nUE.base (nUE.base P)) [A,A] at ht
 rw[twice] at ht
 have hm:=nUE.ao2 hp.prime (by rw[hd,hp.size])
  (((show hEW [] by simp[hEW]).cons hb).cons hb) (show dim (nUE.base P)≤2 from hd.le)
 change mixed (nUE.base P) [B,B]≤mixed P [nUE.ray Ω 4,
  carry stZ (carry suP A),carry stZ (carry suP A)] at hm
 have hr:nUE.ray Ω 4=T:=ps9.symm
 rw[ht,hr,sxZ,
  ptn (I:=P) ((hDS hD hD).cons hGD) hp.size.le
   ((List.Perm.swap _ _ [D]).trans ((List.Perm.swap _ _ []).cons D)),
  j.second _ _ ha ha] at hm
 have hh:=pta (hp.prime.comap pxe).ne_top ha (ptC _ _)
 change 0<deg (psN P) A at hh
 rw[deg,show dim (psN P)=2 from hp.jets] at hh
 have hl:a<d:=hu
 exact(mul_lt_mul_of_pos_right (Nat.cast_lt (α:=ℚ) |>.mpr hl) hh).not_ge hm
end
/- IrisEchoRelation -/
section
open Finset
variable{r:Fin (a+1)→lI2}
def test(r:Fin (a+1)→lI2)(j:Fin 5):=
 ∑i,pxe (r i)*v j^i.val
theorem stI(hp:Parent P false)(hd:dim (nUE.base P)=2)
  {f:lI2}{b:ℕ}(j:m7k P f b a):
  ∃r:Fin (a+1)→lI2,test r 3∈P∧ ∃i,r i∉psN P:=by
 have h:=floor hp hd j
 unfold rOK at h
 push Not at h
 obtain⟨r,hr,i,hi⟩:=h
 refine⟨r,?_,i,?_⟩
 · change stZ _∈P at hr
   rw[map_sum] at hr
   simpa only[test,map_mul,map_pow,←AlgHom.comp_apply,compose,
    show stZ (v 3)=v 3 from rename_X ..] using hr
 change r i∉nUE.base (nUE.base P) at hi
 rwa[twice] at hi
theorem su0(r:Fin (a+1)→lI2)(i:Fin (a+1)):
  (nUE.roll Ω 4 (test r 4)).coeff i.val=suP (r i):=by
 have hx:nUE.roll Ω 4 (v 4)=Polynomial.X:=nUE.rPu
 have hh (u:lI2):nUE.roll Ω 4 (pxe u)=Polynomial.C (suP u):=by
  rw[←compose,AlgHom.comp_apply,stZ,nUE.incl,nUE.rPx]
 simp only[test,map_sum,map_mul,map_pow,hx,hh,Polynomial.finsetSum_coeff,
  Polynomial.coeff_C_mul_X_pow]
 rw[sum_eq_single i]
 · simp
 · intro j _ he
   simp[Fin.val_ne_of_ne he,Fin.val_ne_of_ne he.symm]
 simp
theorem independent(hp:Parent P false)(hd:dim (nUE.base P)=2)
  (h:∃i,r i∉psN P):test r 4∉P:=by
 intro hu
 rw[←nUE.rO4 hp.prime (by rw[hp.size,hd];decide),nUE.rO3] at hu
 obtain⟨i,hi⟩:=h
 rw[←twice] at hi
 exact hi (by change suP (r i)∈nUE.base P;simpa only[su0] using hu i.val)
theorem sxD(r:Fin (a+1)→lI2)(j:Fin 5):
  twist (test r j)=test (part _ ∘ r) (rev j):=by
 simp only[test,map_sum,map_mul,map_pow,sx5,Function.comp_apply,suK]
end
/- IrisEchoSeparate -/
section
variable{Q:Ideal R}
theorem separate(hp:Parent P false)(hq:Parent Q false)
  (he:psN P≠psN Q)(i:Fin 5)(a:ℕ):
  ∃r:Fin (a+1)→lI2,test r i∈P∧test r i∉Q:=by
 have hn:¬ psN P≤psN Q:=fun h=>he (hJX
  (hp.prime.comap pxe) (hq.prime.comap pxe).ne_top h
  ((show dim (psN P)=2 from hp.jets).trans
   (show dim (psN Q)=2 from hq.jets).symm).le)
 obtain⟨f,hf,hh⟩:=Set.not_subset.mp (show ¬ (psN P:Set lI2)⊆psN Q from hn)
 refine⟨fun k=>if k=0 then f else 0,?_⟩
 have ht:test (a:=a) (fun k=>if k=0 then f else 0) i=pxe f:=by
  unfold test
  rw[Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp[hj]
  simp
 rw[ht]
 exact⟨hf,hh⟩
theorem svM(hp:Parent P false)(hd:dim (nUE.base P)=2)
  {f:lI2}{b:ℕ}(j:m7k P f b a):
  (∃r:Fin (a+1)→lI2,test r 3∈P∧test r 3∉image twist P) ∧
  (∃r:Fin (a+1)→lI2,test r 4∈image twist P∧test r 4∉P):=by
 by_cases he:psN P=psN (image twist P)
 · obtain⟨r,hr,i,hi⟩:=stI hp hd j
   constructor
   · let w:=(part (Fin 3)).symm ∘ r
     have hw:test r 3=twist (test w 4):=by
      rw[sxD,show part _ ∘ w=r by funext k;exact(part _).apply_symm_apply _]
      rfl
     refine⟨r,hr,?_⟩
     rw[hw,mem_image]
     apply independent hp hd
     refine⟨i,fun h=>hi ?_⟩
     rw[he,suL]
     exact h
   refine⟨part _ ∘ r,?_,independent hp hd ⟨i,?_⟩⟩
   · rw[show(4:Fin 5)=rev 3 by decide,←sxD,mem_image]
     exact hr
   rw[he,suL,Function.comp_apply,mem_image]
   exact hi
 exact⟨separate hp (parent hp) he _ _,separate (parent hp) hp (Ne.symm he) _ _⟩
end
/- IrisEchoCharge -/
section
variable{A:System}{i:Fin 5}
theorem suJ(f:lI2){n:ℕ}
  (hn:wt (fsQ slots) (pxe f)+wt (fsP slots) (pxe f)≤n):
  pxe f ∈ «Y»^n := by
 rw [«Y»,show 28896=2*14448 from rfl,hJg slots (by decide : 2*14448 ≤ 88024),
  ba9 slots]
 refine⟨by omega,by omega,fun i=> ?_⟩
 rw[fy9]
 fin_cases i
 · exact(nkx f).1.le.trans (Nat.zero_le _)
 exact(nkx f).2.le.trans (Nat.zero_le _)
theorem sxC(r:Fin (a+1)→lI2)(h:amg A)(hi:v i∈A):
  ∃ n : ℕ, test r i ∈ «Y»^n * A^a := by
 let u (j:Fin (a+1)):=wt (fsQ slots) (pxe (r j))+wt (fsP slots) (pxe (r j))
 refine⟨Finset.univ.sup u,Submodule.sum_mem _ (fun j hj=> ?_)⟩
 exact Submodule.mul_mem_mul (suJ _ (Finset.le_sup (f:=u) hj))
  (ifG h.1 (show j.val≤a from Nat.le_of_lt_succ j.isLt) (A.pow_mem_pow hi _))
theorem stK(hp:Parent P false)(hz:hDJ P=0)(n a:ℕ):
  mixed P [«Y»^n*T^a,«Y»,S] = a*(a7k P*88024) := by
 have h:=hDS hDM geD
 rw[ptm h hp.size.le (hDM.pow n) (hGD.pow a),
  hJv h hp.size.le hDM,hJv h hp.size.le hGD,
  ptn (h.cons hGD) hp.size.le
   ((List.Perm.swap _ _ [S]).trans ((List.Perm.swap _ _ []).cons «Y»))]
 unfold a7k
 unfold hDJ at hz
 exact by rw[(div_eq_zero_iff.mp hz).resolve_right (by norm_num)];ring
theorem stL(hp:Parent P false)(hz:ggq P=0)(n a:ℕ):
  mixed P [«Y»^n*S^a,«Y»,T] = a*(a7k P*88024) := by
 have h:=hDS hDM hGD
 rw[ptm h hp.size.le (hDM.pow n) (geD.pow a),
  hJv h hp.size.le hDM,hJv h hp.size.le geD,
  ptn (h.cons geD) hp.size.le (List.Perm.swap _ _ [T])]
 unfold a7k
 unfold ggq at hz
 exact by rw[(div_eq_zero_iff.mp hz).resolve_right (by norm_num)];ring
end
section
open Finset
open scoped Classical
/- IrisEchoList -/
section
variable{L:List (Ideal R)}{U:Finset (Ideal R)}{A B:System}{y:ℚ}
theorem sxp{ι:Type}{s:List ι}{t:Finset ι}{f:ι→ℚ}
  (h:∀i∈t,i∈s)(hn:∀i∈s,0≤f i):
  ∑i∈t,f i≤(s.map f).sum:=by
 induction s generalizing t with
 | nil=>
  have:t= ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi=>by simpa using h i hi)
  simp[this]
 | cons i s ih=>
  have ht:∀j∈s,0≤f j:=fun j hj=>hn _ (List.mem_cons_of_mem i hj)
  rw[List.map_cons,List.sum_cons]
  by_cases hi:i∈t
  · rw[←add_sum_erase t _ hi]
    apply add_le_add (le_refl _) (ih _ ht)
    intro j hj
    have hh:=mem_erase.mp hj
    exact(List.mem_cons.mp (h _ hh.2)).resolve_left hh.1
  refine le_trans (ih ?_ ht) (le_add_of_nonneg_left (hn i (by simp)))
  intro j hj
  exact(List.mem_cons.mp (h _ hj)).resolve_left (by rintro rfl;exact hi hj)
theorem su6(q:Divisor P F 2 L)(ht:∀C∈U,C∈L)
  (ha:amg A)(hb:amg B)(hf:F∈B)
  (he : mixed P [B,«Y»,A] = y*(a7k P*88024)) :
  (∑ C ∈ U, mixed C [«Y»,A]/88024) ≤ y*a7k P := by
 have h := (sxp ht (f:=fun C => mixed C [«Y»,A]) (fun C h =>
  gdM (hDS hDM ha) (q.has C h).2.2.2.le)).trans
   (q.ptj _ _ (hDS hDM ha) rfl hb hf)
 rw[he] at h
 rw[←Finset.sum_div]
 linarith only[h]
def bg6(P Q M:Ideal R):Prop:=M.IsPrime∧P⊔Q≤M∧2≤dim M
theorem ssq{Q M:Ideal R}(hp:Parent P false)(q:Divisor P F 2 L)
  (he:F∈Q)(hn:F∉P)(hh:bg6 P Q M):
  M∈L:=by
 obtain⟨hm,hl,hd⟩:=hh
 obtain⟨h₁,h₂⟩:=sup_le_iff.mp hl
 apply q.full M hm h₁ (h₂ he)
 have hu:¬ 3≤dim M:=fun h=>
  hn ((hJX hp.prime hm.ne_top h₁ (hp.size.le.trans h)) ▸ h₂ he)
 omega
end
/- IrisEchoLedger -/
section
structure dRW(P Q:Ideal R) (u:ℕ) (U:Finset (Ideal R)):Prop where
 has:∀M∈U,M.IsPrime∧P⊔Q≤M∧dim M=2
 all:∀M,bg6 P Q M→M∈U
 left: ∑M∈U,hFY M≤u*a7k P
 right: ∑M∈U,hF3 M≤u*a7k P
theorem d4M(hp:Parent P false)(hd:dim (nUE.base P)=2)
  (hi:hDJ P=0){f:lI2}{b:ℕ}(j:m7k P f b a):
  ∃U,dRW P (image twist P) a U:=by
 obtain⟨⟨u,hu,hu'⟩,w,hw,hw'⟩:=svM hp hd j
 have hq:=parent hp
 obtain⟨L,hL⟩:=gds hp.prime hw' (show dim P=2+1 from hp.size)
 obtain⟨K,hK⟩:=gds hq.prime hu' (show dim (image twist P)=2+1 from hq.size)
 let U:=L.toFinset ∩ K.toFinset
 have h₀ (M:Ideal R):M∈U↔M∈L∧M∈K:=by simp[U]
 refine⟨U,?_,?_,?_,?_⟩
 · intro M hm
   obtain⟨h,h'⟩:=(h₀ _).mp hm
   obtain⟨h₁,h₂,_,h₄⟩:=hL.has _ h
   exact⟨h₁,sup_le h₂ (hK.has _ h').2.1,h₄⟩
 · intro M hm
   have hn:bg6 (image twist P) P M:=by rwa[bg6,sup_comm]
   exact(h₀ _).mpr ⟨ssq hp hL hw hw' hm,ssq hq hK hu hu' hn⟩
 · obtain⟨n,hn⟩:=sxC w hGD
    (show v 4∈T by rw[ps9];exact m7W _)
   exact su6 hL (fun M hm=>((h₀ M).mp hm).1) geD
    ((hDM.pow n).mul (hGD.pow a)) hn (stK hp hi n a)
 obtain⟨n,hn⟩:=sxC u geD
  (show v 3∈S by rw[rOM];exact m7W _)
 have ht:=su6 hK (fun M (hm:M∈U)=>((h₀ M).mp hm).2) hGD
  ((hDM.pow n).mul (geD.pow a)) hn (stL hq ((ss5 hp.size).trans hi) n a)
 rw[ss3 hp.size] at ht
 exact ht
end
end
section
variable{M:Ideal R}
/- IrisEchoBranch -/
section
theorem ssX(J:Ideal Four)(h:J.IsPrime)(n:ℕ):
  v 3^n-v 4∉nUE.cyl J:=by
 intro hn
 have hh:nUE.ga6 J (v 3^n-v 4)=0:=hn
 have h₀:(v 3:R)=stZ (v 3):=by rw[stZ,nUE.incl,rename_X];rfl
 have h₁:nUE.ga6 J (v 4)=Polynomial.X:=nUE.rOW _
 rw[map_sub,map_pow,h₀,nUE.rOU,h₁,sub_eq_zero,←map_pow] at hh
 exact Polynomial.X_ne_C _ hh.symm
theorem stT(hp:Parent P false)(hd:dim (nUE.base P)=2)(hm:M.IsPrime)
  (hl:P≤M)(hs:dim M=2)(hg:geN∈M)
  (f:R)(hf:bbg f=0):f∈M↔f∈P:=by
 have hh:(nUE.base M).IsPrime:=hm.comap _
 have hu:dim M≤dim (nUE.base M):=by
  by_contra! he
  exact ssX _ hh bb9 ((nUE.rO4 hm he).symm ▸ hg)
 obtain⟨g,rfl⟩:=sxN hf
 change g∈nUE.base M↔g∈nUE.base P
 rw[hJX (I:=nUE.base P) (hp.prime.comap _) hh.ne_top
  (show nUE.base P≤nUE.base M from fun _ h=>hl h) (by omega)]
theorem swo(hp:Parent P false)(hd:dim (nUE.base P)=2)(hm:M.IsPrime)
  (hl:P≤M)(hs:dim M=2)(hg:geN∈M)
  (p:baC P F d)(hb:bbg F=0):Branch M F∧gdy M 3:=by
 have hw:=stT hp hd hm hl hs hg
 refine⟨⟨p.prime,p.free,hb,fun f h h'=>(hw f h').trans (p.test f h)⟩,?_⟩
 intro c hc
 apply geO hp.dGM c
 exact(hw _ (by
  apply Nat.eq_zero_of_le_zero
  exact(degreeOf_sub_le ..).trans (max_le (degreeOf_X_of_ne Dp).le
   (degreeOf_C ..).le))).mp hc
end
/- IrisEchoNotGraph -/
section
theorem sta(p:baC P F d)(ha:1≤bbf F)(hb:bbg F=0):
  twist F∉P:=by
 intro hm
 have hw:MvPolynomial.degreeOf 2 (twist F)=0:=(sx2 F 2).trans p.free
 have ht:bbf (twist F)=0:=(sx2 F 4).trans hb
 have e:=(p.test _ hw).mp hm
 have hh:=syc 3 e ((map_ne_zero_iff _ twist.injective).mpr p.prime.ne_zero)
 exact(not_le_of_gt ha) ((show bbf F≤bbf (twist F) from hh).trans_eq ht)
theorem stt(hp:Parent P false)(p:baC P F d)
  (ha:1≤bbf F)(hb:bbg F=0)
  (hm:M.IsPrime)(hl:P≤M)(hz:twist F∈M)(hs:dim M=2):
  mixed M [frame 1 1,T]≤bbh F*((d:ℚ)*bbf F):=by
 have hw:MvPolynomial.degreeOf 2 (twist F)=0:=(sx2 F 2).trans p.free
 have ht:bbf (twist F)=0:=(sx2 F 4).trans hb
 have hu:bbi (twist F)=bbi F:=sx2 F 1
 have hh:=sw6 (sx6 F).le (hu.le.trans p.xy) hw ht.le
  (show bbg (twist F)≤bbf F from (sx2 F 3).le)
 have he:=hDS (gdo 1 1) hGD
 apply(m7F hp.prime hp.size (sta p ha hb) hm hs
  hl hz
  he rfl (gdZ ..) hh).trans
 rw[rQM he hp.size.le le_rfl,reverse_zero hp (gdo ..),p.second]
 simp
theorem azp(hp:Parent P false)(hd:dim (nUE.base P)=2)
  (hv:dim (ggH P)=3)(p:baC P F d)
  (ha:1≤bbf F)(hb:bbg F=0)(hx:(bbh F:ℚ)*ggq P≤570000000)
  (hm:M.IsPrime)(hl:P≤M)(hz:twist F∈M)(hs:dim M=2):
  geN∉M:=by
 intro hg
 obtain⟨b,h₀⟩:=swo hp hd hm hl hs hg p hb
 have hu:=(b.lower hm hs h₀ (show v 3^bb9-v 4∈M from hg)
  Dp).trans (stt hp p ha hb hm hl hz hs)
 have hh:=(mul_le_mul_of_nonneg_left (p.h5y hp.prime hp.size hv)
  (Nat.cast_nonneg (bbh F))).trans hx
 norm_num[bb9,θ] at hh hu
 linarith only[hu,hh]
end
end
/- IrisEchoSeed -/
section
variable{M J:Ideal R}{L:List (Ideal R)}
theorem suj(hp:Parent P false)(k:Divisor P geN 2 L)
  (hm:M∈L){A:System}(ha:amg A):mixed M [A,S]≤mixed P [A,S,T]:=by
 rw[←geJ hp.prime hp.size (geO hp.dGM) ha]
 exact(Geo.qq3 (f:=fun J=>mixed J [A,S]) hm (fun J hj=>
  gdr (k.has J hj).2.2.2.le ha geD)).trans (gbn k hp.size ha geD)
theorem sul(p:baC P F 1):
  put Ω bb9 (twist F)∈aBV (bbh F) (bbi F)
   (bbf (put Ω bb9 (twist F))) 0:=by
 apply sw6 ((swi _ _).trans (sx6 F).le)
  ((swf (by decide:(1:Fin 5)<3) _ _).trans (sx2 F 1).le)
  _ le_rfl (swg ..).le
 exact Nat.eq_zero_of_le_zero ((swf (by decide:(2:Fin 5)<3) _ _).trans
  ((sx2 F 2).trans p.free).le)
theorem su3(hp:Parent P false)(p:baC P F 1)(k:Divisor P geN 2 L)
  (hm:M∈L)(hj:J.IsPrime)(hd:dim J=1)(hl:M≤J)(hz:twist F∈J)
  (hs:gdy M 3)(hu:twist F∉M):
  gdJ J≤Plane.area (bbh F) (bbi F):=by
 obtain⟨hi,_,he,h₂⟩:=k.has M hm
 have he':v 3^bb9-v 4∈M:=he
 have hh:=m7F hi h₂ (show put Ω bb9 (twist F)∉M from
  fun h=>hu ((swh he' _).mp h)) hj hd hl ((swh (hl he') _).mpr hz)
  (gdW geD) rfl (gdZ ..) (sul p)
 rw[rQM (gdW geD) h₂.le p.xy,rY0 hi h₂ hs,Nat.cast_zero] at hh
 have hx:=(suj hp k hm (gdo 1 1)).trans_eq p.total
 have hy:=(suj hp k hm gdi).trans_eq p.value
 have h₀:(bbi F:ℚ)≤bbh F:=by exact_mod_cast p.xy
 unfold gdJ Plane.area
 norm_num at hx hy
 linarith only[hh,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (bbi F)),
  mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr h₀)]
end
/- IrisEchoData -/
section
structure Data(P:Ideal R) (F:R):Prop where
 host:Parent P false
 base:dim (nUE.base P)=2
 plane:dim (ggH P)=3
 law:baC P F 1
 first:1≤bbf F
 second:bbg F=0
 slope:1≤bbi F
 small:bbh F≤2100
 budget:(bbh F:ℚ)*ggq P≤570000000
variable{J M:Ideal R}
theorem Data.proper(e:Data P F)(hm:M.IsPrime)(hl:P⊔image twist P≤M)
  (hs:dim M=2):geN∉M:=
 azp e.host e.base e.plane e.law e.first e.second e.budget hm (sup_le_iff.mp hl).1
  ((sup_le_iff.mp hl).2 ((mem_image _ _ _).mpr e.law.mem)) hs
theorem Data.horizontal(e:Data P F)(hj:J.IsPrime)(hd:dim J=1)
  (hl:P⊔image twist P≤J)(he:geN∈J):
  (∃M,M.IsPrime∧gdy M 3∧Branch M F∧M≤J) ∧
   gdJ J≤Plane.area (bbh F) (bbi F)∧gdJ J<bb9:=by
 obtain⟨L,hL⟩:=gds e.host.prime (ggA e.host.dGM)
  (show dim P=2+1 from e.host.size)
 obtain⟨M,hm,h₀⟩:=stg hL e.host.prime e.host.size (ggA e.host.dGM) hj
  (sup_le_iff.mp hl).1 he
 obtain⟨hp,hu,hg,hs⟩:=hL.has M hm
 obtain⟨b,h⟩:=swo e.host e.base hp hu hs hg e.law e.second
 have hn:twist F∉M:=fun hz=>
  azp e.host e.base e.plane e.law e.first e.second e.budget hp hu hz hs hg
 have hh:=su3 e.host e.law hL hm hj hd h₀
  ((sup_le_iff.mp hl).2 ((mem_image _ _ _).mpr e.law.mem)) h hn
 refine⟨⟨M,hp,h,b,h₀⟩,hh,hh.trans_lt ?_⟩
 have hx:(bbh F:ℚ)≤2100:=by exact_mod_cast e.small
 have hy:(bbi F:ℚ)≤2100:=by exact_mod_cast e.law.xy.trans e.small
 norm_num[bb9,Plane.area]
 linarith only[sq_nonneg (bbi F:ℚ),mul_le_mul hx hy (Nat.cast_nonneg _) (by norm_num)]
theorem Data.agx(e:Data P F):Plane.fee θ (bbh F) (bbi F)≤a7k P:=by
 simpa only[Plane.fee,Nat.cast_one,one_mul] using e.law.svg e.host.size
end
/- IrisEchoRoom -/
section
theorem Data.one(e:Data P F):1≤a7k P:=e.law.one_le e.host.size e.slope
theorem Data.agE(e:Data P F){n:ℚ}(hn:n≤Plane.area (bbh F) (bbi F)):
  Plane.Room θ (bbh F) (bbi F) n ((Plane.fee θ (bbh F) (bbi F))/Plane.a θ):=by
 have hx:=Nat.cast_nonneg (α:=ℚ) (bbh F)
 have hy:=Nat.cast_nonneg (α:=ℚ) (bbi F)
 have hv:(bbi F:ℚ)≤bbh F:=by exact_mod_cast e.law.xy
 have hf:=hy.trans (Dual.slope.gdq hv)
 have hp:=Dual.slope.ap
 have hd:(Plane.fee θ (bbh F) (bbi F))≤(Plane.fee θ (bbh F) (bbi F))/Plane.a θ*Plane.a θ:=le_of_eq (div_mul_cancel₀ _ hp.ne').symm
 refine⟨Dual.slope.horizontal hx hy hd,Dual.slope.vertical hv hy hd,?_,?_⟩
 · apply le_of_mul_le_mul_right _ hp
   linarith only[Plane.rP9 θ (bbh F) (bbi F),
    mul_le_mul_of_nonneg_right hd hf,mul_le_mul_of_nonneg_right hn hp.le,
    mul_nonneg hx hp.le,mul_nonneg hy hp.le]
 intro _
 apply le_of_mul_le_mul_right _ hp
 linarith only[Dual.slope.sr7 hx hy,mul_le_mul_of_nonneg_right hd hx,
  mul_le_mul_of_nonneg_right hn hp.le,mul_nonneg hx hp.le]
theorem Data.allowed(e:Data P F):1≤(Plane.fee θ (bbh F) (bbi F))/Plane.a θ:=by
 rw[le_div_iff₀ Dual.slope.ap,one_mul]
 have hh:(1:ℚ)≤bbi F:=by exact_mod_cast e.slope
 have hx:(bbi F:ℚ)≤bbh F:=by exact_mod_cast e.law.xy
 exact Dual.slope.rP7.trans (Dual.slope.lt.le.trans (hh.trans (Dual.slope.gdq hx)))
theorem Data.rate(e:Data P F){c:Phase}(hl:(c.L:ℚ)≤c.L₂*Plane.a θ):
  a5d (c.L₂*a7k P)≤a5d (c.L*((Plane.fee θ (bbh F) (bbi F))/Plane.a θ)):=by
 apply m7e
 rw[←mul_div_assoc,div_le_iff₀ Dual.slope.ap]
 have ht:=mul_le_mul_of_nonneg_left e.agx (Nat.cast_nonneg (α:=ℚ) c.L)
 linarith only[ht,mul_le_mul_of_nonneg_right hl ((by norm_num:(0:ℚ)≤1).trans e.one)]
end
/- IrisEchoPrice -/
section
open Module
variable{J:Ideal R}{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{c:Phase}
theorem Data.line(e:Data P F)(hj:J.IsPrime)(hd:dim J=1)
  (hl:P⊔image twist P≤J)(he:geN∈J)
  (hs:gdy J 3)(hu:gdy J 0)
  (hz:On g s J Γ)(pk:gc8 g s t h)(ht:gdb c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ):
  a5d (c.L₂*a7k P)*Γ.card≤(Plane.fee θ (bbh F) (bbi F))/Plane.a θ*hGH J:=by
 obtain⟨⟨M,hm,h₀,b,h₁⟩,hn,hp⟩:=e.horizontal hj hd hl he
 obtain⟨A,hA,hy,hx,ha⟩:=b.over hm h₀
 apply gd4 hj hd hs
 intro E _ _ _ _ _ f hf
 apply gd4 (show(apx true J).IsPrime from hj.comap _)
  (gdT hj hd hs true) (gdV hs true)
 intro E' _ _ _ _ _ f' hf'
 have hr:Plane.Room θ (Plane.total A) A.natDegree (finrank (Generic 1) E')
   ((Plane.fee θ (bbh F) (bbi F))/Plane.a θ):=by
  rw[hx,hy,←hf'.degree]
  exact e.agE ((gdK hj hd hs true).trans hn)
 obtain⟨l,w,hL,hW,hfit⟩:=hr.span hA (hf'.mMP (h₁ b.mem) b.free ha)
  (by rw[hy];exact e.slope) (hf'.m7E he)
 have htop:afd f' (max 1 l) w= ⊤ :=
  top_unique (hfit.ge.trans ((m7M f').trans (qq2 (le_max_right _ _) le_rfl)))
 refine(mul_le_mul_of_nonneg_right (e.rate hw) (Nat.cast_nonneg _)).trans
  (hf.rQm hd.le hu hz pk ht hΓ hp (le_max_left _ _) ?_ ?_ hf' htop)
 · rw[Nat.cast_max,Nat.cast_one]
   exact max_le e.allowed hL
 norm_num[θ] at hW ⊢
 linarith only[hW]
end
/- IrisEchoSpot -/
section
theorem st4(f:Four)(a:Fin 4 →₀ ℕ)(ha:a∈f.support):
  a 0+a 1+a 2≤bbh (stZ f):=by
 have he:Finsupp.mapDomain Fin.castSucc a∈(stZ f).support:=by
  rw[stZ,nUE.incl,support_rename_of_injective (Fin.castSucc_injective 4)]
  exact Finset.mem_image.mpr ⟨a,ha,rfl⟩
 have hh:=Finset.le_sup (f:=fsQ slots) he
 change Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 0) +
  Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 1) +
  Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 2)≤_ at hh
 simp only[Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4)] at hh
 exact hh
theorem sr6(f:Four)(i:ℕ)(hw:degreeOf 2 (stZ f)=0):
  degreeOf 2 (pxe ((nUE.roll Ω 3 f).coeff i))=0 ∧
  bbh (pxe ((nUE.roll Ω 3 f).coeff i))≤bbh (stZ f):=by
 have he:degreeOf (Fin.castSucc (2:Fin 4)) (stZ f)=degreeOf 2 f:=
  degreeOf_rename_of_injective (Fin.castSucc_injective 4) _
 have hn:degreeOf 2 f=0:=he.symm.trans hw
 let g:=(nUE.roll Ω 3 f).coeff i
 constructor
 · change degreeOf (rqG slots 2) (rename (rqG slots) g)=0
   rw[degreeOf_rename_of_injective nsx]
   apply Nat.eq_zero_of_le_zero
   apply degreeOf_le_iff.mpr
   intro m hm
   obtain⟨u,hu,h₀⟩:=nUE.swC hm
   rw[h₀]
   exact degreeOf_le_iff.mp hn.le _ hu
 rw[nkz,totalDegree]
 apply Finset.sup_le
 intro m hm
 obtain⟨u,hu,h₀⟩:=nUE.swC hm
 rw[Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_three,h₀,h₀,h₀]
 exact st4 f _ hu
theorem anchor(e:Data P F):∃f:lI2,pxe f∉P ∧
  pxe f∈aBV (bbh F) (bbh F) 0 0 ∧
  ∀J:Ideal R,F∈J→nUE.cyl (psN J)=nUE.base J→f∈psN J:=by
 obtain⟨w,rfl⟩:=sxN e.second
 have hn:w≠0:=fun h=>e.law.prime.ne_zero (by rw[h,map_zero])
 have hh:nUE.roll Ω 3 w≠0:=
  (map_ne_zero_iff _ (nUE.roll Ω 3).injective).mpr hn
 let i:=(nUE.roll Ω 3 w).natDegree
 let f:=(nUE.roll Ω 3 w).coeff i
 have hf:f≠0:=Polynomial.leadingCoeff_ne_zero.mpr hh
 have h₀:pxe f≠0:=(map_ne_zero_iff _ (rename_injective _ nsx)).mpr hf
 obtain⟨hu,hx⟩:=sr6 w i e.law.free
 refine⟨f,?_,?_,?_⟩
 · intro h
   have ht:=syc 3 ((e.law.test _ hu).mp h) h₀
   rw[(nkx f).1] at ht
   exact(not_le_of_gt e.first) ht
 · have hv:bbi (pxe f)≤bbh (pxe f):=by
    apply degreeOf_le_iff.mpr
    intro m hm
    exact(show m 1≤ m 0+m 1+m 2 by omega).trans (Finset.le_sup (f:=fsQ slots) hm)
   exact sw6 hx (hv.trans hx) hu (nkx f).1.le (nkx f).2.le
 intro J hj hJ
 have he:w∈nUE.base J:=hj
 rw[←hJ,nUE.rO3] at he
 exact he i
end
/- IrisEchoAnchor -/
section
variable{J M:Ideal R}
def sr1(J:Ideal R):= ∀i:Fin 5,i≤2→ ¬ gdy J i
open Algebra in
theorem stR{J:Ideal lI2}(hj:J.IsPrime)(hh:∀i, ¬ (∀t:Ω,MvPolynomial.X i-C t∉J)):dim J=0:=by
 by_contra! hn
 have hd:0<dim J:=Nat.pos_of_ne_zero hn
 choose c hc using fun i=>not_forall_not.mp (hh i)
 let e:=aeval (R:=Ω) c
 let q:=Ideal.Quotient.mkₐ Ω J
 have he:(ofId Ω (lI2 ⧸ J)).comp e=q:=by
  ext i:1
  rw[AlgHom.comp_apply,MvPolynomial.aeval_X]
  have hh:q (MvPolynomial.X i-MvPolynomial.C (c i))=0:=
   Ideal.Quotient.eq_zero_iff_mem.mpr (hc i)
  rw[map_sub,sub_eq_zero] at hh
  exact hh.symm
 have he' (x:lI2):e x=0↔x∈J:=by
  rw[←Ideal.Quotient.eq_zero_iff_mem]
  change e x=0↔q x=0
  rw[←he,AlgHom.comp_apply]
  exact(map_eq_zero_iff _ (ofId Ω (lI2 ⧸ J)).injective).symm
 let g:=Ideal.Quotient.liftₐ J e (fun x hx=>(he' x).mpr hx)
 have hi:Function.Injective g:=by
  apply(injective_iff_map_eq_zero g).mpr
  intro y hy
  obtain⟨x,rfl⟩:=Ideal.Quotient.mk_surjective y
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((he' _).mp hy)
 have ht:=trdeg_le_of_injective g hi
 rw[rPr hj,show trdeg Ω Ω=0 from trdeg_eq_zero] at ht
 exact(not_le.mpr hd) (by exact_mod_cast ht)
theorem stP(hj:J.IsPrime)(hd:dim J=1)(hg:geN∈J)
  (hs:sr1 J):
  nUE.cyl (psN J)=nUE.base J∧dim (nUE.base J)=1:=by
 have h₁:(nUE.base J).IsPrime:=hj.comap _
 have ht:dim J≤dim (nUE.base J):=by
  by_contra! he
  exact ssX _ h₁ bb9 ((nUE.rO4 hj he).symm ▸ hg)
 have h₂:=ie7 stZ hj
 have he:dim (nUE.base J)=1:=(ht.antisymm h₂).symm.trans hd
 have hz:dim (psN J)=0:=by
  apply stR (hj.comap pxe)
  intro i hi
  apply hs (rqG slots i) (by fin_cases i<;>decide)
  intro t ht
  apply hi t
  rw[Ideal.mem_comap,pxe,map_sub,rename_X,rename_C]
  exact ht
 exact⟨by rw[←twice];exact nUE.rO4 h₁ (by rw[twice,hz,he];decide),he⟩
theorem ssW{K L:Ideal Four}(h:K≤L):nUE.cyl K≤nUE.cyl L:=by
 intro f hf
 rw[nUE.rO3] at hf ⊢
 exact fun i=>h (hf i)
theorem sxM(hp:Parent P false)(he:dim (nUE.base P)=2)
  (hj:J.IsPrime)(hl:P≤J)(hd:dim J=1)
  (hg:geN∈J)(hs:sr1 J)(hv:gdy J 3):
  let M:=nUE.cyl (nUE.base J)
  M.IsPrime∧P≤M∧M≤J∧dim M=2∧ ¬ gdy M 0 ∧
  1≤mixed M [S,T]:=by
 let M:=nUE.cyl (nUE.base J)
 have h₁:(nUE.base J).IsPrime:=hj.comap _
 have hm:M.IsPrime:=nUE.rO5 h₁
 have hM:dim M=2:=by rw[show M=_ from rfl,nUE.ao3 h₁,(stP hj hd hg hs).2]
 have h₀:M≤J:=nUE.rO1 _
 refine⟨hm,?_,h₀,hM,?_,?_⟩
 · have hh:nUE.base P≤nUE.base J:=fun _ h=>hl h
   exact(nUE.rO4 hp.prime (by rw[he,hp.size];decide)).ge.trans (ssW hh)
 · obtain⟨c,hc⟩:=not_forall_not.mp (hs 0 Dp)
   intro hn
   apply hn c
   have hw:bbg (v 0-MvPolynomial.C c)=0:=Nat.eq_zero_of_le_zero
    ((degreeOf_sub_le ..).trans (max_le (degreeOf_X_of_ne Dp).le (degreeOf_C ..).le))
   obtain⟨u,hu⟩:=sxN hw
   rw[←hu] at hc ⊢
   change u∈nUE.base M
   rw[show M=_ from rfl,nUE.rO0]
   exact hc
 have hx:gdy M 3:=fun t h=>hv t (h₀ h)
 obtain⟨L,hL⟩:=gds hm (show geN∉M from ssX _ h₁ bb9)
  (show dim M=1+1 from hM)
 have hu:=sun hL hM geD
 rw[rY0 hm hM hx,mul_zero,zero_add] at hu
 exact(hGK hj hd hv).trans ((Geo.qq3 (f:=gdJ) (hL.full J hj h₀ hg hd)
  (fun _ h=>ggN (hL.has _ h).2.2.2.le)).trans hu)
end
/- IrisEchoSpotCost -/
section
open Finset
open scoped Classical
variable{J M:Ideal R}{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{c:Phase}
def dUv(P:Ideal R)(g:a5j)(s:K)(Γ:Finset K):=
 Γ.filter (fun z=> ∃J:Ideal R,J.IsPrime∧dim J=1∧P≤J∧geN∈J ∧
  gdy J 3∧sr1 J∧sr8 g s J z)
def aAN(g:a5j)(s:K)(Γ:Finset K)(M:Ideal R):=
 if ¬ gdy M 0∧1≤mixed M [S,T] then sxz g s Γ M else ∅
theorem sw5(hm:dim M=2)(pk:gc8 g s t h)(ht:gdb c h)(hΓ:Γ⊆t):
  (aAN g s Γ M).card≤mixed M [S,T]:=by
 rw[aAN]
 split
 · rename_i h₀
   exact(m7G (gic g s Γ M) h₀.1 pk ht ((gie g s Γ M).trans hΓ)).trans h₀.2
 rw[card_empty,Nat.cast_zero]
 exact gdr hm.le geD hGD
theorem Data.dUv(e:Data P F)(pk:gc8 g s t h)(ht:gdb c h)(hΓ:Γ⊆t):
  ((srO.dUv P g s Γ).card:ℚ)≤(bbh F:ℚ)^2:=by
 obtain⟨f,hf,hc,hu⟩:=anchor e
 obtain⟨L,hL⟩:=gds e.host.prime hf (show dim P=2+1 from e.host.size)
 have hh:=hL.ptj [S,T] _ (hDS geD hGD) rfl (gdZ ..) hc
 rw[rQM (hDS geD hGD) e.host.size.le le_rfl,e.law.total] at hh
 have hm:((srO.dUv P g s Γ).card:ℚ)≤(L.map (fun M=>mixed M [S,T])).sum:=by
  rw[←one_mul (((srO.dUv P g s Γ).card:ℚ))]
  refine su5 (f:=aAN g s Γ) ?_ zero_le_one ?_
  · intro z hz
    obtain⟨hz,J,hj,hd,hl,hg,hs,hv,ha⟩:=mem_filter.mp hz
    obtain⟨hp,hn,hr,he,h₀,h₁⟩:=sxM e.host e.base hj hl hd hg hv hs
    have hw:pxe f∈nUE.cyl (nUE.base J):=by
     change f∈psN (nUE.cyl (nUE.base J))
     rw[←twice,nUE.rO0,twice]
     exact hu J (hl e.law.mem) (stP hj hd hg hv).1
    refine⟨_,hL.full _ hp hn hw he,?_⟩
    rw[aAN,ite_eq_left ⟨h₀,h₁⟩]
    exact mem_filter.mpr ⟨hz,fun _ h=>ha _ (hr h)⟩
  intro M hm
  rw[one_mul]
  exact sw5 (hL.has _ hm).2.2.2 pk ht hΓ
 norm_num at hh
 linarith only[hh,hm]
end
section
open Module Submodule
variable{J M:Ideal R}{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{c:Phase}
/- IrisEchoVertical -/
section
theorem sye(hj:J.IsPrime)(hd:dim J=1)(hz:On g s J Γ)
  (h₀:(Γ.card:ℚ)≤1)(hn:¬sr1 J):
  (Γ.card:ℚ)≤7*hGH J:=by
 rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
 · rw[h,Finset.card_empty,Nat.cast_zero]
   exact mul_nonneg (by norm_num) (hGJ hd.le)
 unfold sr1 at hn
 push Not at hn
 obtain⟨i,hi',hi⟩:=hn
 have hm:MvPolynomial.X i∈frame 1 2:=by
  fin_cases i
  · simpa only[pow_one,pow_zero,mul_one] using!
     (st0 (d:=1) (w:=2) (a:=1) (b:=0) (c:=0) Dp Dp)
  · simpa only[pow_one,pow_zero,mul_one,one_mul] using!
     (st0 (d:=1) (w:=2) (a:=0) (b:=1) (c:=0) Dp Dp)
  · simpa only[pow_one,pow_zero,mul_one,one_mul] using!
     (st0 (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) Dp Dp)
  · exact(by decide:¬ (3:Fin 5)≤2) hi' |>.elim
  · exact(by decide:¬ (4:Fin 5)≤2) hi' |>.elim
 apply le_trans _ (qq4 (d:=1) (w:=2) hd.le (D:=7) (by norm_num) (by norm_num))
 apply ska hj hd.le (gdo ..) (hi (point g s z i)) _ (sv6 g s) hz
 · intro x hx'
   have he:x=z:=Finset.card_le_one.mp (by exact_mod_cast h₀) x hx' z hz'
   simp[he]
 apply sub_mem hm
 rw[show MvPolynomial.C _=algebraMap Ω R _ from rfl,Algebra.algebraMap_eq_smul_one]
 exact smul_mem _ _ (gdo 1 2).1
theorem Data.curve(e:Data P F)(hj:J.IsPrime)(hd:dim J=1)
  (hl:P⊔image twist P≤J)(he:geN∈J)
  (hz:On g s J Γ)(pk:gc8 g s t h)(ht:gdb c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ)
  (h₀:∀z∈Γ, ∀J:Ideal R,J.IsPrime→dim J=1→ P≤J→ geN∈J →
   gdy J 3→sr8 g s J z→ ¬sr1 J):
  a5d (c.L₂*a7k P)*Γ.card≤(Plane.fee θ (bbh F) (bbi F))/Plane.a θ*hGH J:=by
 have hh (hx:(Γ.card:ℚ)≤7*hGH J):
   a5d (c.L₂*a7k P)*Γ.card≤(Plane.fee θ (bbh F) (bbi F))/Plane.a θ*hGH J:=by
  have hu:=hGJ hd.le
  linarith only[hx,hu,mul_le_mul_of_nonneg_right e.allowed hu,
   mul_le_mul_of_nonneg_right (m7R (c.L₂*a7k P)) (Nat.cast_nonneg (α:=ℚ) Γ.card)]
 by_cases hs:gdy J 3
 · by_cases hu:gdy J 0
   · exact e.line hj hd hl he hs hu hz pk ht hΓ hw
   apply hh
   rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
   · rw[h,Finset.card_empty,Nat.cast_zero]
     exact mul_nonneg (by norm_num) (hGJ hd.le)
   exact sye hj hd hz (m7G hz hu pk ht hΓ)
    (h₀ z hz' J hj hd (sup_le_iff.mp hl).1 he hs (hz z hz'))
 exact hh (vertical hj hd he hs hz)
end
/- IrisEchoSurface -/
section
theorem Data.agK(e:Data P F)(hm:M.IsPrime)(hd:dim M=2)
  (hl:P⊔image twist P≤M)
  (hz:On g s M Γ)(pk:gc8 g s t h)(ht:gdb c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ)
  (h₀:∀z∈Γ, ∀J:Ideal R,J.IsPrime→dim J=1→ P≤J→ geN∈J →
   gdy J 3→sr8 g s J z→ ¬sr1 J):
  a5d (c.L₂*a7k P)*Γ.card ≤
   (Plane.fee θ (bbh F) (bbi F))/Plane.a θ*(aae.p*hFY M+hF3 M):=by
 have hp:=e.proper hm hl hd
 obtain⟨L,hL⟩:=gds hm hp (show dim M=1+1 from hd)
 have he (l:List (Ideal R)):
   (l.map (fun J=>(Plane.fee θ (bbh F) (bbi F))/Plane.a θ*hGH J)).sum =
    (Plane.fee θ (bbh F) (bbi F)) / Plane.a θ * ((l.map (fun J => mixed J [«Y»])).sum/88024) := by
  induction l with
  | nil=>simp
  | cons a l ih=>
   simp only[List.map_cons,List.sum_cons,ih]
   unfold hGH
   ring
 apply le_trans (ggx hL hm hd hp hz (fun z _=>ggG g s z)
  (m7S _) (agx:=fun J=>(Plane.fee θ (bbh F) (bbi F))/Plane.a θ*hGH J) ?_)
 · rw[he]
   apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one e.allowed)
   unfold hFY hF3
   rw[←rQs,←mul_div_assoc,←add_div]
   exact div_le_div_of_nonneg_right (sun hL hd hDM) (by norm_num)
 intro J hj Γ' hsub h'
 obtain⟨hJ,hj₁,hj₂,hj₃⟩:=hL.has J hj
 exact e.curve hJ hj₃ (hl.trans hj₁) hj₂ h' pk ht (hsub.trans hΓ) hw
  (fun z hz=>h₀ z (hsub hz))
end
/- IrisEchoCross -/
section
theorem ssS(hj:J.IsPrime)(hd:dim J=1)
  (m:ℕ)(hu:v 3^m-v 4∉J)(hz:On g s J Γ)
  (he:∀z∈Γ,aeval (R:=Ω) (point g s z) (v 3^m-v 4)=0):
  (Γ.card:ℚ)≤ m*gdJ J+hGL J:=by
 have hh:=ska hj hd.le ((geD.pow m).mul hGD) hu (ptk m)
  (sv6 g s) hz he
 have hl:hEW (K:=Ω) (L:=R) []:=by simp[hEW]
 rw[ptm hl hd.le (geD.pow m) hGD,hJv hl hd.le geD] at hh
 exact hh
theorem svL(hd:dim J=1):0≤hGL J:=
 gdM (gdW hGD) hd.le
theorem cross(hj:J.IsPrime)(hd:dim J=1)(h₀:hGL J<aae.p)
  (hz:On g s J Γ):
  (Γ.card:ℚ)≤aae.p*gdJ J+hGL J+7*hGH J:=by
 have hn:=ggN hd.le
 have hr:=svL hd
 have hh:=hGJ hd.le
 by_cases he:geN∈J
 · have hs:¬gdy J 3:=by
    intro hs
    have h:=(sug hj hd hs he).1
    rw[h] at h₀
    linarith only[h₀,mul_le_mul_of_nonneg_left (hGK hj hd hs)
     (show 0≤aae.p by norm_num[aae.p])]
   exact(vertical hj hd he hs hz).trans (le_add_of_nonneg_left
    (add_nonneg (mul_nonneg (by norm_num[aae.p]) hn) hr))
 have h:=ssS hj hd bb9 he hz (fun z _=>ggG g s z)
 rw[rQs] at h
 exact h.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hh))
end
section
open Finset
/- IrisEchoTally -/
section
theorem ssT{C:Finset (Ideal R)}
  (has:∀J∈C,J.IsPrime∧P≤J∧image twist P≤J∧dim J=1)
  (hN:(∑J∈C,gdJ J)≤a7k P*ggq P/gc6.c θ)
  (hR:(∑J∈C,hGL J)≤a7k P*ggq P/gc6.c θ)
  (hY : (∑ J ∈ C, mixed J [«Y»]) ≤ 88024*ggq P*ggq P / gc6.c θ)
  (hg:a7k P≤668)(hj:a7k P*ggq P≤668*(142*(1460-668/2)))(hr:0≤ggq P)
  (g:a5j)(s:K)(Γ:Finset K):
  (∑J∈C,((sxz g s Γ J).card:ℚ)) ≤
   (aae.p+1)*a7k P*ggq P/gc6.c θ+7*ggq P^2/gc6.c θ:=by
 have h₀:a7k P*ggq P/gc6.c θ<aae.p:=by
  have hu:=hj
  norm_num[gc6.c,θ,aae.p]
  linarith only[hu]
 have h (J:Ideal R) (h:J∈C):((sxz g s Γ J).card:ℚ) ≤
   aae.p*gdJ J+hGL J+7*hGH J:=by
  obtain⟨hp,_,_,hd⟩:=has J h
  exact cross hp hd ((single_le_sum (f:=hGL)
   (fun j h'=>svL (has j h').2.2.2) h).trans_lt (hR.trans_lt h₀))
   (gic g s Γ J)
 apply(sum_le_sum h).trans
 simp only[sum_add_distrib,←mul_sum,hGH,←sum_div]
 apply(add_le_add (add_le_add (mul_le_mul_of_nonneg_left hN
  (show 0≤aae.p by norm_num[aae.p])) hR)
  (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hY
   (show(0:ℚ)≤88024 by norm_num)) (show(0:ℚ)≤7 by norm_num))).trans
 exact le_of_eq (by ring)
theorem Data.sw2{U:Finset (Ideal R)}(e:Data P F)
  (b:dRW P (image twist P) a U)
  (pk:gc8 g s t h)(ht:gdb c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ)
  (h₀:∀z∈Γ, ∀J:Ideal R,J.IsPrime→dim J=1→ P≤J→ geN∈J →
   gdy J 3→sr8 g s J z→ ¬sr1 J):
  a5d (c.L₂*a7k P)*(∑M∈U,((sxz g s Γ M).card:ℚ)) ≤
   (aae.p+1)*a7k P*(Plane.fee θ (bbh F) (bbi F))*a/Plane.a θ:=by
 rw[mul_sum]
 have h (M:Ideal R) (hm:M∈U):
   a5d (c.L₂*a7k P)*(sxz g s Γ M).card ≤
    (Plane.fee θ (bbh F) (bbi F))/Plane.a θ*(aae.p*hFY M+hF3 M):=by
  obtain⟨hM,h₁,h₂⟩:=b.has M hm
  exact e.agK hM h₂ h₁ (gic g s Γ M) pk ht ((gie ..).trans hΓ) hw
   (fun z hz=>h₀ z (gie _ _ _ _ hz))
 apply(sum_le_sum h).trans
 rw[←mul_sum,sum_add_distrib,←mul_sum]
 have h':=add_le_add (mul_le_mul_of_nonneg_left b.left
  (show 0≤aae.p by norm_num[aae.p])) b.right
 apply(mul_le_mul_of_nonneg_left h' (zero_le_one.trans e.allowed)).trans
 exact le_of_eq (by ring)
end
/- IrisEchoIncidence -/
section
open scoped Classical
theorem Data.aPw(e:Data P F)(hi:hDJ P=0)
  {f:lI2}{b:ℕ}(j:m7k P f b a)
  (hg:a7k P≤668)(hj:a7k P*ggq P≤668*(142*(1460-668/2)))(hr:0≤ggq P)
  (hz:On g s P Γ)(pk:gc8 g s t h)(ht:gdb c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ)
  (h₀:∀z∈Γ, ∀J:Ideal R,J.IsPrime→dim J=1→ P≤J→ geN∈J →
   gdy J 3→sr8 g s J z→ ¬sr1 J):
  a5d (c.L₂*a7k P)*((Γ.card:ℚ) -
   ((aae.p+1)*a7k P*ggq P/gc6.c θ+7*ggq P^2/gc6.c θ)) ≤
   (aae.p+1)*a7k P*(Plane.fee θ (bbh F) (bbi F))*a/Plane.a θ:=by
 have hp:=e.host
 obtain⟨U,hU⟩:=d4M hp e.base hi j
 have hq:=parent hp
 obtain⟨C,hC,covers,hN,hR,hY⟩:=Pairing.aPw hp hq hi ((ss5 hp.size).trans hi)
 rw[ss4 hp.size] at hN hY
 rw[ss3 hp.size] at hR
 have hd:=ssT hC hN hR hY hg hj hr g s Γ
 apply le_trans _ (e.sw2 hU pk ht hΓ hw h₀)
 apply mul_le_mul_of_nonneg_left _ (m7S _)
 have hs:=afs hp e.base pk ht hΓ hz
 have hu:Γ⊆C.biUnion (sxz g s Γ) ∪ U.biUnion (sxz g s Γ):=by
  intro z hzg
  rcases covers (point g s z) (mem_zeroLocus_iff.mpr (hz z hzg))
   (mem_zeroLocus_iff.mpr (hs z hzg)) with ⟨J,hj,hj'⟩|⟨M,h₁,h₂,h₃,h₄,h₅⟩
  · exact mem_union_left _ (mem_biUnion.mpr ⟨J,hj,mem_filter.mpr
     ⟨hzg,mem_zeroLocus_iff.mp hj'⟩⟩)
  exact mem_union_right _ (mem_biUnion.mpr ⟨M,hU.all M ⟨h₁,sup_le h₂ h₃,h₄⟩,
   mem_filter.mpr ⟨hzg,mem_zeroLocus_iff.mp h₅⟩⟩)
 have hcard:(Γ.card:ℚ)≤(∑J∈C,((sxz g s Γ J).card:ℚ)) +
   (∑M∈U,((sxz g s Γ M).card:ℚ)):=by
  exact_mod_cast (card_le_card hu).trans
   ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
 linarith only[hd,hcard]
theorem Data.charge(e:Data P F)(hi:hDJ P=0)
  {f:lI2}{b:ℕ}(j:m7k P f b a)
  (hg:a7k P≤668)(hj:a7k P*ggq P≤668*(142*(1460-668/2)))(hr:0≤ggq P)
  (hz:On g s P Γ)(pk:gc8 g s t h)(ht:gdb c h)(hΓ:Γ⊆t)
  (hw:(c.L:ℚ)≤c.L₂*Plane.a θ):
  a5d (c.L₂*a7k P)*((Γ.card:ℚ)-(bbh F:ℚ)^2 -
   ((aae.p+1)*a7k P*ggq P/gc6.c θ+7*ggq P^2/gc6.c θ)) ≤
   (aae.p+1)*a7k P*(Plane.fee θ (bbh F) (bbi F))*a/Plane.a θ:=by
 let Λ:=srO.dUv P g s Γ
 have hs:Γ \ Λ⊆Γ:=sdiff_subset
 apply le_trans _ (e.aPw hi j hg hj hr (fun z hx=>hz z (hs hx)) pk ht (hs.trans hΓ) hw ?_)
 · apply mul_le_mul_of_nonneg_left _ (m7S _)
   refine sub_le_sub ?_ le_rfl
   have hh:(Γ.card:ℚ)≤((Γ \ Λ).card:ℚ)+Λ.card:=by
    exact_mod_cast (card_le_card (show Γ⊆(Γ \ Λ) ∪ Λ by
     intro z hz;by_cases hu:z∈Λ<;>simp[hu,hz])).trans (card_union_le _ _)
   exact sub_le_iff_le_add.mpr (hh.trans (add_le_add_right (e.dUv pk ht hΓ) _))
 intro z hz J hj hd hl he hn hu hst
 exact(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hs hz,J,hj,hd,hl,he,hn,hst,hu⟩)
end
end
end
end
end ahk.Geo.srO
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.Section.gin
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual
open scoped Classical
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
section
variable(q:gin g w t Γ h P r)
include q
theorem bfR(axis:hGo P=false)(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F):
  0<hDJ P∧hDJ P≤19000∧ggq P≤300000 ∧
  (bbh F:ℚ)*ggq P≤570000000 ∧
  r.N*f8Q.scale+(Flow.m7n r.G+(hDJ P/gc6.c θ)^2)≤Γ.card:=by
 have hd:=q.degrees
 have hg:=q.agv axis
 have hi:0<hDJ P:=by
  have h₁:0<(2*θ-θ^2):=by norm_num[θ]
  have h₂:(0:ℚ)<d:=by exact_mod_cast p.pos
  have h₃:(0:ℚ)<bbg F:=by exact_mod_cast hb
  exact(mul_pos h₁ (mul_pos h₂ h₃)).trans_le (p.aRU q.parent.prime q.parent.size hv)
 have hu:=q.first
 have hj:=q.second
 norm_num[hDi.A,hDi.B] at hu hj
 have hm:hDJ P≤13*r.H:=by linarith only[hu,hd.1,hd.2.2.1]
 have hh:hDJ P≤19000:=by linarith only[hm,q.left]
 refine⟨hi,hh,by linarith only[hj,hd.1,q.right],?_,?_⟩
 · have hx:=(ggw q.parent.size p).trans (ggr p q.parent.size q.base)
   have hs:0≤ggq P:=by rw[hg.2.2];exact(mul_nonneg (by norm_num[hDi.A]) (sub_nonneg.mpr q.back))
   have hx':0≤r.G/θ:=div_nonneg hd.1 Dual.slope.pos.le
   have hv':ggq P≤4*hDi.A*(1460-r.G/2):=
    q.second.trans (mul_le_mul_of_nonneg_left (sub_le_sub q.right le_rfl) (by norm_num[hDi.A]))
   apply(mul_le_mul hx hv' hs hx').trans
   norm_num[θ,hDi.A]
   linarith only[sq_nonneg (r.G-1460)]
 apply le_trans _ q.aK5
 have hs:=mul_le_mul hh hm hi.le (show(0:ℚ)≤19000 by decide)
 have he:=mul_le_mul hd.2.1 (show r.G≤2*r.H by linarith only[q.front]) hd.1
  (show(0:ℚ)≤2920 by decide)
 norm_num[Flow.m7n,gc6.c,θ]
 linarith only[hs,he,hd.2.2.1,hd.2.2.2]
variable{b:af2}
theorem aNw(axis:hGo P=false)(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)(cfg:m8D b)(ht:gdb b.phase h):
  ∃Γ',ggo b.phase (m8I r) P F d Γ':=by
 have hx:1≤bbh F:=by have h₁:=p.xy;have h₂:=q.m8E hv p;omega
 have hp:Parent P false:=by simpa only[axis] using q.parent
 obtain⟨hi,hu,hj,hw,he⟩:=q.bfR axis hv p hb
 obtain⟨f,a,l,hf⟩:=m7s hp
 have data:gc8 g w t h:=q.data
 obtain⟨Γ',hs,hr,hc⟩:=m8F hp hf (m7u hf p hb) hi hu data ht q.subset
 have hJ:=q.agv axis
 have h₁:=hJ.2.1.trans (m8H r).symm
 have h₂:=hJ.2.2.trans (m8J r).symm
 have ha:bbf F<bb9:=by
  have hd:=(q.adp hv p).2.1
  exact_mod_cast (show(bbf F:ℚ)<bb9 by
   apply lt_of_le_of_lt _ (show(450000:ℚ)<bb9 by norm_num[bb9]);linarith only[hd,q.right,q.degrees.1])
 refine⟨Γ',hp,hv,p,hx,hb,hJ.1,h₁,h₂,h₂.ge.trans hj,.inr ?_,?_⟩
 · change r.N*f8Q.scale+Flow.m7n r.G≤Γ'.card
   linarith only[he,hc]
 intro k u l fare
 exact m7r p hp hv hx ha hb hJ.1 (q.degrees.2.1.trans (by norm_num)) hj hw hn
  data ht cfg.balance (hs.trans q.subset) (fun _ hm=>q.cover _ (hs hm)) hr fare
end
section
variable{b:f8P}
def n8A(b:f8P)(P:Ideal R)(r:Entry):=
 ∃v:Family,m8z v P∧(v= .back→ahk.Geo.igA .back P) ∧
  poB b (hEJ r v) P
variable(q:gin g w t Γ h P r)
include q
theorem svm(axis:hGo P=false)(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)(cfg:m8D b.ag9.law)
  (ht:gdb b.ag9.law.phase h)(hy:bbi F=1)(hx:bbh F≤5):
  n8A b P r:=by
 obtain⟨_,c⟩:=q.aNw axis hv p hb hn cfg ht
 have h₀:=(mul_nonneg (Dual.gcn _) q.degrees.2.2.1).trans q.high.le
 have hg:=(q.cuts hv p).2.2.2.2.2.2
 have hx':1≤bbh F:=hy.ge.trans p.xy
 have step (k:ℕ) (hk:9≤k) (hl:k≤11) (hg':m8z (face k) P)
   (hu:∀x≥r.G,r.G/2+b.ag9.law.tax.gbQ k x*r.N≤r.H)
   (cheap:k=9→ r.N≤Dual.val 417619641):n8A b P r:=by
  refine⟨face k,hg',?_,poB.curve (k:=k) ⟨axis,hv,hk,by omega,rfl,hg,fun _=>hu,cheap,
   fun h=>by omega,fun h=>by omega,fun h=>by omega,
   fun _=>⟨F,d,p,hn,hy,by omega⟩,fun h=>by omega,fun h=>by omega⟩⟩
  unfold face;split_ifs<;>simp
 by_cases he:5≤bbh F
 · exact step 10 Dp Dp (show m8z .weak P from
    ⟨F,d,p,hy.ge,he,hb⟩)
    (fun _ hl=>cfg.svb h₀ q.front (c.m65 hx hy) hl) (fun h=>by omega)
 by_cases hf:(1≤bbh F∧18≤bbg F)∨(2≤bbh F∧14≤bbg F) ∨
   (3≤bbh F∧10≤bbg F)∨(4≤bbh F∧6≤bbg F)
 · exact step 11 Dp Dp (show m8z .front P from p.front hy.ge hf)
    (fun _ hl=>cfg.sva h₀ q.front (c.m64 (by omega) hy) hl)
    (fun h=>by omega)
 exact step 9 Dp Dp (show m8z .base P from trivial)
  (fun _ hl=>cfg.sva h₀ q.front (c.m64 (by omega) hy) hl)
  (fun _=>q.su8 hv p (by omega) hy hb (by omega) (by omega))
theorem st8(axis:hGo P=false)(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(hn:ggn P F)(cfg:m8D b.ag9.law)
  (ht:gdb b.ag9.law.phase h):n8A b P r:=by
 by_cases hl:bbi F=1∧bbh F≤5
 · exact q.svm axis hv p hb hn cfg ht hl.1 hl.2
 have hx:=q.m8E hv p
 obtain⟨_,c⟩:=q.aNw axis hv p hb hn cfg ht
 have h₀:=(mul_nonneg (Dual.gcn _) q.degrees.2.2.1).trans q.high.le
 have hu (x:ℚ) (hl:r.G≤x):=cfg.gbr h₀ q.degrees.1 q.front (c.proper (by omega)) hl
 have hg:=(q.cuts hv p).2.2.2.2.2.2
 refine⟨.full,p.full (by omega),by simp,poB.curve (k:=12)
  ⟨axis,hv,by decide,by decide,rfl,hg,fun h=>by omega,fun h=>by omega,
   fun _=>hu,fun h=>by omega,fun h=>by omega,fun h=>by omega,?_,fun h=>by omega⟩⟩
 intro _
 refine⟨F,d,p,?_⟩
 by_cases h:bbi F=0
 · have hh:(137:ℚ)≤bbh F:=by exact_mod_cast hx h
   exact Or.inl ⟨h,by change 1≤r.G;linarith only[hh,(q.cuts hv p).1]⟩
 exact Or.inr ⟨hn,by omega,by omega⟩
end
section
variable(q:gin g w t Γ h P r)
section
include q
open srO MvPolynomial
theorem svv(hv:dim (ggH P)=3)(p:baC P F d)
  (ha:1≤bbf F)(hb:bbg F=0)(hy:bbi F=1)
  (hx:bbh F≤5)(hg:900≤r.G):False:=by
 have hw:degreeOf 2 (twist F)=0:=(sx2 F 2).trans p.free
 have hu:bbi (twist F)=1:=(sx2 F 1).trans hy
 have ht:bbf (twist F)=0:=(sx2 F 4).trans hb
 have hs:bbg (twist F)=bbf F:=sx2 F 3
 have hn:¬ F∣twist F:=by
  intro e
  have hh:=syc 3 e ((map_ne_zero_iff _ twist.injective).mpr p.prime.ne_zero)
  exact(not_le_of_gt ha) ((show bbf F≤bbf (twist F) from hh).trans_eq ht)
 let R₀:=Slope.det F (twist F)
 have hA:bbf R₀≤bbf F:=(Slope.h5q 3).trans (by change bbf F+bbf (twist F)≤_;rw[ht,add_zero])
 have hB:bbg R₀≤bbf F:=(Slope.h5q 4).trans (by change bbg F+bbg (twist F)≤_;rw[hb,hs,zero_add])
 have hW:degreeOf 2 R₀=0:=
  Nat.eq_zero_of_le_zero ((Slope.h5q 2).trans (by rw[p.free,hw]))
 have hY:=Slope.h5r hy.le hu.le
 have hX:=Slope.h5s hx ((sx6 F).le.trans hx)
 have hz (z) (hz:z∈Γ):aeval (point g w z) R₀=0:=by
  have hF:=q.cover z hz F p.mem
  dsimp only[R₀]
  rw[Slope.det,map_sub,map_mul,map_mul,l4p q.data q.span (q.subset hz) F hb,
   hF,map_zero,mul_zero,zero_mul,sub_self]
 have hm:=(q.cuts hv p).2.1
 have hp:bbf F<bb9:=by
  exact_mod_cast (show(bbf F:ℚ)≤450000 by linarith only[hm,q.right,hg]).trans_lt
   (show(450000:ℚ)<bb9 by norm_num[bb9])
 have hd:=q.h5C (D:=9) hz (Slope.amA p.prime hy hn) hW hY (hA.trans_lt hp)
  hX Dp Dp
 have hq:=Nat.cast_le (α:=ℚ) |>.mpr hd
 norm_num[bb9] at hq
 have hr:=q.count
 have hj:=q.wide
 unfold f8Q.scale at hr
 norm_num[Dual.val,Dual.unit,rat] at hj
 linarith only[hq,hr,hj,hm,hg,q.right,Nat.cast_le (α:=ℚ) |>.mpr hA,
  Nat.cast_le (α:=ℚ) |>.mpr hB]
theorem swy(axis:hGo P=false)(hv:dim (ggH P)=3)(p:baC P F d)
  (ha:1≤bbf F)(hb:bbg F=0)(hy:1≤bbi F)
  (hn:ggn P F){b:af2}(cfg:m8D b)(ht:gdb b.phase h)
  (hg:r.G≤900):
  ∃Γ',nkO b.phase (m8I r) P F d Γ':=by
 have hp:Parent P false:=by simpa only[axis] using q.parent
 have hJ:=q.agv axis
 have hj:=hJ.2.2.trans (m8J r).symm
 have hi:hDJ P=0:=by
  have h₀:=p.nkV hp
  rw[hb,Nat.cast_zero,zero_mul] at h₀
  exact(mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr (by omega))
 have hv':0<ggq P:=(mul_pos (show 0<2*θ-θ^2 by norm_num[θ])
  (mul_pos (show(0:ℚ)<d by exact_mod_cast p.pos)
   (show(0:ℚ)<bbf F by exact_mod_cast ha))).trans_le (p.h5y hp.prime hp.size hv)
 have hu:=q.second
 norm_num[hDi.A] at hu
 have hm:ggq P≤142*r.J:=by linarith only[hu,q.degrees.1,q.degrees.2.2.2]
 have h₁:ggq P≤207320:=by linarith only[hm,q.right]
 have h₂:(bbh F:ℚ)*ggq P≤570000000:=by
  have hx:=(ggw hp.size p).trans (ggr p hp.size (q.base.trans hg))
  have hv₀:(bbh F:ℚ)≤2742:=hx.trans (by norm_num[θ])
  exact(mul_le_mul hv₀ h₁ hv'.le (by norm_num)).trans (by norm_num)
 have hd:bbf F<bb9:=by
  exact_mod_cast (show(bbf F:ℚ)≤450000 by
   linarith only[(q.cuts hv p).2.1,q.right,q.degrees.1]).trans_lt
   (show(450000:ℚ)<bb9 by norm_num[bb9])
 obtain⟨f,a,l,hf⟩:=m7s hp
 have data:gc8 g w t h:=q.data
 obtain⟨Γ',hs,hr,hc⟩:=nkP hp hf (nkU hf p ha) hv'
  (h₁.trans (by norm_num)) data ht q.subset
 refine⟨Γ',hp,hv,p,hy.trans p.xy,hb,hJ.1,hi,hj,hj.ge.trans (h₁.trans (by norm_num)),.inr ?_,?_⟩
 · change r.N*f8Q.scale+Flow.m7n r.G≤Γ'.card
   have hs':=mul_le_mul h₁ hm hv'.le (show(0:ℚ)≤207320 by decide)
   have he:=mul_le_mul hg (show r.G≤2*r.H by linarith only[q.front]) q.degrees.1
    (show(0:ℚ)≤900 by decide)
   norm_num[Flow.m7n,gc6.c,θ] at hc ⊢
   linarith only[q.aK5,hc,he,hs',q.degrees.2.2.1,q.degrees.2.2.2]
 intro k u l fare
 exact nkQ p hp hv (hy.trans p.xy) hd ha hJ.1 (hg.trans (by norm_num))
  (h₁.trans (by norm_num)) h₂ hn data ht cfg.balance (hs.trans q.subset)
  (fun _ hm=>q.cover _ (hs hm)) hr fare
end
section
include q
theorem swx(axis:hGo P=false)(hv:dim (ggH P)=3)(p:baC P F d)
  (ha:1≤bbf F)(hb:bbg F=0)(hy:1≤bbi F)
  (hn:ggn P F){b:af2}(cfg:m8D b)(ht:gdb b.phase h)
  (hg:r.G≤900):False:=by
 obtain⟨Γ',u⟩:=q.swy axis hv p ha hb hy hn cfg ht hg
 have hm:=ggw q.parent.size p
 have hh:=ggs p
 have he:=(ggy q.parent.size).trans (q.agv axis).1
 have hi:=ggz q.parent.size
 have hv₀:1≤geF P:=le_trans (by exact_mod_cast hy) hh
 obtain⟨M,hM⟩:=ggt q.parent.size
 obtain⟨N,hN⟩:=depth_nat' p
 have hu:=u.aav (.high hv₀ M N hM hN) (gc6.nkT Dual.slope _).le
  (nkS hi hm hh (ggu q.parent.size) hv₀ he.le)
 rw[m8J] at hu
 have hk:(1:ℚ)/500≤a5d (b.phase.L₂*r.G):=by
  apply le_trans _ (m7e (mul_le_mul
   (show(b.phase.L₂:ℚ)≤276686 by exact_mod_cast cfg.limit) hg q.degrees.1 (by norm_num)))
  norm_num[a5d,max_def,min_def]
 have hn₀:=(mul_nonneg (Dual.gcn _) q.degrees.2.2.1).trans q.high.le
 have hn₁:=mul_nonneg (show 0≤4*hDi.A by norm_num[hDi.A]) (sub_nonneg.mpr q.back)
 have hu':=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hn₀)
  aae.gj8.le).trans (hu.trans (mul_le_mul_of_nonneg_left
   (nkR q.degrees.1 hg) hn₁))
 have hw:=q.wide
 norm_num[aae.scale,ga1,max_def,Dual.val,unit,rat,hDi.A] at hu' hw
 linarith only[q.degrees.1,q.degrees.2.2.2,hu',hw]
end
end
section
variable{b:f8P}{H:Raw}
section
structure srT(r:Entry) (P:Ideal R):Prop where
 full:ahk.Geo.igA .full P→ r.G≤668∧r.H≤640∧r.J≤640
 front:ahk.Geo.igA .front P→ r.H≤640
 back:ahk.Geo.igA .back P→ r.J≤640
theorem sue{c:af2}(cfg:m8D c)(hg:0<r.G)(hh:r.G/2≤r.H)
  (h:r.N*f8Q.scale≤ sud c.tax.g₁ r.G (4*hDi.B*(r.H-r.G/2))):
  ∀x≥r.G, ∀z≥r.H-r.G/2,r.G/2+1/c.tax.gbl x z*r.N≤r.H:=by
 intro x hx z hz
 have ht:0<c.tax.g₁:=by rcases cfg.aTa with ⟨_,e⟩|e<;>omega
 have h₁:=hg.trans_le hx
 have h₂:=sub_nonneg.mpr hh
 have h₃:=h₂.trans hz
 have h₄:0<c.tax.gbl x z:=by
  unfold Tax.gbl
  have:0<Dual.val c.tax.g₁:=Dual.val_pos ht
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos this (pow_pos h₁ _))
   (mul_nonneg (Dual.gcn _) (sq_nonneg _))) (mul_nonneg (Dual.gcn _) (mul_nonneg h₁.le h₃))
 have h₅:c.tax.gbl r.G (r.H-r.G/2)≤c.tax.gbl x z:=by
  unfold Tax.gbl
  exact add_le_add (add_le_add
   (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hx 2) (Dual.gcn _))
   (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ hz 2) (Dual.gcn _)))
   (mul_le_mul_of_nonneg_left (mul_le_mul hx hz h₂ h₁.le) (Dual.gcn _))
 rw[add_comm,←le_sub_iff_add_le,div_mul_eq_mul_div,one_mul,div_le_iff₀ h₄]
 apply le_trans _ (mul_le_mul_of_nonneg_left h₅ h₂)
 rw[Tax.gbl,cfg.second,cfg.arP]
 norm_num[sud,hDi.B,Dual.val,Dual.unit,rat,f8Q.scale] at h ⊢
 linarith only[h]
variable(q:gin g w t Γ h P r)
include q
theorem svw(axis:hGo P=false)(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(v:bay P F H)(lid:srT r P)(hy:bbi F=1)
  (hx:bbh F≤5):False:=by
 have hp:Parent P false:=by simpa only[axis] using q.parent
 have hu:(bbg F:ℚ)≤15907:=by
  by_cases hh:18≤bbg F
  · have hl:=lid.front (p.front hy.ge (.inl ⟨hy.ge.trans p.xy,hh⟩))
    have hc:=(sv2 hp hv p).trans q.first
    norm_num[Plane.a,θ,hDi.B] at hc
    linarith only[hc,hl,q.degrees.1]
  exact_mod_cast (show bbg F≤15907 by omega)
 have hx':(bbh F:ℚ)≤5:=by exact_mod_cast hx
 have hl:2*bbh F*(bbg F:ℚ)<bb9:=by
  exact(mul_le_mul (mul_le_mul_of_nonneg_left hx' (by norm_num)) hu
   (Nat.cast_nonneg _) (by norm_num)).trans_lt (by norm_num[bb9])
 have hh:=Pin.sxa hp hv p v hy.ge hb hl q.data q.span q.subset q.cover
 have hm:=Pin.sv1 hp hv p v hy hx hu
 have hi:=q.first
 have h₀:=q.high
 have hc:=q.aK5
 norm_num[Dual.val,Dual.unit,rat] at h₀
 norm_num[hDi.B] at hi
 unfold f8Q.scale at hc
 linarith only[q.degrees.2.2.1,q.degrees.2.2.2,(p.one_le hp.size hy.ge).trans q.base,
  h₀,hi,hm,hc,hh,pow_le_pow_left₀ (Nat.cast_nonneg _) hx' 2]
theorem suf(axis:hGo P=false)(hv:dim (ggH P)=3)(p:baC P F d)
  (hb:1≤bbg F)(v:bay P F H)(lid:srT r P)
  (cfg:m8D b.ag9.law)(ht:gdb b.ag9.law.phase h)
  (hy:1≤bbi F):n8A b P r:=by
 by_cases hx:bbh F≤5∧bbi F=1
 · exact(q.svw axis hv p hb v lid hx.2 hx.1).elim
 have hp:Parent P false:=by simpa only[axis] using q.parent
 have hg:=(q.cuts hv p).2.2.2.2.2.2
 have fg:rP4 P:=
  ⟨F,_,_,_,d,_,_,p,(v.lift.fits p.free).polar p.xy hy,v.graph.law,v.graph.akE⟩
 refine⟨.full,p.full (by omega),by simp,poB.curve (k:=13)
  ⟨axis,hv,by decide,by decide,rfl,hg,fun h=>by omega,fun h=>by omega,
   fun h=>by omega,?_,fun h=>by omega,fun h=>by omega,fun h=>by omega,fun _=>fg⟩⟩
 intro _
 have hg':0<r.G:=lt_of_lt_of_le (by norm_num[Dual.val,Dual.unit,rat]) hg
 have hy':0<b.ag9.law.tax.g₁:=by rcases cfg.aTa with ⟨_,e⟩|e<;>omega
 refine⟨hy',sue (r:=r) cfg hg' q.front ?_⟩
 have hl:∃κ₀,srH κ₀ b.ag9.law.tax.g₁∧(κ₀=66062∨κ₀=65000∧h≤1861):=by
  rcases cfg.aTa with ⟨hu,hq⟩|hq
  · exact⟨65000,.inr ⟨rfl,hq⟩,.inr ⟨rfl,by have hu:=ht.value;unfold hEw at hu;split_ifs at hu<;>omega⟩⟩
  exact⟨66062,.inl ⟨rfl,hq⟩,.inl rfl⟩
 obtain⟨κ₀,t₀,hf⟩:=hl
 have hx₀:bbh F<bb9:=by
  exact_mod_cast ((q.cuts hv p).1.trans (mul_le_mul_of_nonneg_left q.degrees.2.1 (by norm_num))).trans_lt
   (show(4:ℚ)*2920<bb9 by norm_num[bb9])
 obtain⟨hi,hu,_,_,he⟩:=q.bfR axis hv p hb
 have hh:=suh t₀ hf hx₀ hp hv p hy hb v.graph v.lift hi hu q.data q.span q.subset q.cover
 rw[(q.agv axis).1] at hh
 rw[←(q.agv axis).2.1]
 linarith only[hh,he]
end
section
variable(q:gin g w t Γ h P r)
section
include q
open srO ahk.Height
theorem stq(axis:hGo P=false)(total:264940000000000000=t.card)
  (e:srO.Data P F)(v:bay P F H)(hg:r.G≤668)
  {c:af2}(ht:gdb c.phase h)(cfg:m8D c)
  {κ₀:ℕ}(hf:κ₀=66062∨κ₀=65000∧h≤1861):
  ∃i j,srO.srN κ₀ c.phase r i j (Plane.fee θ (bbh F) (bbi F)):=by
 have hi:hDJ P=0:=by
  have h₀:=e.law.nkV e.host
  rw[e.second,Nat.cast_zero,zero_mul] at h₀
  exact(mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt e.first))
 have hr:0<ggq P:=(mul_pos (show 0<2*θ-θ^2 by norm_num[θ])
  (mul_pos (show(0:ℚ)<(↑(1:ℕ):ℚ) by norm_num)
   (show(0:ℚ)<bbf F by exact_mod_cast e.first))).trans_le (e.law.h5y e.host.prime e.host.size e.plane)
 have hu:=q.second
 norm_num[hDi.A] at hu
 have hm:ggq P≤142*r.J:=by linarith only[hu,q.degrees.1,q.degrees.2.2.2]
 have hj:ggq P≤247000:=by linarith only[hm,q.right]
 obtain⟨f,i,j,A,k,he⟩:=suk e.host v.graph
 have hs:0≤owe slots (pxe f):=pvx ..
 have h₁:1≤j:=by
  by_contra! h'
  rw[k.ssY,show j=0 by omega,Nat.cast_zero,zero_mul] at hr
  exact lt_irrefl _ hr
 have h₂:owe slots (pxe f)≤247000:=by
  rw[k.ssY] at hj
  exact(le_mul_of_one_le_left hs (show 1≤(j:ℚ) by exact_mod_cast h₁)).trans hj
 have hl:ggq P=r.swv:=(q.agv axis).2.2
 refine⟨j,_,e.agx.trans (q.agv axis).1.le,hs,Nat.cast_nonneg _,hl.symm.trans k.ssY,?_,?_,?_⟩
 · exact q.count.trans (gip.suS hf e.host k he (nkU k e.law e.first) h₂
    q.data q.span.high q.subset q.cover)
 · intro hsmall
   have h₀:=gip.sjP q.data total q.span k.prime (nkx _) hsmall q.subset
    (fun z hz=>q.cover z hz _ k.mem)
   have hb:gip.nVi 84528≤16/10000*aae.scale:=by
    norm_num[gip.nVi,V,aae.scale]
   have h₁:=(q.count.trans h₀).trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hs 3))
   apply le_of_mul_le_mul_right _ aae.gj8
   rw[mul_right_comm (16/10000:ℚ)]
   exact h₁
 have hjg:a7k P*ggq P≤668*(142*(1460-668/2)):=by
  have hu':ggq P≤142*(1460-r.G/2):=by
   linarith only[hu,q.right,q.back]
  rw[(q.agv axis).1]
  nlinarith only[mul_le_mul_of_nonneg_left hu' q.degrees.1,hg,sq_nonneg (r.G-668)]
 have ha:=e.charge hi k ((q.agv axis).1.le.trans hg) hjg hr.le q.cover q.data ht q.subset cfg.weight
 rw[(q.agv axis).1,hl] at ha
 apply le_trans _ ha
 apply mul_le_mul_of_nonneg_left _ (m7S _)
 have hx:(bbh F:ℚ)≤61/20*r.G:=by
  have h:=e.agx.trans q.base
  norm_num[Plane.fee,θ] at h
  linarith only[h,Nat.cast_nonneg (α:=ℚ) (bbi F),q.degrees.1]
 have hx':=mul_le_mul hx (hx.trans (mul_le_mul_of_nonneg_left hg (by norm_num)))
  (Nat.cast_nonneg _) (mul_nonneg (by norm_num) q.degrees.1)
 have hj':=mul_le_mul hm hj hr.le (hr.le.trans hm)
 rw[hl] at hj'
 have hres:=q.aK5
 norm_num[gc6.c,θ,f8Q.scale,aae.scale] at hres ⊢
 linarith only[hx',hj',hres,q.front,q.degrees.2.2.1,q.degrees.2.2.2]
end
section
include q
theorem sts(axis:hGo P=false)(total:264940000000000000=t.card)
  (hv:dim (ggH P)=3)(p:baC P F d)(ha:1≤bbf F)
  (hb:bbg F=0)(hy:1≤bbi F)(v:bay P F H)(lid:srT r P)
  (cfg:m8D b.ag9.law)(ht:gdb b.ag9.law.phase h):
  n8A b P r:=by
 have hp:Parent P false:=by simpa only[axis] using q.parent
 obtain rfl:=Pin.suq hp p v hy
 have hl:∃κ₀,srZ κ₀ b.ag9.law.tax.d₂∧(κ₀=66062∨κ₀=65000∧h≤1861):=by
  rcases cfg.quiet with ⟨hu,hq⟩|hq
  · exact⟨65000,.inr ⟨rfl,hq⟩,.inr ⟨rfl,by have hu:=ht.value;unfold hEw at hu;split_ifs at hu<;>omega⟩⟩
  exact⟨66062,.inl ⟨rfl,hq⟩,.inl rfl⟩
 obtain⟨κ₀,t₀,hf⟩:=hl
 have sn (hn:¬ ahk.Geo.igA .full P):bbi F=1∧bbh F≤5:=by
  by_contra hx
  exact hn (p.full (by omega))
 have small (hn:¬ ahk.Geo.igA .full P):r.G≤3:=
  (q.agv axis).1.symm.le.trans (Pin.srQ hp p v (sn hn).1 (sn hn).2)
 have hg:r.G≤668:=by
  by_cases hh:ahk.Geo.igA .full P
  · exact(lid.full hh).1.trans (by norm_num)
  exact(small hh).trans (by norm_num)
 have hx:(bbh F:ℚ)≤2100:=by
  have ht:=(p.hJt hp.size).trans q.base
  norm_num[Plane.fee,θ] at ht
  linarith only[hg,ht,Nat.cast_nonneg (α:=ℚ) (bbi F)]
 have hu:=q.second
 norm_num[hDi.A] at hu
 have hj:ggq P≤247000:=by linarith only[hu,q.degrees.1,q.right]
 have e:srO.Data P F:=⟨hp,srO.aoV hp p v hb,hv,p,ha,hb,hy,by exact_mod_cast hx,
  (mul_le_mul hx hj (by rw[(q.agv axis).2.2];exact mul_nonneg (by norm_num[hDi.A]) (sub_nonneg.mpr q.back)) (by norm_num)).trans (by norm_num)⟩
 obtain⟨i,j,hh⟩:=q.stq axis total e v hg ht cfg hf
 have kDm:srU r:=⟨q.degrees.1,(mul_nonneg (Dual.gcn _) q.degrees.2.2.1).trans q.high.le,q.back⟩
 by_cases hf':ahk.Geo.igA .full P
 · have fg:rP4 P:=
    ⟨F,_,_,_,1,_,_,p,(v.lift.fits p.free).polar p.xy hy,v.graph.law,v.graph.akE⟩
   exact⟨.full,hf',by simp,poB.curve (k:=14)
    ⟨axis,hv,by decide,by decide,rfl,(q.cuts hv p).2.2.2.2.2.2,fun h=>by omega,fun h=>by omega,
     fun h=>by omega,fun h=>by omega,fun _=>(hh.aav kDm).agx kDm t₀ cfg.linear,
     fun h=>by omega,fun h=>by omega,fun _=>fg⟩⟩
 exfalso
 refine(not_lt_of_ge (hh.low kDm cfg.limit (e.one.trans (q.agv axis).1.le) (small hf') ?_)) q.wide
 have hx':(bbh F:ℚ)≤5:=by exact_mod_cast (sn hf').2
 norm_num[Plane.fee,θ,(sn hf').1]
 linarith only[hx']
theorem oAL(axis:hGo P=false)(total:264940000000000000=t.card)
  (lid:srT r P)(cfg:m8D b.ag9.law)(ht:gdb b.ag9.law.phase h):
  n8A b P r:=by
 obtain⟨hv,F,d,p⟩:=q.plane
 have hc:=q.cuts hv p
 have hp:Parent P false:=by simpa only[axis] using q.parent
 have hx₀:bbh F<bb9:=by
  exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left q.degrees.2.1 (by norm_num))).trans_lt
   (show(4:ℚ)*2920<bb9 by norm_num[bb9])
 have br:=p.branch hp.prime (p.xy.trans_lt hx₀)
 by_cases hb:1≤bbg F
 · by_cases hy:0<bbi F
   · rcases br with hn|⟨H,v⟩
     · exact q.st8 axis hv p hb hn cfg ht
     exact q.suf axis hv p hb v lid cfg ht hy
   exact q.st8 axis hv p hb (fun hn=>(hy hn).elim) cfg ht
 have hz:bbg F=0:=by omega
 obtain⟨ha,hy⟩:=hc.2.2.2.1.resolve_left hb
 rcases br with hn|⟨H,v⟩
 · exfalso
   by_cases hg:r.G≤900
   · exact q.swx axis hv p ha hz hy hn cfg ht hg
   have hw:bbi F=1∧bbh F≤5:=by
    by_contra h'
    exact hg ((lid.full (p.full (by omega))).1.trans (by norm_num))
   exact q.svv hv p ha hz hw.1 hw.2 (le_of_not_ge hg)
 exact q.sts axis total hv p ha hz hy v lid cfg ht
end
end
end
end ahk.Certificate.a9e.Section.gin
end
end
section
namespace ahk.Certificate.a9e.a9c
open ahk.Dual
def ssC(fyq:ℕ→ℕ)(stop:ℕ):ℕ→ℕ→ℕ→ℕ
 | 0,_,b=>b
 | n+1,a,b=>
  if b≤a then b else
  let j:=(a+b)/2
  if stop≤fyq j then ssC fyq stop n a j else ssC fyq stop n (j+1) b
def ssp(b:f8P)(j:ℕ):Prop:=
 j≤b.ag9.n∧b.stop≤b.ag9.tick j∧(b.ag9.row j).G≤668*unit ∧
  (b.ag9.row j).H≤640*unit∧(b.ag9.row j).J≤640*unit
instance (b:f8P) (j:ℕ):Decidable (ssp b j):=by
 unfold ssp
 infer_instance
def svx(b:f8P):ℕ→ℕ→ℕ
 | 0,j=>j
 | k+1,j=>if ssp b j then j else svx b k (j+1)
def oAx(b:f8P):ℕ:=
 if ssp b b.ag9.n then b.ag9.n else
 let j:=ssC b.ag9.tick b.stop 16 0 b.ag9.n
 svx b (b.ag9.n-j) j
def n8w(b:f8P):Prop:=
 b.stop≤b.ag9.tick b.ag9.n∧ssp b (oAx b)
instance (b:f8P):Decidable (n8w b):=by unfold n8w;infer_instance
theorem svy{k:ℕ}{l:List Bin}{i:Bin}
  (h:n8w (gaj k i))
  (next:∀j∈l,n8w (gaj k j)):
  ∀j∈i::l,n8w (gaj k j):=by
 intro j hj
 rcases List.mem_cons.mp hj with rfl|u
 · exact h
 exact next j u
theorem stz:∀i∈f8Q.aQ9 0,n8w (gaj 0 i):=
 fun _ h=>by simp[f8Q.aQ9] at h
theorem stA:∀i∈f8Q.aQ9 1,n8w (gaj 1 i):=
 svy (i:=j1N) (show n8w f9X from by decide+kernel) <|
 svy (i:=j1O) (show n8w f97 from by decide+kernel) <|
 svy (i:=j1S) (show n8w f9F from by decide+kernel) <|
 svy (i:=j1T) (show n8w f9O from by decide+kernel) <|
 svy (i:=j1U) (show n8w f9Y from by decide+kernel) <|
 svy (i:=j1V) (show n8w f98 from by decide+kernel) <|
 svy (i:=j1W) (show n8w f9G from by decide+kernel) <|
 svy (i:=j1X) (show n8w f9P from by decide+kernel) <|
 svy (i:=j1Y) (show n8w f9Z from by decide+kernel) <|
 svy (i:=j1Z) (show n8w f99 from by decide+kernel) <|
 svy (i:=j1P) (show n8w f9H from by decide+kernel) <|
 svy (i:=j1Q) (show n8w f9Q from by decide+kernel) <|
 svy (i:=j1R) (show n8w f90 from by decide+kernel) <|
 (by simp)
theorem stB:∀i∈f8Q.aQ9 2,n8w (gaj 2 i):=
 svy (i:=j2s) (show n8w gaa from by decide+kernel) <|
 svy (i:=j2t) (show n8w f9I from by decide+kernel) <|
 svy (i:=j2v) (show n8w f9R from by decide+kernel) <|
 svy (i:=j2w) (show n8w f91 from by decide+kernel) <|
 svy (i:=j2x) (show n8w gab from by decide+kernel) <|
 svy (i:=j2y) (show n8w f9J from by decide+kernel) <|
 svy (i:=j2z) (show n8w f9S from by decide+kernel) <|
 svy (i:=j2A) (show n8w f92 from by decide+kernel) <|
 svy (i:=j2B) (show n8w gac from by decide+kernel) <|
 svy (i:=j2C) (show n8w f9K from by decide+kernel) <|
 svy (i:=j2u) (show n8w f9T from by decide+kernel) <|
 (by simp)
theorem stC:∀i∈f8Q.aQ9 3,n8w (gaj 3 i):=
 svy (i:=j21) (show n8w f93 from by decide+kernel) <|
 svy (i:=j22) (show n8w gad from by decide+kernel) <|
 svy (i:=j26) (show n8w f9L from by decide+kernel) <|
 svy (i:=j27) (show n8w f9U from by decide+kernel) <|
 svy (i:=j28) (show n8w f94 from by decide+kernel) <|
 svy (i:=j29) (show n8w f9C from by decide+kernel) <|
 svy (i:=j3a) (show n8w f9M from by decide+kernel) <|
 svy (i:=j3b) (show n8w f9V from by decide+kernel) <|
 svy (i:=j3c) (show n8w f95 from by decide+kernel) <|
 svy (i:=j3d) (show n8w f9D from by decide+kernel) <|
 svy (i:=j23) (show n8w f9N from by decide+kernel) <|
 svy (i:=j24) (show n8w f9W from by decide+kernel) <|
 svy (i:=j25) (show n8w f96 from by decide+kernel) <|
 (by simp)
theorem stD:∀i∈f8Q.aQ9 4,n8w (gaj 4 i):=
 svy (i:=j3G) (show n8w f9E from by decide+kernel) <|
 (by simp[ahk.Certificate.a9e.f9B])
theorem n9L{k:ℕ}(hk:k≤4){i:Bin}(hi:i∈f8Q.aQ9 k):
  n8w (gaj k i):=by
 interval_cases k
 · exact stz i hi
 · exact stA i hi
 · exact stB i hi
 · exact stC i hi
 · exact stD i hi
end ahk.Certificate.a9e.a9c
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.Section.gin
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual
open scoped Classical
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}
variable{b:f8P}{H:Raw}
def n8q(b:f8P)(P:Ideal R)(r:Entry):=
 ∀v,m8z v P→(v= .back→ahk.Geo.igA .back P)→idm b (hEJ r v)
theorem n9W(he:n8w b)(o:hEH b r)(bio:n8q b P r):srT r P:=by
 obtain⟨hj₀,ht₀,h₁,h₂,h₃⟩:=he.2
 have ht:=o.2.1.le.trans (val_le.mpr ht₀)
 have hg:Dual.val (b.ag9.row (oAx b)).G≤668:=by
  exact(val_le.mpr h₁).trans (by norm_num[Dual.val,Dual.unit,rat])
 have hh:Dual.val (b.ag9.row (oAx b)).H≤640:=by
  exact(val_le.mpr h₂).trans (by norm_num[Dual.val,Dual.unit,rat])
 have hj:Dual.val (b.ag9.row (oAx b)).J≤640:=by
  exact(val_le.mpr h₃).trans (by norm_num[Dual.val,Dual.unit,rat])
 constructor
 · intro h
   have u:=bio .full h (by simp) _ hj₀ ht
   exact⟨u.1.trans hg,u.2.1.trans hh,u.2.2.1.trans hj⟩
 · intro h
   exact(bio .front h (by simp) _ hj₀ ht).2.1.trans hj
 · intro h
   exact(bio .back trivial (fun _=>h) _ hj₀ ht).2.2.1.trans hj
end ahk.Certificate.a9e.Section.gin
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace baw.avW.Mixed.dQE
open ahk.Geo ahk.Certificate
open baw.baA ahk ahk.Geo
open ahk.Certificate.a9e ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open ahk.Certificate.a9e.Section.gin
open scoped Classical
def sqS:Prop:=
 ∀{g w t h m N rows i j},(s:aeS g w t h m N rows i j) →
  ∀cut,Assignment N ((ak5 h m).cost h*1000) (nUZ j) g w t cut →
  let C:=(ak5 h m).cost h*1000
  let Δ:=kR7 N C i t cut
  let aXv:=oat h m s.high
  ∀P∈hFt N C i Δ cut,
   let r:=nVa N C i aXv.aFk Δ cut P
   P≠ ⊥ → hEH (gaj (band h m) i) r →
   n8q (gaj (band h m) i) P r
def n8s:Prop:=
 ∀{g w t h m N rows i j},(s:aeS g w t h m N rows i j) →
  ∀cut,Assignment N ((ak5 h m).cost h*1000) (nUZ j) g w t cut →
  let C:=(ak5 h m).cost h*1000
  let Δ:=kR7 N C i t cut
  let aXv:=oat h m s.high
  ∀P∈hFt N C i Δ cut,
   let r:=nVa N C i aXv.aFk Δ cut P
   P≠ ⊥ → hEH (gaj (band h m) i) r →
   gin g w t (fiber Δ (aSG N C i cut) P) h P r →
   n8q (gaj (band h m) i) P r→hGo P=true →
   n8A (gaj (band h m) i) P r
theorem oaF(agt:sqS)(axis:n8s):n8F:=by
 intro g w t h m N rows i j s cut sel
 let C:=(ak5 h m).cost h*1000
 let Δ:=kR7 N C i t cut
 let aXv:=oat h m s.high
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=f8Q.mid by norm_num[median,f8Q.mid,value,ahk.Certificate.rat]) s.safe.2.2.1
 have keep:=sel.keep ht
 have q:Regular N C i j g w t Δ cut:=⟨sel,ht,keep.sub,keep.ok⟩
 have hk:band h m≤4:=by unfold baw.avW.Mixed.dQE.band;split_ifs<;>decide
 have loc:=s.sel.hFQ
 have he:10751/1000≤((ak5 h m).slope:ℚ)/1000:=by
  unfold baw.avW.Mixed.dQE.ak5
  split_ifs<;>norm_num[baw.avW.Mixed.dQE.rrA,baw.avW.Mixed.dQE.rrB,
   baw.avW.Mixed.dQE.m8P,baw.avW.Mixed.dQE.m8Q,baw.avW.Mixed.dQE.m8R]
 intro _ _ _ P hp _ hn ho
 have cap:=agt s cut sel P hp hn ho
 have u:=q.su7 s.sel aXv.aEO s.data ⟨(show 1097≤1145 by decide).trans s.low,s.high⟩ he hp hn ho
 have c:n8A (gaj (band h m) i) P (nVa N C i aXv.aFk Δ cut P):=by
  cases e:hGo P with
  | true=>exact axis s cut sel P hp hn ho u cap e
  | false=>
   obtain⟨_,v,hv,hh⟩:=n8M h m s.high
   obtain⟨_,_,h₁,h₂,h₃⟩:=(hh i loc.row).1
   have hz:=n9T hv
   have hjFrame:=n9U hv
   exact u.oAL e s.count (n9W (n9L hk loc.row) ho cap) (svD hk loc.row)
    ⟨(show 1097≤1145 by decide).trans s.low,s.high,by omega,by omega,by omega⟩
 obtain⟨v,hv,hb,hc⟩:=c
 exact⟨v,hv,hc,cap v hv hb⟩
end baw.avW.Mixed.dQE
end
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c
open ahk.Dual
namespace hFE
open ahk.aae (scale p p_pos gj8)
variable{d r x y:ℚ}{f:Tax}{i:ℕ}{q:af2}{C:Dual.avX}
def afM:ℕ→ℚ
 | 1=>13/33
 | 2=>18/43
 | 3=>77/177
 | 4=>4/9
 | 5=>83/183
 | 6=>17/37
 | 7=>22/47
 | 8=>91/191
 | 9=>47/97
 | _=>97/197
def dZu(f:Tax):=
 f.L≤55775∧1670000000≤f.ajE∧f.A 0≤5221135959472 ∧
 ∀j:Fin 10,let i:=j.val+1;let v:=afM i
        val (f.A i)*val 101000000*p≤(2*v-2*v^2)/(4001/1000)*scale ∧
        (2*v-v^2)*f.L*val 101000000/274860000/(4001/1000)*scale≤val (f.U i)*val 101000000*p
instance (f:Tax):Decidable (dZu f):=by unfold dZu;infer_instance
theorem tangent(e v:ℚ)(he:0≤e):
  ((2*v-v^2)*e-v^2)/(4001/1000)≤e^2/(4001/1000*(1+e)):=by
 rw[div_le_div_iff₀ (by norm_num) (by positivity)]
 linarith only[sq_nonneg (e-v*(1+e))]
theorem support(hd:0<d)(h:dZu f)(hi:1≤ i)(hj:i≤10):
  min (val (f.A 0)-val (f.U 0)*d) (val (f.A i)-val (f.U i)*d)*val 101000000*p ≤
   a5d (f.L*(val 101000000*d))*scale:=by
 let e:=max 0 (1-f.L*(val 101000000*d)/274860000)
 change _≤ min (10/89) (e^2/(4001/1000*(1+e)))*scale
 rw[min_mul_of_nonneg _ _ gj8.le,min_mul_of_nonneg _ _ (gcn _),
  min_mul_of_nonneg _ _ p_pos.le]
 apply le_min
 · apply min_le_of_left_le
   apply(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((sub_le_self _ (mul_nonneg (gcn _) hd.le)).trans (val_le.mpr h.2.2.1)) (gcn _)) p_pos.le).trans
   norm_num[val,unit,Certificate.rat,p,scale]
 apply min_le_of_right_le
 apply le_trans _ (mul_le_mul_of_nonneg_right (tangent e (afM i) (le_max_left _ _)) gj8.le)
 have ht:=h.2.2.2 ⟨i-1,by omega⟩
 dsimp only at ht
 rw[Nat.sub_add_cancel hi] at ht
 have h₀:0≤2*afM i-(afM i)^2:=by
  unfold afM
  split<;>norm_num
 have he:1-f.L*(val 101000000*d)/274860000≤e:=le_max_right _ _
 linarith only[ht.1,mul_le_mul_of_nonneg_right ht.2 hd.le,
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he h₀) gj8.le]
theorem aOe(hd:0<d)(hc:d*r≤val f.C)(hl:f.L≤68998)(hv:f.C≤1960000000):
  (52152-max 0 (209/10-280*r)*d)*val 101000000*p ≤
   a5d (f.L*(val 101000000*d))*scale:=by
 let e:=max 0 (1-f.L*(val 101000000*d)/274860000)
 have he:0≤e:=le_max_left _ _
 have hh:1-(68998:ℚ)*(101/100*d)/274860000≤e:=by
  apply le_trans _ (le_max_right _ _)
  have hb:(f.L:ℚ)≤68998:=by exact_mod_cast hl
  norm_num[val,unit,Certificate.rat]
  linarith only[mul_le_mul_of_nonneg_right hb hd.le]
 have ht:d*r≤196/10:=hc.trans ((val_le.mpr hv).trans (by norm_num[val,unit,Certificate.rat]))
 have h₁:=mul_le_mul_of_nonneg_right (le_max_right (0:ℚ) (209/10-280*r)) hd.le
 change _≤ min (10/89) (e^2/(4001/1000*(1+e)))*scale
 rw[min_mul_of_nonneg _ _ gj8.le]
 apply le_min
 · have h₀:=mul_nonneg (le_max_left (0:ℚ) (209/10-280*r)) hd.le
   norm_num[val,unit,Certificate.rat,p,scale]
   linarith only[h₀]
 refine le_trans ?_ (mul_le_mul_of_nonneg_right (tangent e (46/100) he) gj8.le)
 norm_num[val,unit,Certificate.rat,p,scale]
 linarith only[hh,ht,h₁,hd]
theorem gxr(hd:0<d)(hc:d*r≤val f.C)(h:dZu f):
  (52152-f.gbH r*d)*val 101000000*p≤a5d (f.L*(val 101000000*d))*scale:=by
 have old:(52152-val f.ajE*d)*val 101000000*p≤a5d (f.L*(val 101000000*d))*scale:=by
  apply le_trans _ (mul_le_mul_of_nonneg_right (sl6
   (mul_nonneg (Nat.cast_nonneg f.L) (mul_nonneg (gcn 101000000) hd.le))) gj8.le)
  have h₁:=mul_le_mul_of_nonneg_right (val_le.mpr h.2.1) hd.le
  have h₂:=mul_le_mul_of_nonneg_right (show(f.L:ℚ)≤55775 by exact_mod_cast h.1) hd.le
  norm_num[val,Certificate.rat,unit,p,scale] at h₁ ⊢
  linarith only[hd,h₁,h₂]
 unfold Tax.gbH
 split
 · rename_i hcfg
   rcases min_choice (val f.ajE) (max 0 (209/10-280*r)) with he|he
   · rw[he];exact old
   rw[he];exact aOe hd hc hcfg.1 hcfg.2
 exact old
open hEk
variable{e:Entry}{b:Bounds}{E z f' u:ℚ}
theorem cost(hd:0<d)(hr:0<r)(hs:C.Span q.phase (val 101000000*d))
  (ht:(x-y*d)*val 101000000*p≤a5d (q.tax.L*(val 101000000*d))*scale)
  (hn:f'*max 0 (d-b.tick)≤C.n)(hz:z≤C.N)(hz':0≤z)
  (hx:val b.z*z≤hDi.B*f'):
  max 0 (ga7 x (val b.z) b.tick r d-y*r)*z≤r*(Card.mass C):=by
 have hc:(x/d-y)*C.N≤C.H:=by
  apply le_of_mul_le_mul_right _ (mul_pos (val_pos (show 0<101000000 by decide)) p_pos)
  apply le_of_mul_le_mul_right _ hd
  change a5d (q.tax.L*(val 101000000*d))*C.N*scale≤val 101000000*d*p*C.H at hs
  field_simp
  linarith only[hs,mul_le_mul_of_nonneg_right ht C.afs]
 have hm:(x/d-y)*z≤C.H:=by
  rcases le_total 0 (x/d-y) with ha|ha
  · exact(mul_le_mul_of_nonneg_left hz ha).trans hc
  exact(mul_nonpos_of_nonpos_of_nonneg ha hz').trans C.height
 rw[max_mul_of_nonneg _ _ hz',zero_mul]
 apply max_le (mul_nonneg hr.le (hEC C))
 unfold ga7 Card.mass
 rw[←div_mul_eq_mul_div]
 have h₁:=mul_le_mul_of_nonneg_right hx (le_max_left 0 (d-b.tick))
 have h₂:=mul_le_mul_of_nonneg_left hn hEk.hEi.le
 linarith only[mul_le_mul_of_nonneg_left hm hr.le,mul_le_mul_of_nonneg_left h₁ hr.le,
  mul_le_mul_of_nonneg_left h₂ hr.le]
theorem hFJ(hd:0<d)(hc:d*r≤val q.tax.C)(hs:C.Span q.phase (val 101000000*d))
  (hn:f'*max 0 (d-b.tick)≤C.n)(hz:z≤C.N)(hz':0≤z)
  (hx:val b.z*z≤hDi.B*f')(hf:hEk.Frame q.phase E)(ha:gaV e r)
  (h:dZu q.tax)(hi:1≤ i)(hj:i≤10)(hu:u≤q.lower b i r d):
  u*z≤Card.q C E e.t:=by
 apply(mul_le_mul_of_nonneg_right hu hz').trans
 unfold af2.lower
 rw[mul_assoc]
 have h₁:val q.tax.axis*(r*Card.mass C)≤Card.q C E e.t:=by
  apply(le_div_iff₀ (hEk.norm_pos hf.positive)).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_right ha.2.2 (hEC C))
  have hf':val q.tax.axis*hEk.norm E≤1:=hf.axis
  linarith only[mul_le_mul_of_nonneg_right hf' (mul_nonneg ha.2.1.le (hEC C))]
 apply le_trans _ h₁
 apply mul_le_mul_of_nonneg_left _ (gcn _)
 rw[max_mul_of_nonneg _ _ hz',min_mul_of_nonneg _ _ hz']
 refine max_le ?_ (cost hd ha.2.1 hs (gxr hd hc h) hn hz hz' hx)
 have hs':=support hd h hi hj
 rcases min_choice (val (q.tax.A 0)-val (q.tax.U 0)*d) (val (q.tax.A i)-val (q.tax.U i)*d) with h₀|h₀
 · rw[h₀] at hs'
   exact min_le_of_left_le (cost hd ha.2.1 hs hs' hn hz hz' hx)
 rw[h₀] at hs'
 exact min_le_of_right_le (cost hd ha.2.1 hs hs' hn hz hz' hx)
open Plane
def narrow(j f:ℚ):=j/f+f/θ+1
variable{j:ℚ}
theorem agE(hxy:y≤x)(hy:1≤y)(hj:0≤j)(hf:f'=fee θ x y):
  Room θ x y j (narrow j f'):=by
 have hy':0≤y:=by linarith only[hy]
 have hx:=hy'.trans hxy
 have hp:0<f':=by linarith only[hy,hf,slope.gdq hxy]
 have h₀:=div_nonneg hj hp.le
 have hu:x≤f'/θ:=by
  apply(le_div_iff₀ θ_pos).mpr
  rw[hf]
  unfold fee θ
  linarith only[hy']
 have hw:y≤θ*(f'/θ):=by
  rw[mul_div_cancel₀ _ θ_pos.ne',hf]
  exact slope.gdq hxy
 refine⟨by unfold narrow;linarith only[hu,h₀],?_,?_,?_⟩
 · unfold narrow
   linarith only[hw,mul_nonneg θ_pos.le h₀,θ_pos]
 · have h₃:area x y≤f'/θ*f':=by
    apply le_of_mul_le_mul_right _ θ_pos
    rw[mul_right_comm,div_mul_cancel₀ _ θ_pos.ne',hf]
    unfold fee area θ
    linarith only[sq_nonneg (x-y),sq_nonneg y]
   rw[←hf]
   unfold narrow
   linarith only[h₃,hx,hy',hp,div_mul_cancel₀ j hp.ne']
 · intro _
   have h₄:=hf.le.trans (slope.hJt hxy)
   unfold narrow
   linarith only[hx,div_mul_cancel₀ j hp.ne',mul_le_mul_of_nonneg_left h₄ h₀,
    mul_le_mul_of_nonneg_right hu hx]
theorem ag9(hs:C.hFF q.phase x y j)(hf:hEk.Frame q.phase E)
  (hc:Card.Cartesian C q.phase E e.t)(ha:gaV e r)
  (hxy:y≤x)(hy:1≤y)(hj:0≤j)(hn:j≤C.n)
  (he:f'=fee θ x y)(h₆:f'/θ+1≤b.tick)
  (hz:z≤C.N)(hz':0≤z)(hx:val b.z*z≤hDi.B*f')
  (h:dZu q.tax)(hi:1≤ i)(hi':i≤10)
  (hu:∀d,0<d→d*r≤val q.tax.C→u≤q.lower b i r d):
  u*z≤Card.q C E e.t:=by
 let D:=(E+2)/(e.t-val 215000)
 let d:=min D (narrow j f')
 have hd:0<D:=div_pos (by linarith only[hf.positive]) (hEk.aNJ ha)
 have hp:0<f':=by linarith only[hy,he,slope.gdq hxy]
 have hw:=agE hxy hy hj he
 have hv:0<narrow j f':=by linarith only[hw.horizontal,hxy,hy]
 have ht:d*r≤val q.tax.C:=by
  have h₁:d*r≤D*(e.t-val 215000):=mul_le_mul (min_le_left _ _) ha.2.2 ha.2.1.le hd.le
  unfold D at h₁
  rw[div_mul_cancel₀ _ (hEk.aNJ ha).ne'] at h₁
  have h₂:1≤val 101000000:=by norm_num[val,unit,Certificate.rat]
  exact h₁.trans ((le_mul_of_one_le_left (by linarith only[hf.positive]) h₂).trans hf.ga9)
 have hn':f'*max 0 (d-b.tick)≤C.n:=by
  have h₂:d≤narrow j f':=min_le_right _ _
  unfold narrow at h₂
  have h₃:d-b.tick≤j/f':=by linarith only[h₆,h₂]
  rw[mul_max_of_nonneg _ _ hp.le,mul_zero]
  exact max_le C.degree ((mul_le_mul_of_nonneg_left h₃ hp.le).trans
   ((mul_div_cancel₀ j hp.ne').le.trans hn))
 have hd':0<d:=lt_min hd hv
 refine hFJ hd' ht ?_ hn' hz hz' hx hf ha h hi hi' (hu d hd' ht)
 rcases min_choice D (narrow j f') with h₁|h₁
 · change d=D at h₁
   rw[h₁]
   exact hc.1
 · change d=narrow j f' at h₁
   rw[h₁]
   exact hs _ hw
end hFE
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open scoped Classical
variable{M G C f h height:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:f8P}{base:Scheme}
variable{J:Ideal R}{τ E r:ℚ}{g:a5j}{w:K}{t Γ:Finset K}
variable{e:Entry}{c:Children N C i j}{a:Bounds}
theorem hFI{I:Finset (Ideal R)}{x:Ideal R→ℚ}{z:ℚ}
  (hz:0≤z)(hn:∀J∈I,0≤x J)(hu:z≤ ∑J∈I,x J):
  z≤ ∑J∈I,min z (x J):=by
 by_cases h:∀J∈I,x J≤z
 · exact hu.trans (sum_le_sum fun J hj=>le_min (h J hj) le_rfl)
 push Not at h
 obtain⟨J,hj,hm⟩:=h
 exact(le_min le_rfl hm.le).trans (single_le_sum (f:=fun J=>min z (x J))
  (fun K hk=>le_min hz (hn K hk)) hj)
theorem Batch.hFH(u:Batch c g w t E e)(q:oAm g w t N C i j E p)
  (he:0≤e.N)
  (hx:∀J∈u.nodes,c.dim J=1→ ∀r,gaV e r→ ∀m,1≤ m→m≤10 →
   ∀z,(∀d,0<d→d*r≤val p.ag9.law.tax.C→z≤p.ag9.law.lower a m r d) →
   z*min e.N (c.afs J (u.fibre J))≤c.pay E J):
  p.ag9.law.gaP a e:=by
 intro r hr m hm hm' z hz
 have hl:0≤p.ag9.law.limit r:=by
  unfold af2.limit
  exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_left ..))
 have hp:0≤p.ag9.law.dHd z r:=
  le_min hl (le_max_of_le_left (p.ag9.law.phase.hEa hr.2.1.le))
 have ht:=hFI he (fun _ _=>le_max_left ..) (u.count hr.1)
 apply(mul_le_mul_of_nonneg_left ht hp).trans
 apply le_trans _ u.agx
 rw[mul_sum]
 apply sum_le_sum
 intro J hj
 have hn:0≤c.afs J (u.fibre J):=le_max_left ..
 have hle:=mul_le_mul_of_nonneg_left (min_le_right e.N (c.afs J (u.fibre J))) hp
 rcases c.valid J (u.some hj) with ⟨hd,_⟩|⟨hd,_⟩
 · apply hle.trans
   apply(mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans
   have hh:value 900000≤c.hEc J+value 215000:=by rw[u.time J hj,sub_add_cancel];exact hr.1.le
   have hh':r≤c.hEc J:=by rw[u.time J hj];exact hr.2.2
   have hx':=q.lines c J (u.some hj) hd _ (u.subset J hj) (u.afe J hj) hh r hr.2.1 hh'
   simpa only[Children.afs,Children.ajE,Children.pay,hd,zero_ne_one,if_false,
    hDi.gxr,hDi.due] using hx'
 · apply(mul_le_mul_of_nonneg_right (min_le_right _ _) (le_min he hn)).trans
   rw[max_mul_of_nonneg _ _ (le_min he hn)]
   exact max_le ((mul_le_mul_of_nonneg_left (min_le_right _ _) (p.ag9.law.phase.hEa hr.2.1.le)).trans
    (q.face c J (u.some hj) hd _ (u.subset J hj) (u.afe J hj) e r hr (u.time J hj)))
    (hx J hj hd r hr m hm hm' z hz)
end ahk.Certificate.a9e.a9c
end
end
section
section
section
noncomputable section
namespace ahk.Certificate.a9e.a9c
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Dual
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable{M G C f h height:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:f8P}{base:Scheme}
variable{P:Ideal R}{F:R}{d:ℕ}{E:ℚ}{g:a5j}{w:K}{t:Finset K}
variable{e:Entry}{c:Children N C i j}{a:Bounds}
theorem Batch.oap(u:Batch c g w t E e)(s:idp N G C E L f (f8Q.aQ9 laneNo) i j)
  (ok:rNW p E height)(hh:h≤height)(lo:1097≤h)(hi:h≤5588)
  (pk:gc8 g w t h)(fit:nbS p i base E)(hM:5411000≤M)
  (hc:hFE.dZu p.ag9.law.tax)(he:0≤e.N)
  (aCG:∀J∈u.nodes,P≤J)(pl:baC P F d)(hy:1≤bbi F)
  (hq:Plane.fee θ (bbh F) (bbi F)/θ+1≤a.tick)
  (hx:val a.z*e.N≤hDi.B*Plane.fee θ (bbh F) (bbi F)):
  p.ag9.law.gaP a e:=by
 apply u.hFH (ok.service lo hi hh pk s fit hM) he
 intro J hj hd r hr m hm hm' z hz
 have π:=u.ak5 s ok hh lo hi pk fit hM hj hd hr.1
 have hvalid:=c.valid J (u.some hj)
 rw[hd] at hvalid
 have hp:hEX J:=(hvalid.resolve_left (by simp)).2
 obtain⟨hf,hm₀,h₁,h₂,h₃⟩:=ok
 have hjc:=n9T hh
 have hjFrame:=n9U hh
 have arY:gdb p.ag9.law.phase h:=⟨lo,hi,by omega,by omega,by omega⟩
 have frame:=hEk.frame hf
 have ht:i.hi≤8420:=fit.1.symm.trans_le (hm₀.trans (by decide))
 have ga9:=hEk.hFM (p:=p) s c (u.some hj) hd hp ht hM hr.1 (u.time J hj) pk arY frame
  (u.subset J hj) (u.afe J hj)
 have h₀:=π.hHo pl.prime (aCG J hj pl.mem) pl.free hy
 let B:=hF6 J π.size.le (u.fibre J).card
 have hq':=hFE.ag9 (z:=min e.N B.N) h₀ frame ga9 hr (by exact_mod_cast pl.xy)
  (by exact_mod_cast hy) (hF5 (hHn π.prime π.size π.dGM true).le)
  (hHm π.prime π.size π.dGM true) rfl hq (min_le_right _ _) (le_min he B.afs)
  ((mul_le_mul_of_nonneg_left (min_le_left _ _) (gcn a.z)).trans hx) hc hm hm' hz
 unfold hEk.Card.q at hq'
 unfold Children.afs Children.ajE Children.pay
 rw[hd,if_pos rfl,u.time J hj]
 change _≤(e.t-value 215000)*((hFY J+hDi.B*hFx J)/hEk.norm E)
 rw[←mul_div_assoc]
 exact hq'
end ahk.Certificate.a9e.a9c
end
/- AtlasAxisMix71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.avX}{cv:κ→ Curve}
theorem srd{A:System}(hp:Parent P true)(ha:amg A):mixed P [T,A,T]=0:=by
 let:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
 have hs:=srz hp.dGM
 have hm:=hE9 fAI hp.prime (rY1 hp.prime hs)
 rw[hp.size,Fintype.card_fin] at hm
 have hj:dim (P.map (dIt fAI Ω))≤2:=by omega
 have h₁:=ha.rSJ (Generic 1) (dIt fAI Ω)
 have he:=hJv (l:=[fyZ (Generic 1) (dIt fAI Ω) A])
  (by simpa[hEW] using h₁) hj (ptD (Fin 4) (Generic 1)) 0
 rw[pow_zero,Nat.cast_zero,zero_mul] at he
 rw[rTt hp.size.le hGD ha hGD,rTt hp.size.le ha hGD hGD,
  sro hp.prime hs ((gdW ha).cons hGD)
   (by simp[hp.size]),List.map_cons,List.map_cons,List.map_nil,sqU,he]
theorem sqX(hp:Parent P true):
  mixed P [«Y»,T,S] = mixed P [«Y»,S,T] :=
 ptn ((hDS hGD geD).cons hDM) hp.size.le
  ((List.Perm.swap S T []).cons _)
theorem sq7(hp:Parent P true):
  mixed P [S,rPC,rPC]=88024^2*(hDJ P+2*hDi.B*a7k P):=by
 have hv:=hDM.mul (hGD.pow 276800)
 rw[rST,pth geD hv geD hp.size,
  rTt hp.size.le hv geD geD,rTt hp.size.le geD geD hv,
  rSO hp.prime hp.size (geO hp.dGM) hv,
  rSO hp.prime hp.size (geO hp.dGM) geD,
  rTt hp.size.le hv hv geD,rTt hp.size.le hv geD hv,
  pth geD hDM hGD hp.size,rTw hp.prime hp.size hp.dGM,
  hDJ,a7k,hDi.B]
 push_cast
 ring
theorem sq8(hp:Parent P true):
  mixed P [T,rPC,rPC]=88024^2*(ggq P+2*hDi.A*a7k P):=by
 have hv:=hDM.mul (geD.pow 3120000)
 rw[ahk.Certificate.a9e.Section.rPc,pth hGD hv hGD hp.size,
  rTt hp.size.le hv hGD hGD,rTt hp.size.le hGD hGD hv,
  srd hp hv,srd hp hGD,
  rTt hp.size.le hv hv hGD,rTt hp.size.le hv hGD hv,
  pth hGD hDM geD hp.size,
  rTt hp.size.le geD hGD geD,rTt hp.size.le hGD geD geD,
  srA hp.prime hp.size hp.dGM,sqX hp,
  ggq,a7k,hDi.A]
 push_cast
 ring
end ahk.Geo
end
end
/- AtlasAxisIndex71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.avX}{cv:κ→ Curve}
theorem sra : «Y» ≤ rPC := by
 intro f hf
 obtain⟨h₁,h₂,h₃⟩:=(ba9 slots).mp hf
 apply(ba9 slots).mpr
 exact⟨h₁,h₂,fun i=>(h₃ i).trans (by fin_cases i<;>exact Nat.zero_le _)⟩
theorem sq0(hp:Parent P true):
  2*88024*a7k P≤mixed P [S*T,S*T,rPC]:=by
 have hd:=hp.size.le
 have hg:=geD.mul hGD
 have he:=hJu (hDS hg hg) hd hDM (show amg rPC from hFj ..)
  sra
 rw[rTt hd hDM hg hg,rTt hd (show amg rPC from hFj ..) hg hg] at he
 apply le_trans _ he
 rw[ptm (hDS hg hDM) hd geD hGD,rTt hd geD hg hDM,
  rTt hd hGD hg hDM,ptm (hDS hDM geD) hd geD hGD,
  ptm (hDS hDM hGD) hd geD hGD,
  rTt hd hGD hDM geD,rTt hd geD hDM hGD,sqX hp,a7k]
 linarith only[gdM (I:=P) ((hDS hDM geD).cons geD) hd,
  gdM (I:=P) ((hDS hDM hGD).cons hGD) hd]
def hDY (P : Ideal R) : ℚ := mixed P [«Y»,«Y»,«Y»]/88024^3
theorem hDm(hp:Parent P true)(h:0≤a7k P):
  hDY P*(2*a7k P) ≤
   (hDJ P+ggq P+2*(hDi.A+hDi.B)*a7k P)^2:=by
 have hv:amg rPC:=hFj ..
 have he:=srt hp.prime hv (geD.mul hGD) (srs slots Ω baw.avW.baD.aEO)
  (n:=1) hp.size
 change mixed P [rPC,rPC,rPC]*mixed P [S*T,S*T,rPC] ≤
  mixed P [S*T,rPC,rPC]^2 at he
 rw[ptm (hDS hv hv) hp.size.le geD hGD,
  sq7 hp,sq8 hp] at he
 have hm:=k1V P hDM hv sra
 rw[deg,deg,hp.size] at hm
 have hl:=mul_le_mul hm (sq0 hp) (by positivity)
  (gdM ((hDS hv hv).cons hv) hp.size.le)
 change mixed P [«Y»,«Y»,«Y»] * _ ≤ mixed P [rPC,rPC,rPC] * _ at hl
 unfold hDY
 linarith only[he,hl]
end ahk.Geo
end
end
/- AtlasAxisSeed71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.avX}{cv:κ→ Curve}
theorem sqY(hp:P.IsPrime)(hd:dim P=2)(hi:lWr P≠ ⊥):
  hFx P=0:=by
 let π:MvPolynomial (Fin 2) Ω →ₐ[Ω] R:=MvPolynomial.rename (rqv slots)
 let W (i:Fin 2):=j4Q Ω (MvPolynomial.X i:MvPolynomial (Fin 2) Ω)
 have hw (i:Fin 2):amg (W i):=m6V _
 have ht:(lWr P).IsPrime:=hp.comap _
 have hv:=hHz (show(⊥ : Ideal (MvPolynomial (Fin 2) Ω)).IsPrime from inferInstance)
  (bot_lt_iff_ne_bot.mpr hi) ht.ne_top
 rw[pwB,Fintype.card_fin] at hv
 have hl:hEW [W 0,W 1]:=
  ((show hEW [] from by simp[hEW]).cons (hw 1)).cons (hw 0)
 have he:=sru hp π _ hl hd.le hv
 have eq (i:Fin 2):carry π (W i)=j4Q Ω (MvPolynomial.X (rqv slots i):R):=by
  unfold carry W j4Q π
  rw[Submodule.map_span]
  simp only[Set.image_insert_eq,Set.image_singleton,AlgHom.toLinearMap_apply,
   map_one,MvPolynomial.rename_X]
 simp only[List.map_cons,List.map_nil,eq] at he
 rw[hFx,rOM,ps9]
 exact he
theorem sq1(hp:P.IsPrime)(hd:dim P=2)(hi:lWr P≠ ⊥):
  rPM S P 1=hFY P∧rPM T P 1=hF3 P:=by
 have hs:mixed P [S,S]=0:=by rw[rOM,srE hp hd.le]
 have ht:mixed P [T,T]=0:=by rw[ps9,srE hp hd.le]
 have hn:mixed P [S,T]=0:=sqY hp hd hi
 have hn':mixed P [T,S]=0:=
  (ptn (hDS hGD geD) hd.le (List.Perm.swap _ _ _)).trans hn
 simp only[rPM,List.replicate_succ,List.replicate_zero,pow_one,hFY,hF3]
 constructor
 · rw[rST,srD geD (hDM.mul (hGD.pow _)) geD hd,
    pto (gdW geD) hd.le hDM hGD,hs,hn',mul_zero,mul_zero,add_zero,add_zero]
 rw[ahk.Certificate.a9e.Section.rPc,srD hGD (hDM.mul (geD.pow _)) hGD hd,
  pto (gdW hGD) hd.le hDM geD,ht,hn,mul_zero,mul_zero,add_zero,add_zero]
end ahk.Geo
end
end
/- AtlasAxisArea71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.avX}{cv:κ→ Curve}
def saf (P : Ideal R) : ℚ := mixed P [«Y»,«Y»]/88024^2
theorem srx(hd:dim P=2):0≤ saf P:=
 div_nonneg (gdM (hDS hDM hDM) hd.le) (by positivity)
theorem sqW(hp:P.IsPrime)(hd:dim P=2)(hi:lWr P≠ ⊥):
  ahk.Certificate.a9e.Section.rON P 2=saf P+2*hDi.A*hFY P+2*hDi.B*hF3 P:=by
 have hw:amg rPC:=hFj ..
 have h₁:=(sq1 hp hd hi).1
 have h₂:=(sq1 hp hd hi).2
 simp only[rPM,List.replicate_succ,List.replicate_zero,pow_one,hFY,hF3] at h₁ h₂
 have he : mixed P [rPC,rPC] = mixed P [«Y»,rPC]+
   3120000*mixed P [S,rPC]+276800*mixed P [T,rPC]:=by
  conv_lhs=>arg 2;lhs;rw[ahk.Certificate.a9e.Section.rPc]
  rw[pto (gdW hw) hd.le (hDM.mul (geD.pow _)) hGD,
   pto (gdW hw) hd.le hDM geD]
  push_cast
  rfl
 have ht : mixed P [«Y»,rPC] = mixed P [«Y»,«Y»]+3120000*mixed P [«Y»,S]+276800*mixed P [«Y»,T] := by
  rw[ahk.Certificate.a9e.Section.rPc,srD hDM (hDM.mul (geD.pow _)) hGD hd,
   pto (gdW hDM) hd.le hDM geD,
   ptn (hDS geD hDM) hd.le (List.Perm.swap _ _ _)]
  push_cast
  rfl
 rw[ahk.Certificate.a9e.Section.rON,deg,hd,saf,hFY,hF3,hDi.A,hDi.B]
 simp only[List.replicate_succ,List.replicate_zero]
 linarith only[he,ht,h₁,h₂]
end ahk.Geo
end
end
/- AtlasAxisThin71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.avX}{cv:κ→ Curve}
def hDk(u:ℚ)(P:Ideal R):=
 u*aae.p*hFY P+hFx P+800000*hF3 P+38*saf P
theorem sre{u:ℚ}(hd:dim P=2)(hu:0≤u):
  hF4 P≤hDk u P:=by
 have hl:=mul_nonneg (mul_nonneg hu (show 0≤aae.p by norm_num[aae.p])) (rQQ hd.le)
 rw[hF4,hDk]
 linarith only[hl,srx hd]
theorem srb{u:ℚ}(hu:7≤u)(hp:P.IsPrime)(hd:dim P=2)
  (hi:lWr P≠ ⊥)(hj:hF3 P≤3490000)(hz:On g s P Γ):
  (Γ.card:ℚ)≤hDk u P:=by
 have h₀:0≤hDk u P:=
  (hG1 hd.le).trans (sre hd (by linarith only[hu]))
 have e:=sq1 hp hd hi
 have h₁:=rQQ hd.le
 have h₂:=rQR hd.le
 have h₃:=srx hd
 have h₄:=hF5 hd.le
 have h₅:=mul_le_mul_of_nonneg_right hu h₁
 unfold hDk aae.p
 by_cases hn:gdy P 3
 · by_cases ht:geN∈P
   · rcases Γ.eq_empty_or_nonempty with rfl|⟨v,hv⟩
     · simp only[Finset.card_empty,Nat.cast_zero];exact h₀
     have hm:P≤bhv g s v:=fun _ hh=>hz v hv _ hh
     have he:=rSs hp (d:=1) hd hn ht hm
     rw[e.2,pow_one] at he
     norm_num[bb9] at he
     linarith only[he,hj]
   have he:=rSL hp (d:=1) hd hi ht hz
   rw[e.1,e.2,pow_one] at he
   norm_num[bb9] at he
   linarith only[he,h₁,h₂,h₃,h₄,h₅]
 have hh:=rSm hp hd
 rw[sqW hp hd hi,hDi.A,hDi.B] at hh
 linarith only[hh,psZ hz hn,h₁,h₂,h₃,h₄,h₅]
end ahk.Geo
end
end
/- AtlasAxisRead71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.avX}{cv:κ→ Curve}
variable{J:Ideal R}{Q N D₀:R}
def hDe(P:Ideal R)(F:R)(w:ℚ):Prop:=
 ∀Q N D₀,Flow.pud P F Q N D₀→Q∉P →
  ∀J:Ideal R,J.IsPrime→dim J=2→ P≤J→Q∈J→lWr J= ⊥ →
   ∃k:Bool,hHs (apx k J) w
theorem sq6(hp:Parent P true)(p:baC P F d)
  (hx:bbh F≤5)(hy:bbi F=1):
  hDe P F (2*a7k P/θ):=by
 intro Q N D₀ r hn J hj hJ hl hm hi
 have hr:=p.proper hp.prime hp.size hp.dGM r.polar hn hj hJ hl hm (hHm hj hJ hi false)
 have he:=(p.rQj hp.size).ge
 rw[hy,Nat.cast_one] at hr he
 have h₀:=p.one_le hp.size (by omega)
 have h₁:=hr.bct Dual.slope (by exact_mod_cast (show bbh F≤6 by omega)) he
 refine⟨false,rQJ ?_ (h₁.trans (le_add_of_nonneg_right zero_le_one))⟩
 unfold θ
 linarith only[h₀]
theorem oAt(hp:Parent P true)(p:baC P F d)(hy:1≤bbi F)
  (hy':2≤bbi F∨4≤bbh F):
  hDe P F (a7k P/Plane.a θ):=by
 intro Q N D₀ r hn J hj hJ hl hm hi
 have hr:=p.proper hp.prime hp.size hp.dGM r.polar hn hj hJ hl hm (hHm hj hJ hi true)
 refine⟨true,rQu hi p.prime (hl p.mem) p.free hy (hr.high Dual.slope ?_ (p.rQj hp.size).ge)⟩
 exact_mod_cast (show 2≤bbi F∨4≤bbh F by omega)
end ahk.Geo
end
end
/- AtlasAxisRate71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.avX}{cv:κ→ Curve}
variable{J:Ideal R}{w u v a b r:ℚ}
structure hDc(w u:ℚ):Prop where
 positive:0<101/100*w
 af6:101/100*w≤3252
 hDX:7≤u
 pay:101/100*w≤a5d (72936*(101/100*w))*u
theorem oAq(hv:1≤v)(ha:v≤a)(hb:0<b)(hr:7≤r)
  (h₁:101/100*b*a≤3252)
  (h₂:101/100*b≤a5d (72936*(101/100*b*a))*r):
  hDc (b*v) (r*v):=by
 have h₀:0<v:=by linarith only[hv]
 have hr':0<r:=by linarith only[hr]
 have hl:=mul_le_mul_of_nonneg_left ha (show(0:ℚ)≤101/100*b by positivity)
 rw[mul_assoc (101/100:ℚ) b v] at hl
 refine⟨by positivity,hl.trans h₁,hr.trans (le_mul_of_one_le_right hr'.le hv),?_⟩
 have he:=m7e (mul_le_mul_of_nonneg_left hl (by norm_num:(0:ℚ)≤72936))
 rw[←mul_assoc,←mul_assoc _ r]
 rw[←mul_assoc (101/100:ℚ) b v] at he
 exact mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_right he hr'.le)) h₀.le
theorem oAs(hv:1≤v)(ha:v≤185):
  hDc (v/Plane.a θ) (40*v):=by
 rw[show v/Plane.a θ=1/Plane.a θ*v by ring]
 apply oAq hv ha<;>norm_num[Plane.a,θ,a5d,max_def,min_def]
theorem sq5(hv:1≤v)(ha:v≤228):
  hDc (2*v/θ) (105*v):=by
 rw[show 2*v/θ=2/θ*v by ring]
 apply oAq hv ha<;>norm_num[θ,a5d,max_def,min_def]
theorem sq4(hv:1≤v)(ha:v≤93):
  hDc (2*v/θ) (64*v):=by
 rw[show 2*v/θ=2/θ*v by ring]
 apply oAq hv ha<;>norm_num[θ,a5d,max_def,min_def]
theorem oAr(hv:1≤v)(ha:v≤82):
  hDc (v/Plane.a θ) (34*v):=by
 rw[show v/Plane.a θ=1/Plane.a θ*v by ring]
 apply oAq hv ha<;>norm_num[Plane.a,θ,a5d,max_def,min_def]
theorem hDc.agx(r:hDc w u)(hc:c.L≤72936)
  {D:Dual.avX}(hd:D.Span c (val 101000000*w)):
  D.N*aae.scale≤u*aae.p*D.H:=by
 rw[Dual.avX.Span,show val 101000000=101/100 by norm_num[val,Certificate.rat,unit]] at hd
 have hw:=r.positive
 have hp:=r.pay
 have hL:(c.L:ℚ)≤72936:=by exact_mod_cast hc
 have h₁:=m7e (mul_le_mul_of_nonneg_right hL hw.le)
 have hu:0≤u:=by linarith only[r.hDX]
 have h₂:=hp.trans (mul_le_mul_of_nonneg_right h₁ hu)
 have h₃:0<a5d (↑c.L*(101/100*w)):=by
  by_contra! hh
  exact(not_lt_of_ge (h₂.trans (mul_nonpos_of_nonpos_of_nonneg hh hu))) hw
 apply le_of_mul_le_mul_left _ h₃
 rw[←mul_assoc _ D.N _,←mul_assoc _ (u*aae.p) _,←mul_assoc _ u aae.p]
 exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ aae.p_pos.le) D.height)
end ahk.Geo
end
end
/- AtlasAxisFlat71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.avX}{cv:κ→ Curve}
variable{J:Ideal R}{w u:ℚ}{Q N D₀:R}
theorem hDn(pk:gc8 g s t h)(tc:gdb c h)(pr:c.L≤72936)(sub:Γ⊆t)
  (hr:hDe P F w)(r:hDc w u)
  (p:Flow.pud P F Q N D₀)(hn:Q∉P)
  (hj:J.IsPrime)(hJ:dim J=2)(hl:P≤J)(hm:Q∈J)
  (hj':hF3 J≤3490000)(hn':hFx J<bb9)
  (Δ:Finset K)(hΔ:Δ⊆Γ)(hz:On g s J Δ):(Δ.card:ℚ)≤hDk u J:=by
 by_cases hi:lWr J= ⊥
 · obtain⟨k,hk⟩:=hr Q N D₀ p hn J hj hJ hl hm hi
   have hq:=r.agx pr
    (hk.rQk hj hJ hi hj' hn' hz pk tc (hΔ.trans sub) pr r.af6)
   change _≤u*aae.p*hFY J at hq
   apply(srC J hJ.le Δ.card).trans
   rw[hF4,hDk]
   linarith only[hq,srx hJ]
 exact srb r.hDX hj hJ hi hj' hz
def sqV(L:List (Ideal R))(A B:System):=
 (L.map (fun J=>mixed J [A,B])).sum
theorem sq3(L:List (Ideal R))(u:ℚ):
  (L.map (hDk u)).sum =
   u*aae.p*(sqV L «Y» S/88024) + sqV L S T +
    800000*(sqV L «Y» T/88024)+38*(sqV L «Y» «Y»/88024^2) := by
 induction L with
 | nil=>simp[sqV]
 | cons J L ih=>
  simp only[List.map_cons,List.sum_cons,ih]
  simp only[hDk,sqV,hFx,hFY,hF3,saf,List.map_cons,List.sum_cons]
  ring
end ahk.Geo
end
end
/- AtlasAxisCuts71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.avX}{cv:κ→ Curve}
variable{Q N D₀:R}{k:ℚ}{L:List (Ideal R)}
structure hDh(L:List (Ideal R)) (P:Ideal R) (F:R) (k:ℚ):Prop where
 count:sqV L S T≤k*a7k P
 front : sqV L «Y» S/88024 ≤ k*hDJ P+bbg F*a7k P
 reverse : sqV L «Y» T/88024 ≤ k*ggq P+bbf F*a7k P
 jets : sqV L «Y» «Y»/88024^2 ≤ k*hDY P+bbf F*hDJ P+bbg F*ggq P
theorem hDG(hp:Parent P true)(r:Flow.pud P F Q N D₀)(q:Divisor P Q 2 L)
  {v:ℚ}(hx:θ*(bbh F:ℚ)≤v)(hy:(bbi F:ℚ)+1≤v):
  hDh L P F (v/θ):=by
 have hd:=hp.size.le
 have hy':(↑(bbi F+1):ℚ)≤v:=by simpa using hy
 have ht (A B:System) (ha:amg A) (hb:amg B):
   sqV L A B ≤ v/θ*(mixed P [«Y»,A,B]/88024)+
    ((bbf F:ℚ)*mixed P [S,A,B]+(bbg F:ℚ)*mixed P [T,A,B]):=
  (q.ptj _ _ (hDS ha hb) rfl (srg ..) r.polar.budget).trans
   (srf (hDS ha hb) hd hx hy' _ _)
 constructor
 · have hq:=ht S T geD hGD
   rw[srA hp.prime hp.size hp.dGM,rTw hp.prime hp.size hp.dGM,
    mul_zero,mul_zero,zero_add,add_zero] at hq
   exact hq
 · have hq := ht «Y» S hDM geD
   rw[rSO hp.prime hp.size (geO hp.dGM) hDM,rTt hd hGD hDM geD] at hq
   rw[hDJ,a7k]
   linarith only[hq]
 · have hq := ht «Y» T hDM hGD
   rw[srd hp hDM,rTt hd geD hDM hGD,sqX hp] at hq
   rw[ggq,a7k]
   linarith only[hq]
 have hq := ht «Y» «Y» hDM hDM
 rw[rTt hd geD hDM hDM,rTt hd hGD hDM hDM] at hq
 rw[hDY,hDJ,ggq]
 linarith only[hq]
end ahk.Geo
end
end
/- AtlasAxisBound71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.avX}{cv:κ→ Curve}
structure oAj(P:Ideal R) (F:R):Prop where
 one:1≤a7k P
 width:a7k P≤228
 front:0≤hDJ P
 reverse:0≤ggq P
 maxI:hDJ P≤1270
 hDN:ggq P≤16480
 hDT:(bbf F:ℚ)≤11800
 aE3:(bbf F:ℚ)*a7k P≤11800*93
 hDW:(bbg F:ℚ)≤183/100*hDJ P
theorem oAB{b:ℕ}{y:ℚ}(hd:1≤d)
  (h:(2*θ-θ^2)*((d:ℚ)*b)≤y):(b:ℚ)≤183/100*y:=by
 have hb:=Nat.cast_nonneg (α:=ℚ) b
 have hk:=le_mul_of_one_le_left hb (show(1:ℚ)≤d by exact_mod_cast hd)
 unfold θ at h
 linarith only[h,hb,hk]
end ahk.Geo
end
end
/- AtlasAxisExtra71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.avX}{cv:κ→ Curve}
variable{k u:ℚ}{L:List (Ideal R)}
theorem oAj.jets(b:oAj P F)(hp:Parent P true):
  hDY P≤161000000:=by
 have h₀:=hDI hp
 have hl:0≤hDJ P+ggq P+2*(hDi.A+hDi.B)*a7k P:=
  add_nonneg (add_nonneg b.front b.reverse) (mul_nonneg
   (by norm_num[hDi.A,hDi.B]) h₀)
 have hu:hDJ P+ggq P+2*(hDi.A+hDi.B)*a7k P≤17750+89*a7k P:=by
  rw[hDi.A,hDi.B];linarith only[b.maxI,b.hDN,h₀,b.width]
 have hh:=(hDm hp h₀).trans (sq_le_sq' (by linarith only[hl,hu]) hu)
 apply le_of_mul_le_mul_right _ (show 0<2*a7k P by linarith only[b.one])
 linarith only[hh,mul_le_mul_of_nonneg_right b.width h₀,b.one]
theorem oAj.srn(b:oAj P F)(hp:Parent P true)(ht:20≤a7k P):
  hDY P≤90000000:=by
 have h₀:=hDI hp
 have hl:0≤hDJ P+ggq P+2*(hDi.A+hDi.B)*a7k P:=
  add_nonneg (add_nonneg b.front b.reverse) (mul_nonneg
   (by norm_num[hDi.A,hDi.B]) h₀)
 have hu:hDJ P+ggq P+2*(hDi.A+hDi.B)*a7k P≤17750+89*a7k P:=by
  rw[hDi.A,hDi.B];linarith only[b.maxI,b.hDN,h₀,b.width]
 have hh:=(hDm hp h₀).trans (sq_le_sq' (by linarith only[hl,hu]) hu)
 apply le_of_mul_le_mul_right _ (show 0<2*a7k P by linarith only[b.one])
 linarith only[hh,mul_le_mul_of_nonneg_right b.width h₀,b.one,ht]
structure hC9(L:List (Ideal R)):Prop where
 count:sqV L S T≤20520
 reverse : sqV L «Y» T/88024 ≤ 3490000
 jets : sqV L «Y» «Y»/88024^2 ≤ 14700000000
theorem hDh.extra(h:hDh L P F k)(b:oAj P F)
  (hp:Parent P true)(hk:0≤k)(hr:k≤90∨k≤144∧20≤a7k P∧a7k P≤46):hC9 L:=by
 have hs:(bbg F:ℚ)≤2330:=by linarith only[b.hDW,b.maxI]
 rcases hr with hk'|⟨hk',ht,hw⟩
 · constructor
   · exact h.count.trans ((mul_le_mul hk' b.width (hDI hp) (by norm_num)).trans (by norm_num))
   · linarith only[h.reverse,mul_le_mul hk' b.hDN b.reverse (by norm_num),
      b.aE3]
   linarith only[h.jets,mul_le_mul hk' (b.jets hp)
    (show 0≤hDY P from div_nonneg
     (gdM ((hDS hDM hDM).cons hDM) hp.size.le) (by norm_num)) (by norm_num),
    mul_le_mul b.hDT b.maxI b.front (by norm_num),mul_le_mul hs b.hDN b.reverse (by norm_num)]
 · constructor
   · exact h.count.trans ((mul_le_mul hk' hw (hDI hp) (by norm_num)).trans (by norm_num))
   · linarith only[h.reverse,mul_le_mul hk' b.hDN b.reverse (by norm_num),
      b.aE3]
   linarith only[h.jets,mul_le_mul hk' (b.srn hp ht)
    (show 0≤hDY P from div_nonneg
     (gdM ((hDS hDM hDM).cons hDM) hp.size.le) (by norm_num)) (by norm_num),
    mul_le_mul b.hDT b.maxI b.front (by norm_num),mul_le_mul hs b.hDN b.reverse (by norm_num)]
theorem hC9.total(e:hC9 L)(h:hDh L P F k)(hu:0≤u):
  (L.map (hDk u)).sum ≤
   u*aae.p*(k*hDJ P+bbg F*a7k P)+3500000000000:=by
 rw[sq3]
 linarith only[e.count,e.reverse,e.jets,
  mul_le_mul_of_nonneg_left h.front (mul_nonneg hu aae.p_pos.le)]
end ahk.Geo
end
end
/- AtlasAxisSum71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→Dual.avX}{cv:κ→ Curve}
variable{w u v:ℚ}{L:List (Ideal R)}{J:Ideal R}
theorem hC9.d4m(a:hC9 L)(hd:∀J∈L,dim J=2)(hj:J∈L):
  hF3 J≤3490000∧hFx J<bb9:=by
 constructor
 · have h₀ := qq3 (f:=fun C => mixed C [«Y»,T]) hj
    (fun C hc=>gdM (hDS hDM hGD) (hd C hc).le)
   exact(div_le_div_of_nonneg_right h₀ (by norm_num:(0:ℚ)≤88024)).trans a.reverse
 have h₀:=qq3 (f:=fun C=>mixed C [S,T]) hj
  (fun C hc=>gdM (hDS geD hGD) (hd C hc).le)
 exact(h₀.trans a.count).trans_lt (by norm_num[bb9])
theorem ba5(hp:Parent P true)(pk:gc8 g s t h)(tc:gdb c h)
  (pr:c.L≤72936)(sub:Γ⊆t)(onP:On g s P Γ)
  (p:baC P F d)(hy:1≤bbi F)(hn:ggn P F)
  (b:oAj P F)(hr:hDe P F w)(r:hDc w u)
  (hx:θ*(bbh F:ℚ)≤v)(hy':(bbi F:ℚ)+1≤v)(hv:v/θ≤90∨v/θ≤144∧20≤a7k P∧a7k P≤46):
  (Γ.card:ℚ)≤u*aae.p*(v/θ*hDJ P+bbg F*a7k P)+3500000000000:=by
 obtain⟨Q,N,D₀,a,hn⟩:=hn hy
 obtain⟨L,hL⟩:=gds hp.prime hn (show dim P=2+1 from hp.size)
 have hs:=hDG hp a hL hx hy'
 have h₀:0≤v:=by linarith only[hy',Nat.cast_nonneg (α:=ℚ) (bbi F)]
 have he:=hs.extra b hp (div_nonneg h₀ θ_pos.le) hv
 apply le_trans _ (he.total hs (by linarith only[r.hDX]))
 have hl:=ggx hL hp.prime hp.size hn onP
  (fun x hx'=>a.eval p.free g s x (onP x hx' _ p.mem)) (x:=1) zero_le_one
  (agx:=hDk u)
 rw[one_mul] at hl
 apply hl
 intro J hJ Δ hΔ hz
 obtain⟨hj,hj₁,hj₂,hj₃⟩:=hL.has J hJ
 obtain⟨ht,hk⟩:=he.d4m (fun M hM=>(hL.has M hM).2.2.2) hJ
 rw[one_mul]
 exact hDn pk tc pr sub hr r a hn hj hj₃ hj₁ hj₂ ht hk Δ hΔ hz
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}
structure n8x(r:Entry) (P:Ideal R) (E:ℚ):Prop where
 par:Parent P true
 size:10751/1000≤E
 degree:r.G=E*a7k P
 front:E*hDJ P=4*hDi.B*(r.H-r.G/2)
 back:E*ggq P=4*hDi.A*(r.J-r.G/2)
 left:r.H≤1460
 right:r.J≤1460
 wide:1595/100≤E∨(r.H≤207∧r.J≤207 ∧
  (ahk.Geo.igA .full P→ r.G≤75)∧(ahk.Geo.igA .front P→ r.H≤64))
 full:ahk.Geo.igA .full P→ r.G≤365
 first:ahk.Geo.igA .front P→ r.H≤640
 second:ahk.Geo.igA .back P→ r.J≤640
namespace n8x
variable(a:n8x r P E)
include a
theorem bound(hv:dim (ggH P)=3)(p:baC P F d)(hy:1≤bbi F):
  oAj P F∧bbf F≤11000∧bbg F≤2000∧a7k P≤185:=by
 have ha:=oAB p.pos (p.h5y a.par.prime a.par.size hv)
 have hb:=oAB p.pos (p.aRU a.par.prime a.par.size hv)
 have hi:0≤hDJ P:=by linarith only[hb,Nat.cast_nonneg (α:=ℚ) (bbg F)]
 have hj:0≤ggq P:=by linarith only[ha,Nat.cast_nonneg (α:=ℚ) (bbf F)]
 have hg:=p.one_le a.par.size hy
 have h₀:0≤a7k P:=by linarith only[hg]
 have hd:=a.degree
 have h₁:=a.front
 have h₂:=a.back
 norm_num[hDi.A,hDi.B] at h₁ h₂
 have hl:a7k P≤185∧hDJ P≤1270∧ggq P≤16480:=by
  rcases a.wide with he|⟨hh,hj',_⟩
  · have hs:=mul_le_mul_of_nonneg_right he h₀
    have ht:=mul_le_mul_of_nonneg_right he hi
    have hu:=mul_le_mul_of_nonneg_right he hj
    constructor
    · linarith only[ht,h₁,a.left,hd,hs,hi]
    constructor
    · linarith only[ht,h₁,a.left,hd,hs,h₀]
    linarith only[hu,h₂,a.right,hd,hs,h₀]
  have hs:=mul_le_mul_of_nonneg_right a.size h₀
  have ht:=mul_le_mul_of_nonneg_right a.size hi
  have hu:=mul_le_mul_of_nonneg_right a.size hj
  constructor
  · linarith only[ht,h₁,hh,hd,hs,hi]
  constructor
  · linarith only[ht,h₁,hh,hd,hs,h₀]
  linarith only[hu,h₂,hj',hd,hs,h₀]
 have hm:(bbf F:ℚ)≤11000∧(bbf F:ℚ)*a7k P≤11800*93:=by
  by_cases h:500≤bbf F
  · have hx:(bbf F:ℚ)≤11000∧a7k P≤93:=by
     rcases a.wide with he|⟨_,hj',_⟩
     · have hs:=mul_le_mul_of_nonneg_right he h₀
       have hu:=mul_le_mul_of_nonneg_right he hj
       constructor<;>linarith only[hu,h₂,a.second (p.back h),hd,hs,h₀,hj,ha]
     have hs:=mul_le_mul_of_nonneg_right a.size h₀
     have hu:=mul_le_mul_of_nonneg_right a.size hj
     constructor<;>linarith only[hu,h₂,hj',hd,hs,h₀,hj,ha]
    exact⟨hx.1,(mul_le_mul hx.1 hx.2 h₀ (by norm_num)).trans (by norm_num)⟩
  have hz:(bbf F:ℚ)≤500:=by exact_mod_cast (show bbf F≤500 by omega)
  exact⟨hz.trans (by norm_num),(mul_le_mul hz hl.1 h₀ (by norm_num)).trans (by norm_num)⟩
 refine⟨⟨hg,hl.1.trans (by norm_num),hi,hj,hl.2.1,hl.2.2,hm.1.trans (by norm_num),hm.2,hb⟩,
  by exact_mod_cast hm.1,?_,hl.1⟩
 by_cases h:18≤bbg F
 · have hs:=mul_le_mul_of_nonneg_right a.size h₀
   have ht:=mul_le_mul_of_nonneg_right a.size hi
   have hf:=a.first (p.front hy (.inl ⟨hy.trans p.xy,h⟩))
   have hu:(bbg F:ℚ)≤2000:=by linarith only[hb,hf,h₁,ht,hd,hs,h₀]
   exact_mod_cast hu
 omega
end n8x
end ahk.Certificate.a9e.Section
end
end
/- AtlasAxisRoom71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
variable{a b v u k i y:ℚ}
structure sqP(v i y:ℚ):Prop where
 one:1≤v
 front:0≤ i
 au4:149/20*v≤y
 agx:i≤17/20*(y-149/20*v)
theorem sqP.low(q:sqP v i y):7≤y:=
 by linarith only[q.one,q.au4]
theorem sqP.prod(q:sqP v i y):v*i≤29/1000*y^2:=by
 have hv:0≤v:=by linarith only[q.one]
 linarith only[mul_le_mul_of_nonneg_left q.agx hv,sq_nonneg (y-149/10*v),sq_nonneg y]
theorem oAp(hv:1≤v)(hy:10751/2000*v≤y)
  (hi:i≤1171/1000*(y-10751/2000*v))(hb:b≤18)
  (h:u*aae.scale≤40*v*aae.p*(2/θ*i+b*v)+3500000000000):
  u≤val 8400*(y+35)*y:=by
 have hv':0≤v:=by linarith only[hv]
 have hy':0≤y:=by linarith only[hv,hy]
 have hm:2/θ*i+b*v≤714/100*y-203/10*v:=by
  rw[θ];linarith only[mul_le_mul_of_nonneg_right hb hv',hy,hi,hv']
 have hp:=mul_le_mul_of_nonneg_left hm hv'
 norm_num[val,Certificate.rat,unit,aae.p,aae.scale] at h ⊢
 linarith only[h,hp,sq_nonneg (714*y-4060*v),hy,hv,(show(50:ℚ)≤2*y^2 by nlinarith only[hv,hy])]
theorem sq9(hv:1≤v)(hv':v≤12)(hy:10751/2000*v≤y)
  (hi:i≤1171/1000*(y-10751/2000*v))(hn:0≤ i)(hb:b≤183/100*i)(hk:k≤25)
  (h:u*aae.scale≤34*v*aae.p*(k*i+b*v)+3500000000000):
  u≤val 6000000*y:=by
 have hv₀:0≤v:=by linarith only[hv]
 have hm:k*i+b*v≤47*i:=by
  have h₀:=mul_le_mul_of_nonneg_right hb hv₀
  linarith only[mul_le_mul_of_nonneg_right hk hn,h₀,mul_le_mul_of_nonneg_right hv' hn,hn]
 have hp:=mul_le_mul hm hv' hv₀ (by linarith only[hn])
 norm_num[val,Certificate.rat,unit,aae.p,aae.scale] at h ⊢
 linarith only[h,hp,hy,hi,hv]
end ahk.Geo
end
end
/- AtlasAxisHeavy71 -/
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
variable{a b v u k i y n x:ℚ}
theorem sq2(q:sqP v i y)(hx:y≤x)
  (h:n*aae.scale≤u*v*aae.p*(k*i+b*v)+3500000000000)
  (h₁:u*(k*i+b*v)≤(380+167*v)*i):
  n≤val 157*(x+38)^2*y:=by
 have hv:0≤v:=by linarith only[q.one]
 have hy:0≤y:=by linarith only[q.low]
 have ht:380+167*v≤45/2*(x+38)-470:=by linarith only[q.au4,hx,hv]
 have hp:=mul_le_mul_of_nonneg_left h₁ hv
 have h₂:=mul_le_mul ht q.prod (mul_nonneg hv q.front) (by linarith only[hx,hy])
 have h₃:y^2≤(x+38)*y:=by
  linarith only[mul_le_mul_of_nonneg_right hx hy,hy]
 have h₄:=mul_le_mul_of_nonneg_left h₃ (by linarith only[hx,hy]:0≤x+38)
 have h₅:14175≤(x+38)^2*y:=by
  have hh:(45:ℚ)≤x+38:=by linarith only[q.low,hx]
  have he:(45:ℚ)^2≤(x+38)^2:=sq_le_sq' (by linarith only[hh]) hh
  exact(show(14175:ℚ)≤45^2*7 by norm_num).trans
   (mul_le_mul he q.low (by norm_num) (sq_nonneg _))
 norm_num[val,Certificate.rat,unit,aae.p,aae.scale] at h ⊢
 linarith only[h,hp,h₂,h₄,h₅,show(49:ℚ)≤y^2 by nlinarith only[q.low]]
theorem sqP.medium(q:sqP v i y)(hb:b≤183/100*i)
  (h:n*aae.scale≤34*v*aae.p*(2/θ*i+b*v)+3500000000000)(hx:y≤x):
  n≤val 157*(x+38)^2*y:=by
 apply sq2 q hx h
 have hv:0≤v:=by linarith only[q.one]
 rw[θ]
 linarith only[q.front,mul_le_mul_of_nonneg_right q.one q.front,mul_le_mul_of_nonneg_right hb hv,mul_nonneg hv q.front]
theorem sqP.aaS(q:sqP v i y)(hb:b≤183/100*i)
  (h:n*aae.scale≤34*v*aae.p*((v+1)/θ*i+b*v)+3500000000000)(hx:y≤x):
  n≤val 157*(x+38)^2*y:=by
 apply sq2 q hx h
 have hv:0≤v:=by linarith only[q.one]
 rw[θ]
 linarith only[q.front,mul_le_mul_of_nonneg_right hb hv,mul_nonneg hv q.front]
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.Section.n8x
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}{φ:Phase}
theorem proper(a:n8x r P E)(hv:dim (ggH P)=3)(p:baC P F d)
  (hy:1≤bbi F)(hx:bbi F=1→4≤bbh F)(hn:ggn P F)
  (pk:gc8 g w t h)(tc:gdb φ h)(pr:φ.L≤72936)
  (sub:Γ⊆t)(hon:On g w P Γ)(cnt:r.N*aae.scale≤Γ.card)
  (high:val 6000000*r.H<r.N):
  (r.N≤val 8400*(r.H+35)*r.H) ∨
  ((ahk.Geo.igA .full P∨ahk.Geo.igA .front P) ∧
   ∀x≥r.H,r.N≤val 157*(x+38)^2*r.H):=by
 obtain⟨b,_,_,ht⟩:=a.bound hv p hy
 have hf:=a.front
 norm_num[hDi.B] at hf
 have hg:=a.degree
 have h₀:0≤a7k P:=by linarith only[b.one]
 have h₁:=mul_le_mul_of_nonneg_right a.size h₀
 have h₂:=mul_le_mul_of_nonneg_right a.size b.front
 have hm:10751/2000*a7k P≤r.H:=by linarith only[hf,hg,h₁,h₂,b.front]
 have he:hDJ P≤1171/1000*(r.H-10751/2000*a7k P):=by
  linarith only[hf,hg,h₁,h₂,b.front]
 have room' (h:1595/100≤E):sqP (a7k P) (hDJ P) r.H:=by
  have hs:=mul_le_mul_of_nonneg_right h h₀
  have hu:=mul_le_mul_of_nonneg_right h b.front
  refine⟨b.one,b.front,?_,?_⟩<;>linarith only[hf,hg,hs,hu,h₀,b.front]
 have rd:=oAt a.par p hy (by by_cases hf:bbi F=1<;>[exact .inr (hx hf);omega])
 by_cases h:2≤bbi F∨6≤bbh F
 · have hc:=p.full (h.imp_right fun u=>Or.inl ⟨hy,u⟩)
   have hv':a7k P≤23:=by
    rcases a.wide with he'|hs
    · linarith only[mul_le_mul_of_nonneg_right he' h₀,a.full hc,hg]
    linarith only[h₁,hg,hs.2.2.1 hc]
   have hfc:=p.hJt a.par.size
   have hy':=(Dual.slope.gdq (by exact_mod_cast p.xy)).trans hfc
   have hx':θ*(bbh F:ℚ)≤a7k P+1:=by
    unfold Plane.fee at hfc
    linarith only[hfc,mul_nonneg (sub_nonneg.mpr Dual.slope.lt.le) (Nat.cast_nonneg (α:=ℚ) (bbi F))]
   have hk:(a7k P+1)/θ≤90:=by rw[θ];linarith only[hv']
   have hs:=cnt.trans (ba5 a.par pk tc pr sub hon p hy hn b rd (oAr b.one (hv'.trans (by norm_num))) hx' (add_le_add hy' le_rfl) (Or.inl hk))
   rcases a.wide with h₃|h₃
   · exact .inr ⟨.inl hc,fun _ h=>(room' h₃).aaS b.hDW hs h⟩
   have hu:a7k P≤7:=by linarith only[h₁,hg,h₃.2.2.1 hc]
   exact(not_le.mpr high (sq9 b.one (by linarith only[hu]) hm he b.front b.hDW
    (by unfold θ;linarith only[hu]) hs)).elim
 have hx':θ*(bbh F:ℚ)≤2:=by
  unfold θ
  linarith only[show(bbh F:ℚ)≤5 by exact_mod_cast (show bbh F≤5 by omega)]
 have hy':(bbi F:ℚ)+1≤2:=by rw[show bbi F=1 by omega];norm_num
 have hk:2/θ≤90:=by norm_num[θ]
 by_cases hb:bbg F≤18
 · exact .inl (oAp b.one hm he (by exact_mod_cast hb)
    (cnt.trans (ba5 a.par pk tc pr sub hon p hy hn b rd (oAs b.one ht) hx' hy' (Or.inl hk))))
 have hc:=p.front hy (.inl ⟨hy.trans p.xy,by omega⟩)
 have hv':a7k P≤82:=by
  rcases a.wide with he'|hs
  · linarith only[(room' he').au4,a.first hc,mul_le_mul_of_nonneg_right he' h₀,
     hg,hf,h₂,b.front]
  linarith only[hm,hs.2.2.2 hc]
 have hs:=cnt.trans (ba5 a.par pk tc pr sub hon p hy hn b rd (oAr b.one hv') hx' hy' (Or.inl hk))
 rcases a.wide with h₃|h₃
 · exact .inr ⟨.inr hc,fun _ h=>(room' h₃).medium b.hDW hs h⟩
 exact(not_le.mpr high (sq9 b.one (by linarith only[hm,h₃.2.2.2 hc]) hm he b.front b.hDW
  (by norm_num[θ]) hs)).elim
end ahk.Certificate.a9e.Section.n8x
end
end
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Dual (Family)
open scoped Classical
variable{P:Ideal R}{F:R}{d:ℕ}
variable{E:ℚ}{D:Certificate.Interval.gio E}
theorem sry(F:R):kEI.rate F≤ idy.rate F:=by
 rw[rTu,Projection.rate,fy9]
 change _≤3/4*intrinsic F+(bbf F:ℚ)*88024/(4*((3119999:ℕ)+1:ℚ))
 apply add_le_add le_rfl
 rw[show(bbf F:ℚ)/(4*Dual.A)=(bbf F:ℚ)*(1/(4*Dual.A)) by ring,
  mul_div_assoc]
 exact mul_le_mul_of_nonneg_left (by norm_num[Dual.A]) (Nat.cast_nonneg _)
def n8v(v:Family)(P:Ideal R):=m8z v P∧(v= .back→igA .back P)
theorem n8v.srw{v:Family}(hv:n8v v P)
  (g:D.g.Y=h4z)(h:D.h.Y=hXd):
  (v.gcc→hEZ.h4A D.g P) ∧
  (v.gce→hHf.lens.h4A D.h P) ∧
  (v.gcf→idy.lens.h4A D.h P):=by
 cases v with
 | full=>
  have f:igA .full P:=hv.1
  rcases f with he|⟨F,d,q,ht⟩
  · contradiction
  exact⟨fun _=>⟨F,d,q,g.le.trans ht⟩,
   fun _=>⟨F,d,q,h.le.trans ((rTx (l:=kEw) ht).trans (rTe F))⟩,
   fun _=>⟨F,d,q,h.le.trans ((rTx (l:=kEI) ht).trans (sry F))⟩⟩
 | front=>
  have f:igA .front P:=hv.1
  rcases f with he|⟨F,d,q,ht⟩
  · contradiction
  exact⟨by simp[Family.gcc],fun _=>⟨F,d,q,h.le.trans (le_trans ht (rTe F))⟩,
   by simp[Family.gcf]⟩
 | back=>
  rcases hv.2 rfl with he|⟨F,d,q,ht⟩
  · contradiction
  exact⟨by simp[Family.gcc],by simp[Family.gce],
   fun _=>⟨F,d,q,h.le.trans (le_trans ht (sry F))⟩⟩
 | weak | base=>simp[Family.gcc,Family.gce,Family.gcf]
variable{G C M:ℕ}{N:Net Ω (Fin 5)}{tab:aeP (Dual.val M)}
variable{z s c b Q:ℚ}{κ:Type}{I:Finset κ}{w t n:κ→ℚ}{U:aeH}
theorem baH.srG(ss:baH N G C E tab)
  (hp:n4O N C tab z s c b Q)
  (h:idy.lens.n4R N C U tab I w t n):
  U.kC6 (idy.lens.ahw U) 5 tab I w t n z s c b Q:=by
 refine⟨h.nonneg,h.time,h.agx,?_,h.reT
  ⟨fAD,fAC,rfl⟩ ss.box ss.reC,ss.nh8 hp,by intro hmode;contradiction⟩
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
end
noncomputable section
namespace ahk.Certificate.a9e.a9c
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Geo ahk.Dual
open scoped Classical
def idl(M:ℕ)(i:Bin)(p:avX)(F:aeH)(cut:ℚ)(mode:ℕ)
  (a:Span→ℕ)(factor:ℕ)(xx:ℕ→ℕ):Prop:=
 ∀{L:aeP (value M)} {I:Finset (Ideal R)} {w t n:Ideal R→ℚ},
  hJ7 L 8192 100000000 (idt i xx) →
  F.kC6 cut mode L I w t n (value 215000) (value i.gap) (value (i.stop-215000))
   (value 170000) (rat 200 i.lo) →
  ∀j≤p.n,a (p.row j)<factor*(p.row j).C →
   kC4 I w t (value (a (p.row j))) (value (p.tick j+1))
def sqT(M:ℕ)(i:Bin)(p:avX)(E:ℚ)(xx:ℕ→ℕ):Prop:=
 ∀{L:aeP (value M)} {I:Finset (Ideal R)} {w t:Ideal R→ℚ},
  hJ7 L 8192 100000000 (idt i xx) →
  kBq L (value 215000) (value i.gap) (E*Dual.V) I w t →
  ∀j≤p.n,kC4 I w t (value (p.row j).C) (value (p.tick j+1))
def oAu(q:aeH):aeH:={q with aaK:=1000/1000}
theorem idl.reverse{M:ℕ}{i:Bin}{p:avX}{F:aeH}{xx:ℕ→ℕ}
  (h:idl M i p F (hHf.lens.ahw F) 5 Span.H 1 xx)
  (hone:F.aaK=1000/1000):
  idl M i p (oAu F) (idy.lens.ahw (oAu F)) 5 Span.J 1 xx:=by
 have eq:oAu F=F:=by unfold oAu;rw[←hone]
 rw[eq]
 intro L I w t n hp ht j hj hh
 have hj':(p.row j).H≤(p.row j).J:=le_max_left _ _
 exact(h hp ht j hj (lt_of_le_of_lt hj' hh)).mono (val_le.mpr hj') le_rfl
structure idq{E:ℚ} (M:ℕ) (i:Bin) (p:avX)
  (a b:ahk.Certificate.Interval.gio E)(xx:ℕ→ℕ):Prop where
 srm:b.g.Y=h4z
 gXm:b.h.Y=hXd
 fg:b.g.f=3/100
 fh:b.h.f=303/10000
 budget:b.g.A=a.g.A
 limit:b.g.L=a.g.L
 full:idl M i p b.g (hEZ.ahw b.g) 3 Span.G 2 xx
 avN:idl M i p b.h (hHf.lens.ahw b.h) 5 Span.H 1 xx
 reverse:idl M i p (oAu b.h) (idy.lens.ahw (oAu b.h))
  5 Span.J 1 xx
 weak:idl M i p a.g (hEZ.ahw a.g) 3 Span.g 2 xx
 abu:idl M i p a.h (hHf.lens.ahw a.h) 5 Span.h 1 xx
 outer:sqT M i p E xx
theorem nfv.oAo{M d h:ℕ}{i:Bin}{p:avX}
  {v:nfv}{rt pt xx:ℕ→ℕ}{u:Span→ℕ}
  {F:aeH}{cut:ℚ}{cfg:nfu}{mode:ℕ}
  (hi:i.check=true)(hD:d=if mode=3 then 2 else 3)
  (hR:Roots 8192 100000000 (d+1) rt pt)
  (hC:cfg.Valid F 100000000 cut)(dLS:v.test i M d u h cfg rt pt xx p=true):
  idl M i p F cut mode u h xx:=by
 intro L I w t N hx H j hj hcap
 simp only[nfv.test,Bool.and_eq_true] at dLS
 obtain⟨hc,hx₀⟩:=dLS
 have hit:=hJ9.mp hx₀ j (Nat.lt_succ_of_le hj)
 rw[ite_eq_left hcap] at hit
 obtain⟨hs,hδ,hδs⟩:=nfD hi
 exact aOL.bpD.pay (m:=config i d) H hD hs hδ hδs hR hx hC hc hit
theorem pRD.srq{E:ℚ}{a:Interval.gio E}{i:Bin}{p:avX}
  {M:ℕ}{xx:ℕ→ℕ}{v:pRD}(h:v.outer M i p a.hl xx=true):
  sqT M i p E xx:=by
 intro L I w t hx H j hj
 have hit:=hJ9.mp h j (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true] at hit
 obtain⟨hz,hp⟩:=hit
 rw[←a.hc.agl,←a.hc.volume] at H
 have hw:=aOL.bpD.nic H aOL.bpD.average hx a.hv hp
 exact fun J hJ hpos hmass=>
  (val_le.mpr (of_decide_eq_true hz)).trans (hw J hJ hpos hmass)
def sqQ{E:ℚ}(a b:Interval.gio E):Prop:=
 oAk a∧a.g.f=3/100∧a.h.f=303/10000∧b.g.Y=h4z∧b.h.Y=hXd ∧
  b.g.f=3/100∧b.h.f=303/10000∧b.g.A=a.g.A∧b.g.L=a.g.L
theorem d06.srr{k M:ℕ}{E:ℚ}{a b:Interval.gio E}
  {i:Bin}{p:avX}{d:rcN}(r:d06 k M i p a b d)
  (hi:i.check=true)(hc:sqQ a b)(hone:b.h.aaK=1000/1000):
  idq M i p a b (d.pRY.cap i):=by
 obtain⟨u,hu⟩:=r
 simp only[pRD.test,Bool.and_eq_true] at hu
 obtain⟨⟨⟨⟨⟨⟨hG,hH⟩,hg⟩,hh⟩,ho⟩,_⟩,_⟩:=hu
 obtain⟨_,_,_,yg,yh,fg,fh,ha,hl⟩:=hc
 exact⟨yg,yh,fg,fh,ha,hl,
  nfv.oAo (mode:=3) (d:=2) hi rfl aOL.bpD.cubic b.gv hG,
  nfv.oAo (mode:=5) (d:=3) hi rfl aOL.bpD.quartic b.hv hH,
  idl.reverse (nfv.oAo (mode:=5) (d:=3) hi rfl aOL.bpD.quartic b.hv hH) hone,
  nfv.oAo (mode:=3) (d:=2) hi rfl aOL.bpD.cubic a.gv hg,
  nfv.oAo (mode:=5) (d:=3) hi rfl aOL.bpD.quartic a.hv hh,
  pRD.srq (a:=a) ho⟩
variable{M C G k f:ℕ}{E:ℚ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{i j:ahk.Certificate.a9e.Bin}{p:avX}{a b:ahk.Certificate.Interval.gio E}{xx:ℕ→ℕ}{P:Ideal R}
variable{I:Finset (Ideal R)}{t w:Ideal R→ℚ}
theorem idz{cost z:ℕ}(h:kC4 I w t (value cost) (value (z+1)))
  (hp:P∈I)(ht:t P≤value z):w P≤value cost:=
 h.single (gcn _) hp (ht.trans_lt (nid (by decide) (Nat.lt_succ_self z)))
theorem idl.single{F:aeH}{cut:ℚ}{mode factor j:ℕ}{u:Span→ℕ}
  {n:Ideal R→ℚ}(c:idl M i p F cut mode u factor xx)
  (hx:hJ7 L 8192 100000000 (idt i xx))
  (s:F.kC6 cut mode L I w t n (value 215000) (value i.gap) (value (i.stop-215000))
   (value 170000) (rat 200 i.lo))
  (hp:P∈I)(hj:j≤p.n)(ht:t P≤value (p.tick j))
  (h:w P≤factor*value (p.row j).C):w P≤value (u (p.row j)):=by
 rcases lt_or_ge (u (p.row j)) (factor*(p.row j).C) with he|he
 · exact idz (c hx s j hj he) hp ht
 apply h.trans
 rw[←show value (factor*(p.row j).C)=factor*value (p.row j).C by
  unfold value rat;rw[Nat.cast_mul,mul_div_assoc]]
 exact val_le.mpr he
end ahk.Certificate.a9e.a9c
end
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Dual ahk.Certificate ahk.Certificate.a9e ahk.Certificate.a9e.a9c
open scoped Classical
variable{M C G k f:ℕ}{E:ℚ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{i j:ahk.Certificate.a9e.Bin}{p:f8P}{a b:ahk.Certificate.Interval.gio E}{xx:ℕ→ℕ}{P:Ideal R}
variable{I:Finset (Ideal R)}{row:Ideal R→Entry}{ax:Ideal R→Bool}
variable{v:Family}
theorem Register.single(reg:Register N C E i I ax row)(hp:P∈I):
  Register N C E i {P} ax row:=by
 have hsub:({P}:Finset (Ideal R))⊆I:=singleton_subset_iff.mpr hp
 exact⟨fun P h=>reg.time P (hsub h),fun P h=>reg.stop P (hsub h),
  fun P h=>reg.afs P (hsub h),fun P h=>reg.idle P (hsub h),
  fun P h=>reg.parent P (hsub h),fun P h=>reg.start P (hsub h),
  fun P h=>reg.jet P (hsub h),fun P h=>reg.first P (hsub h),fun P h=>reg.second P (hsub h)⟩
theorem Register.tick{d8m:List ahk.Certificate.a9e.Bin}(reg:Register N C E i I ax row)(hp:P∈I)(hn:P≠ ⊥)
  (s:idp N G C E L f d8m i j)
  (hc:idq M i p.ag9 a b xx)(hx:hJ7 L 8192 100000000 (idt i xx))
  (inv:Lens.ido a.g I id (fun J=>(row J).N))
  (hg:oAk a)(fg:a.g.f=3/100)(fh:a.h.f=303/10000)
  (hv:n8v v P)(o:Section.hEH p (row P))
  (low:(row P).G/2≤(row P).H)
  (sG:v.gcc→hEZ.hHW b.g {P} id (fun J=>(row J).G))
  (sH:v= .full→hHf.lens.hHW b.h {P} id (fun J=>(row J).H))
  (wG:v.gcl→hEZ.hHW a.g {P} id (fun J=>(row J).G) ∨
   ∀j≤p.ag9.n,2*(p.ag9.row j).C≤(p.ag9.row j).g)
  (wH:v.gcm→hHf.lens.hHW a.h {P} id (fun J=>(row J).H)):
  Section.idm p (Section.hEJ (row P) v):=by
 have nn:0≤(row P).H:=by
  rw[reg.first P hp hn]
  exact hHf.hF7 s.hFy.scale.aaS (reg.parent P hp hn)
 have cost:(3:ℚ)/100*(row P).G≤(row P).N ∧
   303/10000*(row P).H≤(row P).N∧303/10000*(row P).J≤(row P).N:=by
  have hi:=o.2.2.1
  have hj:=o.2.2.2
  norm_num[Dual.val,Dual.unit,rat] at hi hj
  exact⟨by linarith only[low,hi],by linarith only[nn,hi],hj.le⟩
 have single:=reg.single hp
 have sub:({P}:Finset (Ideal R))⊆I:=singleton_subset_iff.mpr hp
 have hz {F:aeH} (hl:F.L=a.g.L) (ha:F.A=a.g.A):
   Lens.ido F {P} id (fun J=>(row J).N):=by
  intro U hu hq hsmall ad3 J hJ hmem
  rw[ha]
  rw[hl] at ad3
  exact inv U hu hq hsmall ad3 J (hJ.trans sub) hmem
 have mv:=hv.1.mWy hg
 have sv:=hv.srw (D:=b) hc.srm hc.gXm
 have right:idy.lens.Compatible (oAu b.h) E:=
  ⟨b.hc.size,b.hc.agl,b.hc.volume,b.hc.threshold,b.hc.kRm⟩
 have sho:=s.hFy
 have outerH:=reg.outer sho s.hFQ.valid hHf Entry.H sho.left reg.first
  (fun J hJ he=>(reg.idle J hJ he).2.1)
 have outerJ:=reg.outer sho s.hFQ.valid idy Entry.J sho.right reg.second
  (fun J hJ he=>(reg.idle J hJ he).2.2)
 intro j hj ht
 change (row P).t≤value (p.ag9.tick j) at ht
 have hH:(row P).H≤value (p.ag9.row j).C:=idz (hc.outer hx outerH j hj) hp ht
 have hJ:(row P).J≤value (p.ag9.row j).C:=idz (hc.outer hx outerJ j hj) hp ht
 have hG:(row P).G≤(↑(2:ℕ):ℚ)*value (p.ag9.row j).C:=by
  norm_num;linarith only[low,hH]
 have hH':=hH.trans_eq (one_mul _).symm
 have hJ':=hJ.trans_eq (one_mul _).symm
 have aMV:P∈({P}:Finset (Ideal R)):=mem_singleton_self _
 refine⟨?_,?_,?_,?_,?_,hH,hJ⟩
 · change (if v.gcc then (row P).G else 0)≤_
   split
   · next hu=>
      have src:=single.anE sho Lens.nUY b.gm b.gc
       (hz (F:=b.g) hc.limit hc.budget) Entry.G (sG hu) (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.jet _ hp hn,sv.1 hu,?_⟩
        rw[hc.fg];exact cost.1)
      exact idl.single (p:=p.ag9) (j:=j) hc.full hx (sho.nVh s.hFQ.lower src) aMV hj ht hG
   exact gcn _
 · change (if v.gce then (row P).H else 0) ≤
    value (if v= .front then (p.ag9.row j).J else (p.ag9.row j).H)
   split
   · next hu=>
      by_cases hfull:v= .full
      · rw[if_neg (show v≠ .front by simp[hfull])]
        have src:=single.anE sho (Lens.idw hHf) b.hm b.hc
         (hz (F:=b.h) (b.aEO.trans hc.limit) (b.aas.trans hc.budget)) Entry.H (sH hfull) (by
          intro J hJ _
          have eJ:J=P:=mem_singleton.mp hJ
          subst J
          refine⟨hn,reg.first _ hp hn,sv.2.1 hu,?_⟩
          rw[hc.fh];exact cost.2.1)
        exact idl.single (p:=p.ag9) (j:=j) hc.avN hx (sho.idA s.hFQ.lower src) aMV hj ht hH'
      have hf:v= .front:=by
       cases v<;>simp[Family.gce] at hu hfull ⊢
      rw[if_pos hf]
      have cp:hHf.lens.Compatible (oAu b.h) E:=
       ⟨b.hc.size,b.hc.agl,b.hc.volume,b.hc.threshold,b.hc.kRm⟩
      have src:=single.anE (F:=oAu b.h) sho (Lens.idw hHf) b.hm cp
       (hz (F:=oAu b.h) (b.aEO.trans hc.limit) (b.aas.trans hc.budget)) Entry.H (hHf.lens.nVb (by norm_num[oAu])) (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.first _ hp hn,sv.2.1 hu,?_⟩
        simpa only[oAu,hc.fh] using cost.2.1)
      exact idl.single (p:=p.ag9) (j:=j) hc.reverse hx (sho.idA s.hFQ.lower src) aMV hj ht hH'
   exact gcn _
 · change (if v.gcf then (row P).J else 0)≤_
   split
   · next hu=>
      have src:=single.anE (F:=oAu b.h) sho (Lens.idw idy) b.hm right
       (hz (F:=oAu b.h) (b.aEO.trans hc.limit) (b.aas.trans hc.budget)) Entry.J (idy.lens.nVb (by norm_num[oAu])) (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.second _ hp hn,sv.2.2 hu,?_⟩
        simpa only[oAu,hc.fh] using cost.2.2)
      exact idl.single (p:=p.ag9) (j:=j) hc.reverse hx (sho.srG s.hFQ.lower src) aMV hj ht hJ'
   exact gcn _
 · change (if v.gcl then (row P).G else 0)≤_
   split
   · next hu=>
      by_cases safe:2*(p.ag9.row j).C≤(p.ag9.row j).g
      · have hl:=val_le.mpr safe
        rw[gcp] at hl
        exact hG.trans hl
      have fui:=(wG hu).resolve_right (fun h=>safe (h j hj))
      have src:=single.anE sho Lens.nUY a.gm a.gc
       (hz (F:=a.g) rfl rfl) Entry.G fui (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.jet _ hp hn,mv.1 hu,?_⟩
        rw[fg];exact cost.1)
      exact idl.single (p:=p.ag9) (j:=j) hc.weak hx (sho.nVh s.hFQ.lower src) aMV hj ht hG
   exact gcn _
 · change (if v.gcm then (row P).H else 0)≤_
   split
   · next hu=>
      have src:=single.anE sho (Lens.idw hHf) a.hm a.hc
       (hz (F:=a.h) (a.aEO.trans rfl) (a.aas.trans rfl)) Entry.H (wH hu) (by
        intro J hJ _
        have eJ:J=P:=mem_singleton.mp hJ
        subst J
        refine⟨hn,reg.first _ hp hn,mv.2 hu,?_⟩
        rw[fh];exact cost.2.1)
      exact idl.single (p:=p.ag9) (j:=j) hc.abu hx (sho.idA s.hFQ.lower src) aMV hj ht hH'
   exact gcn _
end ahk.Geo
end
noncomputable section
namespace baw.avW.Mixed.dQE
open baw.baA ahk ahk.Geo
open ahk.Certificate.a9e ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open scoped Classical
def sqR:Prop:=
 ∀{g w t h m N rows i j},(s:aeS g w t h m N rows i j) →
  ∀cut,Assignment N ((ak5 h m).cost h*1000) (nUZ j) g w t cut →
  let C:=(ak5 h m).cost h*1000
  let Δ:=kR7 N C i t cut
  let aXv:=oat h m s.high
  ∀P∈hFt N C i Δ cut,
   let r:=nVa N C i aXv.aFk Δ cut P
   P≠ ⊥ → hEH (gaj (band h m) i) r →
   ∃v:Dual.Family,n8v v P∧poB (gaj (band h m) i) (hEJ r v) P
theorem srB(f:sqR):n8F:=by
 intro g w t h m N rows i j s cut sel
 let C:=(ak5 h m).cost h*1000
 let Δ:=kR7 N C i t cut
 let aXv:=oat h m s.high
 let pick:=choose N C i aXv.aFk Δ cut
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=f8Q.mid by norm_num[median,f8Q.mid,value,ahk.Certificate.rat]) s.safe.2.2.1
 have keep:=sel.keep ht
 have q:Regular N C i j g w t Δ cut:=⟨sel,ht,keep.sub,keep.ok⟩
 have hk:band h m≤4:=by unfold baw.avW.Mixed.dQE.band;split_ifs<;>decide
 have loc:=s.sel.hFQ
 have hq:=oav hk loc.row
 have reg:=q.register ((ak5 h m).slope/1000) pick loc.gap
 have hc':sqQ aXv.aFk aXv.avN:=
  ⟨aXv.nTo,aXv.lLs.1,aXv.lLs.2,aXv.a4b⟩
 have hb:=(aXv.rUv i loc.row).srr loc.valid hc' aXv.rUy
 obtain⟨d,hc,hd⟩:=aXv.bound
 have inv:=q.nU0 s.data s.count ⟨by have:=s.low;omega,s.high⟩ hc _ aXv.limit hd ((ak5 h m).slope/1000) pick
 have ok:=aXv.ordered i loc.row
 simp only[rcN.ok,Bool.and_eq_true] at ok
 have pay:=mZQ (p:=(rrX (band h m) i).pRY) s.sel.hFy loc ok.1.1.1
 intro _ _ _ P hp _ hn ho
 obtain⟨v,hv,hv'⟩:=f s cut sel P hp hn ho
 refine⟨v,hv.1,hv',?_⟩
 have hm:=q.kRi (D:=aXv.aFk) s.sel s.count hq.stop hq.af6 hp s.service
 exact reg.tick hp hn s.sel hb pay inv aXv.nTo aXv.lLs.1 aXv.lLs.2 hv ho hm.low
  (fun _=>hEZ.nVb (by rw[aXv.rUx];norm_num))
  (fun _=>hHf.lens.nVb (by rw[aXv.rUy];norm_num))
  (fun _=>Or.inl (hEZ.nVb (by rw[aXv.rUA];norm_num)))
  (fun _=>hHf.lens.nVb (by rw[aXv.rUB];norm_num))
end baw.avW.Mixed.dQE
end
end
section
noncomputable section
namespace baw.avW.Mixed.dQE
open baw.baA ahk ahk.Geo
open ahk.Certificate.a9e ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open scoped Classical
theorem n92:sqS:=by
 intro g w t h m N rows i j s cut sel
 let C:=(ak5 h m).cost h*1000
 let Δ:=kR7 N C i t cut
 let aXv:=oat h m s.high
 let pick:=choose N C i aXv.aFk Δ cut
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=f8Q.mid by norm_num[median,f8Q.mid,value,ahk.Certificate.rat]) s.safe.2.2.1
 have keep:=sel.keep ht
 have q:Regular N C i j g w t Δ cut:=⟨sel,ht,keep.sub,keep.ok⟩
 have hk:band h m≤4:=by unfold baw.avW.Mixed.dQE.band;split_ifs<;>decide
 have loc:=s.sel.hFQ
 have hq:=oav hk loc.row
 have reg:=q.register ((ak5 h m).slope/1000) pick loc.gap
 have hc':sqQ aXv.aFk aXv.avN:=
  ⟨aXv.nTo,aXv.lLs.1,aXv.lLs.2,aXv.a4b⟩
 have hb:=(aXv.rUv i loc.row).srr loc.valid hc' aXv.rUy
 obtain⟨d,hc,hd⟩:=aXv.bound
 have inv:=q.nU0 s.data s.count ⟨by have:=s.low;omega,s.high⟩ hc _ aXv.limit hd ((ak5 h m).slope/1000) pick
 have ok:=aXv.ordered i loc.row
 simp only[rcN.ok,Bool.and_eq_true] at ok
 have pay:=mZQ (p:=(rrX (band h m) i).pRY) s.sel.hFy loc ok.1.1.1
 intro _ _ _ P hp _ hn ho
 intro v hv hback
 have hm:=q.kRi (D:=aXv.aFk) s.sel s.count hq.stop hq.af6 hp s.service
 exact reg.tick hp hn s.sel hb pay inv aXv.nTo aXv.lLs.1 aXv.lLs.2 ⟨hv,hback⟩ ho hm.low
  (fun _=>hEZ.nVb (by rw[aXv.rUx];norm_num))
  (fun _=>hHf.lens.nVb (by rw[aXv.rUy];norm_num))
  (fun _=>Or.inl (hEZ.nVb (by rw[aXv.rUA];norm_num)))
  (fun _=>hHf.lens.nVb (by rw[aXv.rUB];norm_num))
end baw.avW.Mixed.dQE
end
section
namespace ahk.Certificate.a9e.a9c
open ahk.Dual
namespace hFE
def tree:ℕ→ℕ→Bounds
 | 0=>a9l
 | 1=>a9v
 | 2=>a9B
 | 3=>a9G
 | _=>a9L
def Pass(k:ℕ)(b:f8P):Prop:=
 dZu b.ag9.law.tax∧8400≤b.ag9.law.tax.proper∧157≤b.ag9.law.tax.curve ∧
 (k=4→(b.ag9.row b.ag9.n).C≤207*unit∧(b.ag9.row b.ag9.n).G≤75*unit ∧
  (b.ag9.row b.ag9.n).J≤64*unit)
instance (k:ℕ) (b:f8P):Decidable (Pass k b):=by unfold Pass;infer_instance
def Aligned(k:ℕ)(b:f8P):=b.ag9.dQN=tree k∧Pass k b
theorem srp{k:ℕ}{l:List Bin}{i:Bin}
  (h:Aligned k (gaj k i))
  (next:∀j∈l,Aligned k (gaj k j)):
  ∀j∈i::l,Aligned k (gaj k j):=by
 intro j hj
 rcases List.mem_cons.mp hj with rfl|u
 · exact h
 exact next j u
theorem srh:∀i∈f8Q.aQ9 0,Aligned 0 (gaj 0 i):=
 fun _ h=>by simp[f8Q.aQ9] at h
theorem sri:∀i∈f8Q.aQ9 1,Aligned 1 (gaj 1 i):=
 srp (i:=j1N) (show Aligned 1 f9X from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j1O) (show Aligned 1 f97 from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j1S) (show Aligned 1 f9F from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j1T) (show Aligned 1 f9O from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j1U) (show Aligned 1 f9Y from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j1V) (show Aligned 1 f98 from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j1W) (show Aligned 1 f9G from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j1X) (show Aligned 1 f9P from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j1Y) (show Aligned 1 f9Z from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j1Z) (show Aligned 1 f99 from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j1P) (show Aligned 1 f9H from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j1Q) (show Aligned 1 f9Q from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j1R) (show Aligned 1 f90 from ⟨rfl,by decide+kernel⟩) <|
 (by simp)
theorem srj:∀i∈f8Q.aQ9 2,Aligned 2 (gaj 2 i):=
 srp (i:=j2s) (show Aligned 2 gaa from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j2t) (show Aligned 2 f9I from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j2v) (show Aligned 2 f9R from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j2w) (show Aligned 2 f91 from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j2x) (show Aligned 2 gab from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j2y) (show Aligned 2 f9J from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j2z) (show Aligned 2 f9S from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j2A) (show Aligned 2 f92 from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j2B) (show Aligned 2 gac from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j2C) (show Aligned 2 f9K from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j2u) (show Aligned 2 f9T from ⟨rfl,by decide+kernel⟩) <|
 (by simp)
theorem srk:∀i∈f8Q.aQ9 3,Aligned 3 (gaj 3 i):=
 srp (i:=j21) (show Aligned 3 f93 from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j22) (show Aligned 3 gad from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j26) (show Aligned 3 f9L from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j27) (show Aligned 3 f9U from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j28) (show Aligned 3 f94 from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j29) (show Aligned 3 f9C from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j3a) (show Aligned 3 f9M from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j3b) (show Aligned 3 f9V from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j3c) (show Aligned 3 f95 from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j3d) (show Aligned 3 f9D from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j23) (show Aligned 3 f9N from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j24) (show Aligned 3 f9W from ⟨rfl,by decide+kernel⟩) <|
 srp (i:=j25) (show Aligned 3 f96 from ⟨rfl,by decide+kernel⟩) <|
 (by simp)
theorem srl:∀i∈f8Q.aQ9 4,Aligned 4 (gaj 4 i):=
 srp (i:=j3G) (show Aligned 4 f9E from ⟨rfl,by decide+kernel⟩) <|
 (by simp[ahk.Certificate.a9e.f9B])
theorem n9K{k:ℕ}(hk:k≤4){i:Bin}(hi:i∈f8Q.aQ9 k):
  Aligned k (gaj k i):=by
 interval_cases k
 · exact srh i hi
 · exact sri i hi
 · exact srj i hi
 · exact srk i hi
 · exact srl i hi
end hFE
end ahk.Certificate.a9e.a9c
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA abk.Geometry ahk.Height ahk.Dual Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical Pointwise
variable{P:Ideal R}{c:Phase}{z:Entry}{E:ℚ}{F:R}{d:ℕ}{H:Raw}
variable{g:a5j}{s:K}{Γ t:Finset K}{h:ℕ}{A₀:dQA}
variable{ι κ:Type}{I:Finset ι}{D:Finset κ}{sh:ι→avX}{cv:κ→ Curve}
namespace ahm
open MvPolynomial
theorem gir(p:baC P F d)(v:bay P F H)(l:dQI P)
  (hy:1≤bbi F):1≤bbf F∧1≤bbg F:=by
 obtain⟨G,u⟩:=bbb p v hy
 have hn:tangent F (dZ8 H)∉P:=sqZ l v
 have h₃:degreeOf 3 (dZ8 H)≤bbf F:=by
  rw[u.shift]
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
  · rw[degreeOf_X_of_ne (by decide:(3:Fin 5)≠2),add_zero]
    exact degreeOf_le_iff.mpr fun e he=>(u.balance.aLs _ he).2.2.1
  exact degreeOf_le_iff.mpr fun e he=>(u.balance.top _ he).2.2.1
 have h₄:degreeOf 4 (dZ8 H)≤bbg F:=by
  rw[u.shift]
  refine(degreeOf_add_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_) ?_)
  · rw[degreeOf_X_of_ne (by decide:(4:Fin 5)≠2),add_zero]
    exact degreeOf_le_iff.mpr fun e he=>(u.balance.aLs _ he).2.2.2
  exact degreeOf_le_iff.mpr fun e he=>(u.balance.top _ he).2.2.2
 rw[srF] at hn
 constructor
 · by_contra! ha
   apply hn
   rw[pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 3 F=0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)),
    pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 3 (dZ8 H)=0 by omega),
    zero_mul,mul_zero,sub_zero]
   exact P.zero_mem
 by_contra! hb
 apply hn
 rw[pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 4 F=0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)),
  pderiv_eq_zero_of_degreeOf_eq_zero (show degreeOf 4 (dZ8 H)=0 by omega),
  zero_mul,mul_zero,sub_zero]
 exact P.zero_mem
end ahm
end ahk.Geo
end
end
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ahk.Certificate.a9e.a9c.Port
open ahk.Geo ahk.Geo.ahm ahk.Dual
def n9F:ℕ→ Panel
 | 0=>nZV
 | 1=>pLp
 | 2=>pMr
 | 3=>pNt
 | _=>pOv
def n9M:ℕ→ℕ
 | 0=>15959
 | 1=>16374
 | 2=>17484
 | 3=>16095
 | _=>10751
theorem dSc{k:ℕ}(hk:k≤4){i:Bin}(hi:i∈f8Q.aQ9 k):
  (n9F k).ok (gaj k i).ag9.dQN (n9M k)=true:=by
 rw[(hFE.n9K hk hi).1]
 interval_cases k
 · exact oA2
 · exact pLT
 · exact pMU
 · exact pNX
 · exact pOZ
end ahk.Certificate.a9e.a9c.Port
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual ahk.Geo.ahm
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}{b:f8P}
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
def n8D(b:f8P)(P:Ideal R)(r:Entry):=
 ∀{F d},baC P F d→1≤bbi F→ ∀{a:Bounds},
  Plane.fee θ (bbh F) (bbi F)/θ+1≤a.tick →
  val a.z*r.N≤hDi.B*Plane.fee θ (bbh F) (bbi F) →
  b.ag9.law.gaP a r
theorem n8x.n9Q(a:n8x r P E)(hv:dim (ggH P)=3)(p:baC P F d):
  n9P E (bbh F) (bbi F)≤r.G ∧
  Port.height E (bbh F) (bbi F) (bbg F) hDi.B≤r.H ∧
  Port.height E (bbh F) (bbi F) (bbf F) hDi.A≤r.J:=by
 have he:0≤E:=by linarith only[a.size]
 have hg:n9P E (bbh F) (bbi F)≤r.G:=
  (mul_le_mul_of_nonneg_left (p.hJt a.par.size) he).trans a.degree.ge
 have h₁:2*Plane.a θ*(bbg F:ℚ)≤hDJ P:=by
  rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
  exact(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos:(1:ℚ)≤d))
   (by norm_num[θ])).trans (p.aRU a.par.prime a.par.size hv)
 have h₂:2*Plane.a θ*(bbf F:ℚ)≤ggq P:=by
  rw[show 2*Plane.a θ=2*θ-θ^2 by unfold Plane.a;ring]
  exact(mul_le_mul_of_nonneg_left
   (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast p.pos:(1:ℚ)≤d))
   (by norm_num[θ])).trans (p.h5y a.par.prime a.par.size hv)
 refine⟨hg,?_,?_⟩
 · have hh:=(mul_le_mul_of_nonneg_left h₁ he).trans a.front.le
   norm_num[Port.height,hDi.B] at hh ⊢
   linarith only[hg,hh]
 have hh:=(mul_le_mul_of_nonneg_left h₂ he).trans a.back.le
 norm_num[Port.height,hDi.A] at hh ⊢
 linarith only[hg,hh]
theorem n8x.oaN(a:n8x r P E)(hv:dim (ggH P)=3)(p:baC P F d)
  (hy:1≤bbi F)(hx:bbi F≤2→4≤bbh F)(hb:1≤bbg F)
  (pay:n8D b P r)
  (aTj:Port.anK b.ag9.dQN E (bbh F) (bbi F) (bbf F) (bbg F) r.N):
  gin.n8A b P r:=by
 obtain⟨k,i,hk,ht,path,bid⟩:=aTj
 obtain⟨hG,hH,hJ⟩:=a.n9Q hv p
 refine⟨ahm.family (bbh F) (bbi F) (bbg F),?_,?_,poB.axis hk ht path
  ⟨bid.cls.symm,bid.limit,bid.G.trans hG,bid.H.trans hH,bid.J.trans hJ,
   bid.g.trans hG,bid.h.trans hH,bid.j.trans hJ,?_⟩⟩
 · unfold ahm.family
   split
   · exact p.full (by omega)
   split
   · exact⟨F,d,p,hy,by omega,hb⟩
   split
   · exact p.front hy (by omega)
   trivial
 · unfold ahm.family;split_ifs<;>simp
 intro hz
 have h:=bid.aKV.resolve_left hz
 exact pay p hy h.1 h.2
end ahk.Certificate.a9e.Section
end
end
end
end
section
section
section
namespace ahk.Certificate.a9e.a9c.aAy
open ahk.Dual
def nVC(k:ℕ):=if k=4 then 0 else if k=5 then 39 else if k=6 then 518 else 1175
structure pmS(a b:ℕ):Prop where
 back:a.testBit 1=true→ b.testBit 1=true
 front:a.testBit 2=true→ b.testBit 2=true
 pair:a.testBit 3=true→ b.testBit 3=true
 floor:a/16≤b/16
def pmU(i j:ℕ):=
 j<9920∧(nVq i).gan (nVq j) ∧
 ((nVv i).testBit 1=true→(nVv j).testBit 1=true) ∧
 ((nVv i).testBit 2=true→(nVv j).testBit 2=true) ∧
 ((nVv i).testBit 3=true→(nVv j).testBit 3=true) ∧
 nVv i/16≤nVv j/16
instance (i j:ℕ):Decidable (pmU i j):=by unfold pmU;infer_instance
def pmV(i:ℕ):Bool:=
 decide ((nVq i).ready∧((nVq i).l≠0 →
  pmU i (nVq i).l∧pmU i (nVq i).r))
private theorem pmW(p n:ℕ)
  (u:hJ8 p pmV=true)(v:hJ8 n (fun j=>pmV (p+j))=true):
  hJ8 (p+n) pmV=true:=by
 refine hJ9.mpr ?_
 intro j hj
 by_cases h:j<p
 · exact hJ9.mp u j h
 have hx:=hJ9.mp v (j-p) (by omega)
 rwa[show p+(j-p)=j by omega] at hx
private theorem pmX:hJ8 0 pmV=true :=Kq
private theorem pm4:hJ8 256 pmV=true:=pmW 0 256 pmX Kq
private theorem pnf:hJ8 512 pmV=true:=pmW 256 256 pm4 Kq
private theorem pnq:hJ8 768 pmV=true:=pmW 512 256 pnf Kq
private theorem pmY:hJ8 1024 pmV=true:=pmW 768 256 pnq Kq
private theorem pmZ:hJ8 1280 pmV=true:=pmW 1024 256 pmY Kq
private theorem pm0:hJ8 1536 pmV=true:=pmW 1280 256 pmZ Kq
private theorem pm1:hJ8 1792 pmV=true:=pmW 1536 256 pm0 Kq
private theorem pm2:hJ8 2048 pmV=true:=pmW 1792 256 pm1 Kq
private theorem pm3:hJ8 2304 pmV=true:=pmW 2048 256 pm2 Kq
private theorem pm5:hJ8 2560 pmV=true:=pmW 2304 256 pm3 Kq
private theorem pm6:hJ8 2816 pmV=true:=pmW 2560 256 pm5 Kq
private theorem pm7:hJ8 3072 pmV=true:=pmW 2816 256 pm6 Kq
private theorem pm8:hJ8 3328 pmV=true:=pmW 3072 256 pm7 Kq
private theorem pm9:hJ8 3584 pmV=true:=pmW 3328 256 pm8 Kq
private theorem pna:hJ8 3840 pmV=true:=pmW 3584 256 pm9 Kq
private theorem pnb:hJ8 4096 pmV=true:=pmW 3840 256 pna Kq
private theorem pnc:hJ8 4352 pmV=true:=pmW 4096 256 pnb Kq
private theorem pnd:hJ8 4608 pmV=true:=pmW 4352 256 pnc Kq
private theorem pne:hJ8 4864 pmV=true:=pmW 4608 256 pnd Kq
private theorem png:hJ8 5120 pmV=true:=pmW 4864 256 pne Kq
private theorem pnh:hJ8 5376 pmV=true:=pmW 5120 256 png Kq
private theorem pni:hJ8 5632 pmV=true:=pmW 5376 256 pnh Kq
private theorem pnj:hJ8 5888 pmV=true:=pmW 5632 256 pni Kq
private theorem pnk:hJ8 6144 pmV=true:=pmW 5888 256 pnj Kq
private theorem pnl:hJ8 6400 pmV=true:=pmW 6144 256 pnk Kq
private theorem pnm:hJ8 6656 pmV=true:=pmW 6400 256 pnl Kq
private theorem pnn:hJ8 6912 pmV=true:=pmW 6656 256 pnm Kq
private theorem pno:hJ8 7168 pmV=true:=pmW 6912 256 pnn Kq
private theorem pnp:hJ8 7424 pmV=true:=pmW 7168 256 pno Kq
private theorem pnr:hJ8 7680 pmV=true:=pmW 7424 256 pnp Kq
private theorem pns:hJ8 7936 pmV=true:=pmW 7680 256 pnr Kq
private theorem pnt:hJ8 8192 pmV=true:=pmW 7936 256 pns Kq
private theorem pnu:hJ8 8448 pmV=true:=pmW 8192 256 pnt Kq
private theorem pnv:hJ8 8704 pmV=true:=pmW 8448 256 pnu Kq
private theorem pnw:hJ8 8960 pmV=true:=pmW 8704 256 pnv Kq
private theorem pnx:hJ8 9216 pmV=true:=pmW 8960 256 pnw Kq
private theorem pny:hJ8 9472 pmV=true:=pmW 9216 256 pnx Kq
private theorem pnz:hJ8 9728 pmV=true:=pmW 9472 256 pny Kq
private theorem pnA:hJ8 9920 pmV=true:=pmW 9728 192 pnz Kq
theorem nVD:hJ8 9920 pmV=true:=pnA
theorem child{x y:ℕ}(h:Path nVq x y)(hy:y<9920):
  (nVq y).ready∧(nVq y).gan (nVq x) ∧
  pmS (nVv y) (nVv x):=by
 have sound (i:ℕ) (hi:i<9920):=of_decide_eq_true (hJ9.mp nVD i hi)
 have step {a b:ℕ} (ha:a<9920) (p:pmU a b)
   (ih:b<9920→(nVq b).ready∧(nVq b).gan (nVq x) ∧
    pmS (nVv b) (nVv x)):
   (nVq a).ready∧(nVq a).gan (nVq x) ∧
    pmS (nVv a) (nVv x):=by
  obtain⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=p
  obtain⟨_,u,v⟩:=ih h₁
  exact⟨(sound a ha).1,h₂.trans u,v.back ∘ h₃,v.front ∘ h₄,v.pair ∘ h₅,h₆.trans v.floor⟩
 induction h with
 | leaf _=>exact⟨(sound x hy).1,by unfold Bounds.gan;simp,fun h=>h,fun h=>h,fun h=>h,le_rfl⟩
 | left hl _ ih=>exact step hy (((sound _ hy).2 hl).1) ih
 | right hl _ ih=>exact step hy (((sound _ hy).2 hl).2) ih
end ahk.Certificate.a9e.a9c.aAy
end
section
noncomputable section
namespace ahk.Certificate.a9e.a9c.Port.aAy
open ahk.Geo ahk.Geo.ahm ahk.Dual ahk.Certificate.a9e.a9c.aAy
def aqm(r:atH):=
 if r.x=4∧r.y=1 then min r.rate ((392000*(2130706433*r.bh+30100)+9999999)/10000000)
 else if r.x=5∧r.y=1∧r.bh≤80 then
  min r.rate (ahl.dQA.charge true r.ah r.bh*10000000)
 else if r.x=6∧r.y=1∧r.ah≤80∧r.bh≤24 then
  min r.rate (dRh.dQA.charge r.ah*10000000)
 else if r.x=4∧r.y=2 then min r.rate ((100000*(2130706433*r.bh+4011010)+826400000000000+9999999)/10000000)
 else if r.x=5∧r.y=2 then min r.rate ((1800000*(2130706433*r.bh+4011010)+826400000000000+9999999)/10000000)
 else r.rate
def five(r:atH):=r.x=5∧r.y=1∧r.bl=58∧r.bh=100
def six(r:atH):=r.x=6∧r.y=1∧r.bh≤24∧r.al=81∧r.ah=8800
instance (r:atH):Decidable (five r):=by unfold five;infer_instance
instance (r:atH):Decidable (six r):=by unfold six;infer_instance
def traverse(ok:ℕ→Bool):ℕ→ℕ→ℕ→Bool
 | 0,_,_=>false
 | d+1,j,m=>
  let u:=ahk.Certificate.a9e.a9c.aAy.nVq j
  if u.l=0 then ok j else
  traverse ok d (if m%2=0 then u.l else u.r) (m/2)
def n8r(f x y b:ℕ):Prop:=
 f/16=0 ∨
 f/16≤11168834-5469532 ∧
 (1489907*100000000≤(11168834-5469532-f/16)*(88024*(27*x+124*y)) ∨
  1579715*100000000≤(11168834-5469532-f/16)*(88024*(27*x+124*y+7*b)))
instance (f x y b:ℕ):Decidable (n8r f x y b):=by
 unfold n8r
 infer_instance
theorem n8r.mono{f x y b x₁ y₁ b₁:ℕ}(h:n8r f x y b)
  (hxy:27*x+124*y≤27*x₁+124*y₁)(hb:b≤b₁):
  n8r f x₁ y₁ b₁:=by
 rcases h with h | ⟨hu,h⟩
 · exact Or.inl h
 refine Or.inr ⟨hu,?_⟩
 rcases h with h|h
 · exact Or.inl (h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hxy)))
 exact Or.inr (h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add hxy
  (Nat.mul_le_mul_left 7 hb)))))
theorem n8r.valid{f x y b:ℕ}{t:ℚ}(h:n8r f x y b)
  (hy:1≤y)(ht:0≤t)
  (hc:((11168834:ℚ)-5469532)/100000000 -
   1489907/88024/((27*x+124*y:ℕ):ℚ)≤t)
  (hd:((11168834:ℚ)-5469532)/100000000 -
   1579715/88024/((27*x+124*y+7*b:ℕ):ℚ)≤t):
  val (f/16)≤t:=by
 rcases h with hz | ⟨hu,h|h⟩
 · rwa[hz,val_zero]
 · apply le_trans _ hc
   let n:=27*x+124*y
   have hn:0<(n:ℚ):=Nat.cast_pos.mpr (by unfold n;omega)
   have hr:(1489907:ℚ)*100000000 ≤
     ((11168834-5469532-f/16:ℕ):ℚ)*(88024*(n:ℚ)):=by
    exact_mod_cast h
   rw[Nat.cast_sub hu,Nat.cast_sub (by decide:5469532≤11168834)] at hr
   norm_num only[Nat.cast_ofNat] at hr
   change ((f/16:ℕ):ℚ)/(100000000:ℕ) ≤
     (11168834-5469532)/100000000-1489907/88024/(n:ℚ)
   norm_num only[Nat.cast_ofNat]
   field_simp
   linarith only[hr]
 · apply le_trans _ hd
   let n:=27*x+124*y+7*b
   have hn:0<(n:ℚ):=Nat.cast_pos.mpr (by unfold n;omega)
   have hr:(1579715:ℚ)*100000000 ≤
     ((11168834-5469532-f/16:ℕ):ℚ)*(88024*(n:ℚ)):=by
    exact_mod_cast h
   rw[Nat.cast_sub hu,Nat.cast_sub (by decide:5469532≤11168834)] at hr
   norm_num only[Nat.cast_ofNat] at hr
   change ((f/16:ℕ):ℚ)/(100000000:ℕ) ≤
     (11168834-5469532)/100000000-1579715/88024/(n:ℚ)
   norm_num only[Nat.cast_ofNat]
   field_simp
   linarith only[hr]
def ajR(f:ℕ)(r:atH):=
 (f.testBit 1=true→500≤r.al) ∧
 (f.testBit 2=true→1≤r.y∧(1≤r.x∧18≤r.bl∨2≤r.x∧14≤r.bl ∨
  3≤r.x∧10≤r.bl∨4≤r.x∧6≤r.bl)) ∧
 (f.testBit 3=true→ r.x=4∧r.y=2)∧n8r f r.x r.y r.bl
instance (f:ℕ) (r:atH):Decidable (ajR f r):=by unfold ajR;infer_instance
def pnB(r:atH)(m:ℕ):=
 traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) {r with rate:=aqm r} 14875 &&
  decide (ajR (nVv j) r)) 16 (nVC (4+m%4)) (m/4)
def alternative(r:atH)(m:ℕ):=
 if five r then pnB {r with bh:=80} (m%65536) && pnB {r with bl:=81} (m/65536)
 else if six r then
  pnB {r with ah:=900} (m%65536) &&
  pnB {r with al:=901,ah:=3000} (m/65536%65536) &&
  pnB {r with al:=3001,ah:=6000} (m/65536/65536%65536) &&
  pnB {r with al:=6001} (m/65536/65536/65536)
 else pnB r m
def direction(i:ℕ):=(entry 15 0x35e30bc6678d0f19d7b70becf7ffef985f07be2f7d831fe335426dd2da09ac333866f0cfe1980636276c29c853bfa7789e7e9da27b8237c66e84d825a24b7516722cc45b68b6d4e669df73fc4f2d9e9b3cc11fe133426412c1259a8b7116222cb45fea7f94e7b9ff73bacf6d9e9b8dd71a9e325c68bcca7dac5f57be6f7ca2f9b3f3e7e708da318a1320c6504c619ac8b706644ec49da7a72f4ede9df93af27589e293d327bc2328c6784df09a213f826422c545b08b7916d29de538ca76dce3b9d773b6cf3dc63b8cd718ae365c6d3cc6bd82f310be317d42fbbdf267eccfd59fbb3f6a7ec88ca11846348c6a18c431841308660a2d2198a1b427600ed91387274e4e5c9dd93944f489ec93d511a4236846318c3098e130426f04c119a08b4c369a9d153ace715ce4b9cb73a6e7509ee13c1678a230846308fe1196136426484ce09ac130116246c35382a751ce639d573a2e70dcefc1ff838acf6f865f0d3e187c37786af0c5e1b3c347860f0fdf1bcf3f9e63bcd7799ef37de7fbcc1f98df35be677cdef9fdf336f6edec3bd977b6ef63dec57daafb35f6cbedd7d8efb5df617ecf7da5fb7df7fbecafd8dfb6bf6057db7d9a5f42be457d8afba5f54be997cb2f855f4abe557c7ef9fdf7bbeb0ffe1f873f7e7e34fce9ffd3f4a7e5afcf5faabf757e870d07190e361c6238cc71a8e344e6c9cc939ba7334e6f9cd7398e732ce629cd53986736ce699cd239947368e631cd6399c73f8e6f1cd29d953b6a76b4ec69d9d3b7a76a4efe9d993b72765cec39da73b06768cec99db33b76766cec59dab3bfc7601ed03dfe4f003e807c80fb01f103e047c48f991f723e147d28f951f6a3e4a7d54f8e9f5d3efa7ce61bf237cc6798c73196634cc6aa4df499e93752662cdc59a8b31166cccc9998333466602cdd99ab333667fccdf999f331e66bccfe9984736b96272d4e5ad4b70e6752cc39fd4b4e961d2dea5af4b6c96b92cf25bd8b3b16362d6c5a78b67164e2db8daa3b374eee9d5d387a71c4eb89cf13be27fc4e139ca739ce779ce313d827924f0c9e393cf27fc433886d10ca21984360866c8d5918f232e46dc8c891b1237c46b88cc49909341268a4d7c987930726f44d48989132b26964cf89af131e2654cc299a5333a66b4cc8e58d336296152d0a5a54b1a96d52da25ac4b5096392d525b58b2b16462c3c5a38b0716ae2cdc58b8b5d17fa2dd53a427384e189d31396276c4e039d07390e719cee49d593ab072e0edc1cc2792431886910d421904300860c8d1918b230e469c8c091a1233c46388d491a8931126c24dfc98f934f264e4c5c9ad131a26164d4c997136e261c4d389bb133626172c0e5a1cb2296052d4a5894b72965d2c325844b1096292dcc5998b5316262c0c5858b4316ca2c9458e8b154eaa9cd539427584ff09dc13ba274a4e549da9388e7324ea49cd83a7071e0ebc1cc31a3cbf896f66df25b24b7a37f46d08db11b506660cda45811b5f4ef69d7e79fcf6047ef2c5e5fe67fe36e46d933bea73d4e604c419a48b414eeb9cad3ffcf2046ef2cde5be675797f92c933aea71d4ea04d809848b514e6b9d0d3b6cf4c46f18db09b9cb7896fc6cd25924b2236804c019fc8b5437fc9cf938da7fd9e3f3c311ff93fa26ac4d9e583cbfe96e92d209b81318261a2d34596a7394e149dde7b6cf2447f18d631b9333c66e12c025aa8b2066d0cc645813b6e4ecc9d7679ecf7d9ff33c111b8933a26d4ccce5bf4b7696962ca19a28b7d16e86d113b2e7364eaf3c3e797cf66467c8d7918513fe26c72cfa59b4b6316946ddc59e8b3436529c17391cf7a4e2f3cde7b6cf1f86d70fde19bc34b864f0d1f1bbe307c7f78c5f1abe337c673cc3798cf359e6ebccb79b6f36be64bcd9798af355e66bcc4f985f32be697cd4f9a1f323e6c7cccf9b9f306f68dec5bd937b66f6adec17da2fb0df69becb7d8cfb59f673ede7d825f44be497d92f8a5f0cbe397d72fbe5f3cbe0cfd19f943f1e7ebcfc61f87df167e54fd661a4c31986130c629ac53f8a7fa4d531866314c62a4cd4992936526718d28995136a26e44d09999131c66b8cc0999133626664cc499a9337a66984d1199233646628cd51996336c6668cdd19a04b3096592fec58d1b5a36746c28d9f1b3236a46ca8db51b4076ca9c5d393a7674e8e9c1d3884f349ee93d727fd4f264ed33d667bccf399ed90d921bc437086a58d0b1a45338a6f14d029ac9319261a4d3499f932f26de4c04982934726ce4cdc9bb937e26464d8c98b330e665ccdb999dcb5b96572c889b11316268c4c319a6331896552ca25a64b46962d2d5a59f8b6f16fe2ffc5af1b4e363c6cb8d9b1b7636419dc33a867684ef09d4139827ff8e553daa7ad4f259e1b3ce9381cf079e4f3dd219a435886210c4b1816308a6514da29b05376a6f94cf298e535ca6b2cda558cab595672ade55fcab7156ae4c0c9a1931326664dcc9a7337b96372d2e5ae130226844c18993136626712cca5a44b1e960d2c9a5b34b1f165e2d7c5870b4e16dc2cb85871b6636ac6c033a06730ce4a9c6138827604ffe1ff439f477e8e8b3d9678d27719e873d1e799c31386370c9f19bf317e6afcc9f9b3f347e6fdec0fda1fb23f6c7ec4fda9fb47f667edcfdadfb3bf6f7efefdabfb06be357d6afa35f3abef57feaf935f66be2d7d5af9b5f0ebe9d7cbafb75f76bff77d11f923f047ec8fcd1fba3f0c7ea8fd31fb73f2e7e9cfde1f8a3f5a7ea4fde5ffcbf327edafc55f84bf0d7e6afd95ffcc32386f30c0e1b8e349c6538da71997372e6f5cceb985734ae655cd6b98d736ae7f9ccf3980f341e6bcec79d9f3b7e77fcedb9dbc7b38f631ed63d847b48f651eda3d887b50f661edc3d907b60f6087d10f841f483e507da0f8c1f583e707cc0fb81f783ff07d40f911f623e847d48f8d1f5a3e747de8ffd1f653e6a7dd4f9e9f153eab7cb6f8edf7dbe630d86190c34186d58d2b1ad634ea64d4c1a9a35325668acc15994b375666acd5598ab302e609cc75589ab3d569aacb55a4cb09967e6d7cd8f9b5736ce6c5cda59b2b36166d8cd919b5336866c0cd999b13369a6d21d843b307620ec81da83b607668ec91d8a3b3c76c19d5139a27144ede1c4a7a94f329ee53c8a7b14f7a9e753de8384cf499e333d0c7be434c86a90d12199231ea6ad4d4a9895372a6654d32996536ca6694dd29b4b3396686ac855b7cb6196432d0658aab3556eaace65fccb7996b32d365aecb2d96db2dd659acb2596cb2d785969b0d36ea6cd4daa9b65364a6d14db89b16364c6ff0dbe1b5c36109c813a0270c37f21cb438e875d0efa1c2a7a54f1a9e449cc67a8cf231e790c3218a430486248c3a98b5342a6054d8a9915370a6194d929925344a6f64dac981ab49561f2d3e597cb01964aac155a2ab3196e32d46588cb1d96332c3659ecb55962b2d16582cb1e17fc2df859f0b76166c2c54d849b31360a6d18d831b5136786c70db61b2c36ce1d3c3bc870d0e9a1db439e87350eea1d5438127419ec33c467b48371460c1dd419d431146e81d6f195e373c6c78d279857b4af7f5ed82f93df70c614efecdae675faef79fef3ade7669e004d019948bff4ee69c1cfa823feced99dfeb8fe76bce979dcf390131026a22c7d3b8a76d9ebb8cfbda77b5ef6257d4af94f36cbeff7debda45f6fbffafd611feab2796766c733ba671bcec0cd4f3934f339ea93d8d38ecf453e208dfcdad9b2cce799caf385e713cead3c4e799e7034eab3df77fee36dc6ab8d17181f36af6017cbefa83f7d7e888df55ffcb7476366da1d9a6754ce879c8f3b9cf469e029ce27964f3dde4c8cfa9fe536356bf2ca6bfecb0cce999cff3826703cea73c1a784a7fa4e7c1c7779dc35b86170def19de35af693eda7dfc5ff7be20fc75fb4c32986cd4d959bb5b5d56ff2fe1db59b2876e0ec5338e3b244ff39db27a327209ffa3cb2184437ea66d4dfd591ab1f96135df6583d77336899d23394677f8ffd1dc73bf87124e2c1d747a2c35186d28cab199635cc6d98c931916362c6014dd319a6301c6da4c749ae93096692cd05990b36167f2cfee59fcb2996d32db55839b47364e6c3cda79b2f36de6cdcdbb9b6d3630ed61dae3b38cef19fe33b76736ceed9d6b3bd673ace9f9cbf3bbe7f7cff71d6e3b1e71b8fef1d5c3bb87170e6e1c6e7adcf639eb63cec7bd8ffb1e0c9ce839e8f7286450d721bca32146628c65195236a46b48de91826364c7f24c24994932d26b64c429985354a6294de5994ab0156c2ac355aaab0b5656adad5922b6456a8ac74dae9bfd36fa6ca4d9c9b7ecebd9d3b3976726cead9d8b3b9670fcecf9d5f38be737ce771d5e3bdc7178eef1cde3b7c75f8e3f1cfe397875f0e573d9c7ab8f4f1e1e3c7c79f8f624ecc1fe4799430286390ce51fca36146148dc91a5231a46748fe91a2633926f24d249b4931b26414d42982533b27f64c65984ab415662ac455a8ab655696ac115a22b145668ac315a62b74567a6d24db49b3ece3d9c3b3836746cecd9c4b3996707ce4f9d1f399c7738ea71d8e393c7678e0f1d1e397c70f8e9f1c3c38f874b9e8e3c9c78b8f371eee3cbc7a127260e5a3d8c1a38315860e0d05185632d669acd0b9a9731756aeadbd59fab5a560d6d1ad935b66b69d6c3ad8f5b7937f26d64dbc3b3876c8ed11d963b6c76f8ed31dfe5716ce859c0b391676ace559d2b385671aceb19c633b6c7658eeb1cd63aac7158eb61fec3bd873b0ed61cac3a5870b0ebc3cf87bf0ffe1e663dcc7b18f044ee41de47b8834106550d251a2a31ac637ad2f5b3ab2f56beade95fd2b0e56ecacb95b72b5e56b8adaada55b2ab6f56feadb65b0dae9b5cc6bb8d751ae235d32bb6572caee55daab95574aae755c6ab9357f98ebb1c7639ec77d8ffb1dae395c7258e8b1c163a5c70b8e361dcc39987270ea61dd87838f2b1ed63c6c7aa8f351e441d483b28f3106c20c2a184a30d46a28c2d985eb47561eac7d5992b2a566cad595a72b1e567cacf15fe2b7c57f0aceadad5b2cb60b5d16b90d761ae835c06bfc5778ae715c32b995712aec55c8aba157398ef31d46388c7318ec31dc6389c7238e431d06380c7438e071d1c3b187230e0e1c4c3ab0f361e163d2c7898f531e2a3c013b107251e9e0c3c1b3832f06c70c271fd7311e6a3ccc79b8f321e613cd8799ebb7d77faec13da27b24f6c9ec53daa7b34f6e9ec33da67bf8f659edb3d8e7b5cf679edf3dfe7b0c3e987cb0fb61f1c3eb87cf0fbe1ffc3e287d50f9a1f743e487d90f831f463e4c7d98f8b1f563e6c7dd8f871f4e3edc7cb8f8f1f5e3e7c7df8fff1f0d3e9a7cb4fb69ffd3e637dc6f9adf75bedb7d76f9edf05be2b7ff6f99831306460c0c182c33ac6354c6d9adb33366a6cd8b9a9eb63d627accf598eb71d6d3ac1ed895b52b6656dcad915b62b6856c2adbe5bfcb612ed25d90bb3176c2ed45d88bb55762aed95d92bb45760aec35dbe573caeb95c72bba5734ae9b1c36396c75aaff91df239e47f88edd1cba3bc474e8e1d1d623b487290e921db87970f4e1e1c3c787fd0f7a1ff83df079e0f741e683df039907391e920c241908352865a8c15199d373a6974c6e9add32aa60fad0f591eb05d6c3ac475a8eb09d653ace958b2b66564cac715b42b2856296d52d9a5b74b6396d72d9e5b68b6996fe2dbc5b38b6a16d62d8c5b58ae315dc2b985750ae895c12b94c7198eb31c2abb6475c8e391ce23b447288e311d2238447648e6e5d5cbb30f261e8c3c1878b0f6a1eb43c6879d0f5c1e383d507920f1c0e841d14794831106f50c4a180a325460f4c2e9b5d33ba6f74d26991b303d603ad07590eb1256a4ac295a52b46560cac215a42b1856b0ade159c2b3056e0ad92d925b44b6096ca2da45b08b6216c32d8c9b60ae415d02b805710ae931c263b4c702ae991c3239647748e691d5238a47448e491c1239197172ece5c9cba397072eed1cda3950f4a1ed83cb07a60f0c1e283db038107051ec40db41aa837e86cd0ced1bda309a6981da81a10325064d0d5d19ba329a7f5acd0382034406180c08182834e862e8d9d186d366d62dadabbaa071bc6978c4f191e303c6417d1effe6340c6ed3ffa7fdcf75dedbbc4d3fda7fe46808ffeb9f4f7b9e6bbcb7788a76b4e5b8c7afb95f32be817da2fbd3ffc465f6fed5ff9bf9aedf5fff39de7594eb69dbe79623ff567d6cdeba7d71fae7f5cee7a4a74b4ed69df7186e305c655ede2faebf6bfe688d6d5ff5b47eef35cbebbfe7369efd3ce77b4ef55de1bbc8d3aeef1b3e528d7a9ff531b56f6ada6bbbf70faebf9d3ab975764367e1d377b99ffb86570d9fd83fb17f67d7d7afb55f5fbffcfd3efb93f397e9afd2ffb8c301869f6d4d5bf5b39aeaf5dbf38b4f61ded39dfc7ff8f7d1e667d8a1a043f7d676aff95a4d717aecd5c3ab90ef61cede3d7c78e8f533ee70d4e1b3e34de64befe7dfe5f38be40fcc1faac36586230dba9afebfd66e6ade5daf5b7176b35feb3b46749cff41d027be4ffa86850d35197531fd7f54ccd5bfdb7e56356c66ba96708ce219da83a3070e0ed60d4c19ea3fac6b54cea98eb35d667acdf59b6b34b6656cdad991733756eeacaf5b5eb73d66d6c5adab5b2eb6dd6c3eda3db17b6af6ca5db4bb1976b2ecd5dbabb6dae3b5d76b9ed77daffb5c9ebb3d70bae975caebb5d71baeb75ceebbdd7fbaeed5ffab9e6f1cdeb9bc337a66f2cded9bcd379b571e9ebd3c3a7a74f2e9edd3c537aa6f04ded73ca7784ef49de33bc977b2ef2f5edebc7d7bdaf3b5ff6bd4d7829f793ff03c027ac8351063a8d9518b6336c6474d8e9a1d30fa69f4cbe9a3d327a6cf4c9f5a3eb17d6f54daa983ab27569eadc95b52b49d633ad6759ceb79d7f3acdedbbdb15ae4b5d96baad735aeeb5cb6ba3d703ae875c8ebb1d713aea75ccebb9d71eaebd5cfabbf576eae765decbfd971f2ebe5cfcbbf97ff2ede5d0cbb197772e1e5cbcba7970b9e03bd07788ef51de2bbd17785af4b5e56bdad782ef1b5eb6bccd7b9affc0ed69cac193837587fa8deb1a9d3136634ac0ada0bb4d77f55c1aba3575e8e941c683ad07049ff20dda1ad437d46ea8c4e9fdd36256d8adc2db2577aaead5d0c39507f836086dc0dbc833686350d7519aa303a6574c895962b30b6d15d4ab8b57030e141c90dfe0b44368c0c2c19ac36b46cd8c67186b312e6416c05d96bb54ae295c2439c875c0e903ca47819f72062a0d5a1ada35546af4d2a9a12b50d6c16d22b9257612e425dc23a347780ef06df05b807491e640cd418b431b462a8c5e98553025621ad415945708ae825c04b9847068e701ce0d9e0b300e123c981ad832d86568c9b19ce30f665ecc7d99fb37f66c6cdfb99f731ee6ddccd75baeb27b6276d4ed99db73b6f76ceedaddb3b76f6ec6ddadbb4b7656edaddb0f721ee63ddc7b88f751eed3dd67bba775ceeba5ff4bbe973d2ef25fe4b9c97712ee65cccbb16f22de49bfe37bc6f38deb1bc637b06f70de61bd437886f415ec2bcc57b8af595e72bde57fcaf135e46bd8d7a1af001ea03d24fa9032d068d0d2d1b9a319a63b4cf69bed3fda7f34d7d993b367663bacf75beeb52d649ad5359a6b7cd7f9ade35fc6b1bb6d76caed85db4bb7f36de6daaf725ee83dd97b86f729ee73dd53b9a772ceed9dc73bba976d2e5a5d24bb4976b2e565d6cba99712de85bc0b7b46f28de91bfe17aaaf015ef0bd817906f40de01bd887910f721e643d487890f0a1e883d807900f450ed82d705b2071206ca0c1a185a33346d34cb69a6d35da6b34ce69bcd351a6e34c375a6eb5dd62bac135a26b64d6e9acf358c6b58d671ada35946b48d661adc6d9cdb15ee0bdc07ba2f749ee13dc67bb27724ee89dd33b8677652eaa5c54b9a97092e965c2cb8d97132ff8ddf1bb6372c6ea8ddd1b9a3708de7c5df8baf176e2ff45de8bb917322ea45c48b9117568e2d1fea393476a8e4a1d3058e0b240eb80d3019e030e062e0d3618f6346c69dcc3b9977316e64dcd9b9b96b14d6076d0edb1db23b68b6c86db1bb0b7646ed0dd81bb537626eccddb6bb7376baec75db47758ee31dce3bfc7778ee9a5c34b8e97292eb25c64ba897312e225cd17b42f285e90bc217ac2f385e30bc817a02f005e20bd417982f705e42bc457a8af195e12bd25794af695e323d647b80f101e623dc479a031406140c3418d835d86468c1b1bbb337662ecd5d9a3b326d68dac4b5996b4ad655adab58d6b0cd6cb6c16d92db61b6636d46dacdb69b6536dcbb997752ee25dd43b887708ee91dca3b827714eeb85ff0bbe173c2ed85cb0ba817f86ef0dc31bb237446eec5cd8bb3172e2e9c5d68bb517422ff05da0bad47328ea51c4a3a887610e421c103b407280e901cb059007000ec06d501b2034a069a0c7a189a36346068d96992d345a6634c1d9836b02d685ac8b5b16b0ad675ac735ae6b5ad699acb35b66b08d6236c66da4db09b6c5dc8bba17702ee81dc03b907760eee1dcc3ba297052e4a5c70ba6170c2ee05cc0bb437706e60dd41b8837562e2c5c78b87173a2e545c28bbc17382e105d8a39147428e051c443a087010eb01c6038407100e182d0038c1b2036b00ce01be035e06be0cfe197e36fc67fccffd8ffb5ff641fd83f847f0cfe66fd9dfacff23fe17fc45f83ff497ea2fcc5fb8bf5006300c581bd8337061b0c3b1ace303660dcd1b9a0db01b6816c02d8a17047618edca3810f041e843cc07808f411e423d847888f511e200d2018d033d061d0c76193a34ec6034c869a1b360d641ad815902b442e226d185950b5a16e82d439b41b2836906c20da01b60e641cca0184032406b40c741974307468e8d0d188d341a6c34d035806b105680ac10b802b0616142c6859a0b10e6e42cc85fc0b7816702d039807372c6b7adbedfbd757eff9bd6f7fbef37dedfbd9cfa79f3f3ffe7fecfa9a7594677afef5bbd737efefdd2f7abef17de5fbdff7879f6f3eb67cacfb5a776467f6d6fbb3f77cde37bfef79fef67de8e7ddcf8f9f7f3ef67dacf9da76c46d7dc5fbb7f70bde77bddf7ffef5fde6e7cbcfaf9f3b3e967dad3ba23fbee37dc9fb976f3edef7bc9f7a7ef1e4e113db51ffd36fa6f7ad7edfff707ee7fddfb795ef47de3fbd693b5a77b87fdefdf993fbf7f6fd7c27d845f0a7e4b0fff5af731fb7f2ecefbff6f4ede2dbd4f7b9ef0fde4e7d12794cffc867fad9f5bbeb2bee97dd7fbb5ef5ede87bd8f783efff5eec1dad3b54376c676cffedabeb3976f7ddbb7a7f71edff3bc4f799ef3f5ff27d5cf90cf6d1ffd0d2a1ab637fa6ffacdf5b2eb0beeffdcbfb8ff766de07bc8f7afaf7f5e2e7c543b5a77306860fed9bdb36fd6e7dfedda9f70edeadbc9b7bcef59de853c347a68f1906020cfe99bd34fd6c7dfdeda1f70feeedbd1b798ef71decd1ce07b5a73f06de0d7e187e30fe65fcc3fd97fbfebe38fc03fae3f7c7e58fda1f9c3f707ff60d2c1b6c35ec6bf4dcd997eb67b667dc4fb9b6f5deee9bc0cb814f781ed03ff419c833e87f68c7e9fbd30fd64bac8fb81f7fdeef3dfe7b8f47590e781cb039f031e063f8d7f1b7f31fe69fedbfdbbfbfc7e32fd65fa43f217ec0fd85fab030606be8dfb1b7b3ff668bafeedbef74dee7bdc1b7b26f44deb03d907940f691e740c8818fa37746ef4db75aaeb70d6dbddd7b8ef74aeff9dff8b8c87650e181d007b7031f067f8d3f9bbf337f681fcf1fb63f087e80fd05f803f017ecc0d5c1ff6379c7fdcff75a3bb07765bdd4b795777ceea11fe038c0f440e103ca81a28353466b4cb75ab6b7ad66bdcebb85773ceeac2c585a8075836c01fe01fe037e06fe0dfe1a7e37fe6bfcd6bf9d7f7afff5fc5bfab7f0efe9dfcbbfb77f3efe8bfc97fb2ff15feabfcd7fbaff0afe95fcabf817f42fe45fd8bfa97f10fea1fcc3fb87f68fe91ffe3fbc7f38feb1fc63ffe7f7cfe79fd73f8e7f05fec3fc87fa0ff01fe23fd4dfb9bf51fe63fd1df83bf277eaefdc7f84ff49fe53fda7f8cff39fef3ffe7f81ff43fec7fc4ffa9ff33fee7fc95fa2bf0ffed80dd819703fd87fe8cfb1a7b356e7feecdddbbbbf776aeec9ddb3bb0eee5dddbbb8f775eee7dddfbbff777aeff5dc2b7a56f2aded5bc6b7ad6f3adef5bfeb7996f72dffcbdf979f2f5e5e3cbd297b52f2a5ff4bde979d2f5a5e34bdc97992ffc5ef8bcf17ae2f1c5ea8bdd179aaf755e7abdf57feaf5d5e1ebd3d78baf575e6ebddd7fbaf393e327d64fb49f713e867c8cfb19f133e06bc24f859f7406f40df41af437f465e8db6982d35ed66daddb59adb75b6ab6c1bba37726eecddc5bbab7736eeeddd3bb8d775aee5addb5b8eb75d6e7addf5bfeb76b6e7eddfdbffb75f6e3eddbdb97b74f6e1eddb9b9737fe6efcdcf9baf371e6ff4dde9b9d37526ee4dcc9bae371c6e78dd31b8a37246e08dc98ba317062e345d28bb117022e505d20bbd473a8e351d2a385472a8ee21cc4382876416482c503a0037807fc0ffc1ffc37fc7ff8fff9bffbfff60dfd1bf937f66fe6dfddbf8f7f5efefdfffbf86ff4dfe5bfdb7f8eff5dfe7bfdf7ffeff1afed5fc4bf947f72fe65fdd3f9a7f54fe29fc93fb27f44fe09fdb3f967f4cfe57fc6ffadff3bfef7ffeff8bff57fe6ffd1ff93ff67feefffdffa7ff2ffed2fc3dfa7bf6ffe3ffd7ff9fff2f7edefc7dfafbf7ffffffcfdfbfbfff7ee3ecc7da8fb11f6e00c701a7037706fb0cbb1fce336e6edcd3dd87bb2f76deedfdd9fbb1f76beec5dd81b7436e46dd8db99b7736e26dd4dbadb7665e4cbd197832f165eacbdd979b2f6e5e5cbd397872f0a5ec4bc897a12f025ea4bc497b62f2c5e98bc317b22f245e08bd1178a2f155e8abc157b2af255e3abc357a6af2d5edabc1d7a3af275ecebca4f809f413e427d84f989f113ea27c00da81b1036606cc0196033606760cf61b7a36ec62b4fdd9ff6b7ed61b6d36d96db6db67b6df6dfedb616e12dd25b94b7696ff2dde5b9cb74d6ecadc95b95b70b6e36dfedbbdb73b6feeddddb9bb7576e2edd99bbb37366eacdc59bb5372a6e94dc49bb137586e30dce1bb037206ee85cd0baa17582e305c00bb047208e211c84d809b2616f42da85a90b1216842da05940b4816a82c505a80b0416c02c805b0032006d00fe81ae836e867e8c3d1a7a375a6ab4cfb58f6b0ed69dacbb5b76b1db6bb6c56d80b7416e42dc45ba8b7716e62dc65bacb70d6e8adc15baab7156eeadcd5ba5b7676e4edd1db83b74e6e1cdd19b8337266eb4dc69b8537226e84dc09ba437086e50dd01b8037642e485d80b9017402e205d02380476136826d985fd0b3a16942d885910b0216b02c605840b7016882cc05880b4016002c13f00fe05fc1bf81ff07fe077c1ef819f023e0fbc0f7836f01de0ebc0d780af025e00bc09b803f017e06fc1df80ff02be037c04f801f02de0f3c0e780cf071e01bc0c7814f009e006c01b80b7036e0edc07b81f707ee0f5c0eb80d707ce079c073816700ce043c007808f032a0fd405683ad077a0f641d4837702ee015c04b8117074e071c0d38387014e049c013809503ea04b41f681bd03b205641cd8077072e065c00b83c7018e051c0238187010e041c003811501ea00b40f6807d01b206e40cd83db06f604ec1d583cb03960fcc1b981b307c60e8c0d1801500ea053407680bd07320fa404d81db02b602ec0b580ab019607cc1d980b303c6038c0518105026a01340d6813d0332016408d80db00b600ec0d5814b01e605cc039813302c6048c0118005006a0434036803d023207a41fc83fb02f60fac035838b00960f4c0a9803300c6050c08183a5024a05141ea8375079a05b40be809901d207e40fd83bb03d604ac0c5810b03a60e4c08983c30086060c1f28025008a07540ba81cd073a0f741be816901f203ec03d80eb0056022c00580d300a6024c0e1838300060794052838501aa0ed4066819d03ba0ff40348379025206ec03883d1072202441f081930026030c1c0808301ca0f140628395036a0e3404e80dd003204e40bc80a906e20ec40e88151022207840308121078206040808165038a06140aa800d031a04740ae81fd007201e401480f1036204c4028819102c20e8401081c10282020403281a5010a015405a808d003a017407e80b9077206a40b880b10062034400880e10342028406080410002060a04140028085001a0434186828d011a06341c6804d049a05341a680cd059a07341e6802d065a02b409682ad035a0eb4136806d02da0db40f680ed05da0fb418e809d053a067408e839d05ba07741ee803d027a0cf405e82bd037a0ef400e80dd00fa09f40be837d01fa0bf40fe83fd001800b000e003c00f80d040a0804104820f04190816106c209841f08091052200c4098833103620ec417881f107e20aa405483e903d20ba4074826900d205a41b480d905b20f641428185070a01141228145018a0b140e283c504ca039417281e507ca0a5402a825502aa07541ea81b5076a05d40fa805d06ba00400380038004801d01c08281020203040e0812105420e8407081e102220644028835101620ac4038817106e203c416480c9079207241848329025200a40d483a902320c6402c825906b2076405c82b903720ee40bc8379068a009419282a500ca05941b28315012a0e541aa8035066a0ad413a837507ea057401000080030001001a01810102000418082c1004202840d0806105c20044188839104a2054406882d103a20f44138824900920d240a4800902120a2404481890712006404c829903320e640ac803902720ce403c827901f20be40fc83f9024a02940d283a5002a04540ca80d505aa04d405a807501ea0bd412e8000006000a003c0014) i+65536*(entry 47 0xdf8eef806fa1bf2ddf20df637e1bbe61be46fc977c437ca5f82ef846f89bf15df28df0b7e6bbe09be96fc077c937cadf90ef8a6fb5bf11df34df1b7e63be19beb6fc277cb37cedf94ef8e6fbdbf19df3cdffb7e73bef9be2efc24fc8b7cddf809f896fbbbf213f32dff77e227e0dbe0afcc4fc9b7d87d9cbd98bd90fb197b117b41f652f642f603ec25ec05ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) i
def switch(i:ℕ):=alternative (bpa i) (direction i)
private theorem pnE(p n:ℕ)
  (u:hJ8 p switch=true)(v:hJ8 n (fun j=>switch (p+j))=true):
  hJ8 (p+n) switch=true:=by
 refine hJ9.mpr ?_
 intro j hj
 by_cases h:j<p
 · exact hJ9.mp u j h
 have hx:=hJ9.mp v (j-p) (by omega)
 rwa[show p+(j-p)=j by omega] at hx
private theorem pnF:hJ8 0 switch=true :=Kq
private theorem pox:hJ8 96 switch=true:=pnE 0 96 pnF Kq
private theorem pnP:hJ8 192 switch=true:=pnE 96 96 pox Kq
private theorem pn0:hJ8 288 switch=true:=pnE 192 96 pnP Kq
private theorem pob:hJ8 384 switch=true:=pnE 288 96 pn0 Kq
private theorem pon:hJ8 480 switch=true:=pnE 384 96 pob Kq
private theorem por:hJ8 576 switch=true:=pnE 480 96 pon Kq
private theorem pot:hJ8 672 switch=true:=pnE 576 96 por Kq
private theorem pou:hJ8 768 switch=true:=pnE 672 96 pot Kq
private theorem pov:hJ8 864 switch=true:=pnE 768 96 pou Kq
private theorem poy:hJ8 960 switch=true:=pnE 864 96 pov Kq
private theorem pnG:hJ8 1056 switch=true:=pnE 960 96 poy Kq
private theorem pnH:hJ8 1152 switch=true:=pnE 1056 96 pnG Kq
private theorem pnI:hJ8 1248 switch=true:=pnE 1152 96 pnH Kq
private theorem pnJ:hJ8 1344 switch=true:=pnE 1248 96 pnI Kq
private theorem pnK:hJ8 1440 switch=true:=pnE 1344 96 pnJ Kq
private theorem pnL:hJ8 1536 switch=true:=pnE 1440 96 pnK Kq
private theorem pnM:hJ8 1632 switch=true:=pnE 1536 96 pnL Kq
private theorem pnN:hJ8 1728 switch=true:=pnE 1632 96 pnM Kq
private theorem pnO:hJ8 1824 switch=true:=pnE 1728 96 pnN Kq
private theorem pnQ:hJ8 1920 switch=true:=pnE 1824 96 pnO Kq
private theorem pnR:hJ8 2016 switch=true:=pnE 1920 96 pnQ Kq
private theorem pnS:hJ8 2112 switch=true:=pnE 2016 96 pnR Kq
private theorem pnT:hJ8 2208 switch=true:=pnE 2112 96 pnS Kq
private theorem pnU:hJ8 2304 switch=true:=pnE 2208 96 pnT Kq
private theorem pnV:hJ8 2400 switch=true:=pnE 2304 96 pnU Kq
private theorem pnW:hJ8 2496 switch=true:=pnE 2400 96 pnV Kq
private theorem pnX:hJ8 2592 switch=true:=pnE 2496 96 pnW Kq
private theorem pnY:hJ8 2688 switch=true:=pnE 2592 96 pnX Kq
private theorem pnZ:hJ8 2784 switch=true:=pnE 2688 96 pnY Kq
private theorem pn1:hJ8 2880 switch=true:=pnE 2784 96 pnZ Kq
private theorem pn2:hJ8 2976 switch=true:=pnE 2880 96 pn1 Kq
private theorem pn3:hJ8 3072 switch=true:=pnE 2976 96 pn2 Kq
private theorem pn4:hJ8 3168 switch=true:=pnE 3072 96 pn3 Kq
private theorem pn5:hJ8 3264 switch=true:=pnE 3168 96 pn4 Kq
private theorem pn6:hJ8 3360 switch=true:=pnE 3264 96 pn5 Kq
private theorem pn7:hJ8 3456 switch=true:=pnE 3360 96 pn6 Kq
private theorem pn8:hJ8 3552 switch=true:=pnE 3456 96 pn7 Kq
private theorem pn9:hJ8 3648 switch=true:=pnE 3552 96 pn8 Kq
private theorem poa:hJ8 3744 switch=true:=pnE 3648 96 pn9 Kq
private theorem poc:hJ8 3840 switch=true:=pnE 3744 96 poa Kq
private theorem pod:hJ8 3936 switch=true:=pnE 3840 96 poc Kq
private theorem poe:hJ8 4032 switch=true:=pnE 3936 96 pod Kq
private theorem pof:hJ8 4128 switch=true:=pnE 4032 96 poe Kq
private theorem pog:hJ8 4224 switch=true:=pnE 4128 96 pof Kq
private theorem poh:hJ8 4320 switch=true:=pnE 4224 96 pog Kq
private theorem poi:hJ8 4416 switch=true:=pnE 4320 96 poh Kq
private theorem poj:hJ8 4512 switch=true:=pnE 4416 96 poi Kq
private theorem pok:hJ8 4608 switch=true:=pnE 4512 96 poj Kq
private theorem pom:hJ8 4704 switch=true:=pnE 4608 96 pok Kq
private theorem poo:hJ8 4800 switch=true:=pnE 4704 96 pom Kq
private theorem poq:hJ8 4873 switch=true:=pnE 4800 73 poo Kq
theorem pnD:hJ8 4873 switch=true:=poq
def n8U:atH:=⟨6,6,1,1,1,12,16843568534⟩
theorem n8V:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n8U 14875 &&
  decide (ajR (nVv j) n8U∧18+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 8123=true:=by decide+kernel
def n8W:atH:=⟨6,6,1,1,13,24,19732736656⟩
theorem n8X:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n8W 14875 &&
  decide (ajR (nVv j) n8W∧18+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 3315=true:=by decide+kernel
def n8Y:atH:=⟨6,6,1,1,25,32,22845630061⟩
theorem n8Z:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n8Y 14875 &&
  decide (ajR (nVv j) n8Y∧18+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 7923=true:=by decide+kernel
def n80:atH:=⟨6,6,1,1,33,46,23480978125⟩
theorem n81:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n80 14875 &&
  decide (ajR (nVv j) n80∧18+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 4083=true:=by decide+kernel
def n82:atH:=⟨6,6,1,1,47,60,26500000000⟩
theorem n83:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n82 14875 &&
  decide (ajR (nVv j) n82∧18+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 1715=true:=by decide+kernel
def n84:atH:=⟨6,6,1,1,61,61,26500000000⟩
theorem n85:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n84 14875 &&
  decide (ajR (nVv j) n84∧18+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 1577=true:=by decide+kernel
def n86:atH:=⟨17,1,1,1,1,6,15941148320⟩
theorem n87:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n86 14875 &&
  decide (ajR (nVv j) n86∧19+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 361=true:=by decide+kernel
def n88:atH:=⟨17,1,1,1,7,15,18630708729⟩
theorem n89:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n88 14875 &&
  decide (ajR (nVv j) n88∧19+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 2409=true:=by decide+kernel
def n9a:atH:=⟨17,1,1,1,16,30,22995134040⟩
theorem n9b:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n9a 14875 &&
  decide (ajR (nVv j) n9a∧19+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 1385=true:=by decide+kernel
def n9c:atH:=⟨17,1,1,1,31,48,24342933193⟩
theorem n9d:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n9c 14875 &&
  decide (ajR (nVv j) n9c∧19+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 873=true:=by decide+kernel
def n9e:atH:=⟨17,1,1,1,49,49,26500000000⟩
theorem n9f:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n9e 14875 &&
  decide (ajR (nVv j) n9e∧19+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 24=true:=by decide+kernel
def n9g:atH:=⟨18,1,1,1,1,8,17446158568⟩
theorem n9h:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n9g 14875 &&
  decide (ajR (nVv j) n9g∧20+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 713=true:=by decide+kernel
def n9i:atH:=⟨18,1,1,1,9,20,22888612940⟩
theorem n9j:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n9i 14875 &&
  decide (ajR (nVv j) n9i∧20+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 3177=true:=by decide+kernel
def n9k:atH:=⟨18,1,1,1,21,39,23738996330⟩
theorem n9l:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n9k 14875 &&
  decide (ajR (nVv j) n9k∧20+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 3689=true:=by decide+kernel
def n9m:atH:=⟨18,1,1,1,40,40,26500000000⟩
theorem n9n:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n9m 14875 &&
  decide (ajR (nVv j) n9m∧20+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 536=true:=by decide+kernel
def n9o:atH:=⟨19,1,9301,9301,1,1,26500000000⟩
theorem n9p:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n9o 14875 &&
  decide (ajR (nVv j) n9o∧21+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 99=true:=by decide+kernel
def n9q:atH:=⟨19,1,1,1,1,7,19987837918⟩
theorem n9r:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n9q 14875 &&
  decide (ajR (nVv j) n9q∧21+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 51=true:=by decide+kernel
def n9s:atH:=⟨19,1,1,1,8,16,23749074154⟩
theorem n9t:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n9s 14875 &&
  decide (ajR (nVv j) n9s∧21+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 2099=true:=by decide+kernel
def n9u:atH:=⟨19,1,1,1,17,17,26500000000⟩
theorem n9v:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n9u 14875 &&
  decide (ajR (nVv j) n9u∧21+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 1048=true:=by decide+kernel
def n9w:atH:=⟨20,1,9301,9301,1,1,26500000000⟩
theorem n9x:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n9w 14875 &&
  decide (ajR (nVv j) n9w∧22+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 2547=true:=by decide+kernel
def n9y:atH:=⟨20,1,1,1,1,6,20641237595⟩
theorem n9z:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n9y 14875 &&
  decide (ajR (nVv j) n9y∧22+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 3747=true:=by decide+kernel
def n9A:atH:=⟨20,1,1,1,7,12,23437744047⟩
theorem n9B:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n9A 14875 &&
  decide (ajR (nVv j) n9A∧22+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 1443=true:=by decide+kernel
def n9C:atH:=⟨20,1,1,1,13,13,26500000000⟩
theorem n9D:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n9C 14875 &&
  decide (ajR (nVv j) n9C∧22+2≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
   16 (nVC 7) 2072=true:=by decide+kernel
def n8I:atH:=⟨21,1,1,1,1,1,26500000000⟩
theorem n9G:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n8I 14875 &&
  decide (ajR (nVv j) n8I∧25≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick)) 16 (nVC 7) 99=true:=by decide+kernel
def n8J:atH:=⟨22,1,1,1,1,1,26500000000⟩
theorem n9H:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n8J 14875 &&
  decide (ajR (nVv j) n8J∧26≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick)) 16 (nVC 7) 2547=true:=by decide+kernel
def n8K:atH:=⟨23,1,1,1,1,1,26500000000⟩
theorem n9I:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n8K 14875 &&
  decide (ajR (nVv j) n8K∧27≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick)) 16 (nVC 7) 577=true:=by decide+kernel
def n8L:atH:=⟨24,1,1,1,1,1,26500000000⟩
theorem n9J:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) n8L 14875 &&
  decide (ajR (nVv j) n8L∧28≤(ahk.Certificate.a9e.a9c.aAy.nVq j).tick)) 16 (nVC 7) 8=true:=by decide+kernel
def oag:atH:=⟨25,1,1,1,1,1,26500000000⟩
theorem aCv:traverse (fun j=>test (ahk.Certificate.a9e.a9c.aAy.nVq j) (oag) 14875 &&
  decide (ajR (nVv j) (oag)∧(ahk.Certificate.a9e.a9c.aAy.nVq j).z=0)) 16 (nVC 7) 0=true:=by decide+kernel
end ahk.Certificate.a9e.a9c.Port.aAy
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c.Port.aAy
open ahk.Geo ahk.Geo.ahm ahk.Dual ahk.Certificate.a9e.a9c.aAy
variable{x y a b c j d m:ℕ}{r:atH}{N:ℚ}
def n8y(f x y a b:ℕ):Prop:=
 (f.testBit 1=true→500≤a) ∧
 (f.testBit 2=true→1≤y∧(1≤x∧18≤b∨2≤x∧14≤b ∨
  3≤x∧10≤b∨4≤x∧6≤b)) ∧
 (f.testBit 3=true→x=4∧y=2)∧n8r f x y b
def n8u(x y a b:ℕ)(N:ℚ):Prop:=
 ∃k i,4≤k∧k≤7∧Path ahk.Certificate.a9e.a9c.aAy.nVq i (nVC k) ∧
  Bid (ahk.Certificate.a9e.a9c.aAy.nVq i) (14875/1000) x y a b N∧n8y (nVv i) x y a b
theorem oaL{ok:ℕ→Bool}(q:traverse ok d j m=true):
  ∃i,Path ahk.Certificate.a9e.a9c.aAy.nVq i j∧ok i=true:=by
 induction d generalizing j m with
 | zero=>contradiction
 | succ d ih=>
  simp only[traverse] at q
  split at q
  · exact⟨j,Path.leaf (by assumption),q⟩
  rename_i h
  split at q
  · obtain⟨i,p,he⟩:=ih q
    exact⟨i,.left h p,he⟩
  obtain⟨i,p,he⟩:=ih q
  exact⟨i,.right h p,he⟩
theorem pnC(h:pnB r m=true)(hc:r.covers x y a b)
  (hn:N≤val (aqm r)):n8u x y a b N:=by
 obtain⟨i,hp,ht⟩:=oaL h
 simp only[Bool.and_eq_true,decide_eq_true_eq] at ht
 obtain⟨u,he⟩:=test.sound ht.1
 have hf:=hc.cls he
 obtain⟨rfl,rfl,ha,_,hb,_⟩:=hc
 refine⟨4+m%4,i,by omega,by omega,hp,?_,?_⟩
 · exact u.bld (by norm_num) (u.cls.trans hf.symm) le_rfl ha hb hn (.inr (.inl le_rfl))
 obtain⟨v,w,t,vf⟩:=ht.2
 refine⟨fun h=>(v h).trans ha,?_,t,n8r.mono vf le_rfl hb⟩
 intro h
 obtain⟨s,k⟩:=w h
 exact⟨s,by omega⟩
theorem pmT(h:alternative r m=true)(hc:r.covers x y a b):
  ∃t:atH, ∃v:ℕ,pnB t v=true∧t.covers x y a b∧t.rate=r.rate:=by
 obtain⟨hx,hy,ha,ha',hb,hb'⟩:=hc
 unfold alternative at h
 split at h
 · rename_i p
   obtain⟨_,_,hl,hu⟩:=p
   obtain⟨c,d⟩:=Bool.and_eq_true_iff.mp h
   by_cases u:b≤80
   · exact⟨_,_,c,⟨hx,hy,ha,ha',hb,u⟩,rfl⟩
   exact⟨_,_,d,⟨hx,hy,ha,ha',show 81≤b by omega,hb'⟩,rfl⟩
 split at h
 · simp only[Bool.and_eq_true] at h
   by_cases u:a≤900
   · exact⟨_,_,h.1.1.1,⟨hx,hy,ha,u,hb,hb'⟩,rfl⟩
   by_cases v:a≤3000
   · exact⟨_,_,h.1.1.2,⟨hx,hy,show 901≤a by omega,v,hb,hb'⟩,rfl⟩
   by_cases w:a≤6000
   · exact⟨_,_,h.1.2,⟨hx,hy,show 3001≤a by omega,w,hb,hb'⟩,rfl⟩
   exact⟨_,_,h.2,⟨hx,hy,show 6001≤a by omega,ha',hb,hb'⟩,rfl⟩
 exact⟨_,_,h,⟨hx,hy,ha,ha',hb,hb'⟩,rfl⟩
theorem transport(hj:j<nZV.dQN.size)(hc:(bpa j).covers x y a b)
  (cost:∀r:atH,r.covers x y a b→ r.rate=(bpa j).rate→N≤val (aqm r)):
  n8u x y a b N:=by
 have h:alternative (bpa j) (direction j)=true:=hJ9.mp pnD j hj
 obtain⟨r,m,hp,hr,hc⟩:=pmT h hc
 exact pnC hp hr (cost _ hr hc)
end ahk.Certificate.a9e.a9c.Port.aAy
end
end
end
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Dual (Family)
open scoped Classical
variable{P:Ideal R}{F:R}{d:ℕ}
theorem baC.oas(p:baC P F d)
  (ok:2≤bbi F∨1≤bbi F∧4≤bbh F∨11≤bbh F):
  34265/10000≤ intrinsic F:=by
 rw[p.hXe,Dual.V]
 have ax:(0:ℚ)≤bbh F:=by positivity
 have ay:(0:ℚ)≤bbi F:=by positivity
 rcases ok with hy | ⟨hy,hx⟩ | hx
 · have y:(2:ℚ)≤bbi F:=by exact_mod_cast hy
   linarith only[ax,y]
 · have y:(1:ℚ)≤bbi F:=by exact_mod_cast hy
   have x:(4:ℚ)≤bbh F:=by exact_mod_cast hx
   linarith only[x,y]
 have x:(11:ℚ)≤bbh F:=by exact_mod_cast hx
 linarith only[x,ay]
theorem baC.oAZ(p:baC P F d)(x:bbh F=4)(y:bbi F=2):
  52579/10000≤ intrinsic F:=by
 rw[p.hXe,Dual.V,x,y]
 norm_num
theorem baC.oAX(p:baC P F d)(ha:500≤bbf F):
  hXd≤ idy.rate F:=by
 rw[Projection.rate,fy9]
 change hXd≤3/4*intrinsic F+(bbf F:ℚ)*88024/(4*((3119999:ℕ)+1:ℚ))
 have a:(500:ℚ)≤bbf F:=by exact_mod_cast ha
 unfold hXd
 linarith only[a,oAW F]
theorem baC.oAY(p:baC P F d)(hy:1≤bbi F)
  (ok:1≤bbh F∧18≤bbg F∨2≤bbh F∧14≤bbg F ∨
   3≤bbh F∧10≤bbg F∨4≤bbh F∧6≤bbg F):
  hXd≤hHf.rate F:=by
 rw[oAV,p.hXe,Dual.V,hXd]
 have y:(1:ℚ)≤bbi F:=by exact_mod_cast hy
 rcases ok with ⟨hx,hb⟩ | ⟨hx,hb⟩ | ⟨hx,hb⟩ | ⟨hx,hb⟩
 · have x:(1:ℚ)≤bbh F:=by exact_mod_cast hx
   have b:(18:ℚ)≤bbg F:=by exact_mod_cast hb
   linarith only[x,y,b]
 · have x:(2:ℚ)≤bbh F:=by exact_mod_cast hx
   have b:(14:ℚ)≤bbg F:=by exact_mod_cast hb
   linarith only[x,y,b]
 · have x:(3:ℚ)≤bbh F:=by exact_mod_cast hx
   have b:(10:ℚ)≤bbg F:=by exact_mod_cast hb
   linarith only[x,y,b]
 · have x:(4:ℚ)≤bbh F:=by exact_mod_cast hx
   have b:(6:ℚ)≤bbg F:=by exact_mod_cast hb
   linarith only[x,y,b]
end ahk.Geo
namespace ahk.Certificate.a9e.a9c.Port.aAy
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow ahk.Dual ahk.Geo.ahm
open scoped Classical
variable{P:Ideal R}{F:R}{N:ℚ}
variable{g:a5j}{w:K}{t Γ:Finset K}{h m:ℕ}{H:Raw}
theorem coverage{x y a b:ℕ}(ok:ahm.boa x y a b):
  ∃i<nZV.dQN.size,(bpa i).covers x y a b:=by
 have h:=oA2
 simp only[Panel.ok,Bool.and_eq_true] at h
 obtain⟨i,hi,hc⟩:=a9d.cover h.1.1 ok
 exact⟨i,hi,hc⟩
theorem site(pk:gc8 g w t h)(lo:1145≤h)(hi:h≤1336)
  (hs:801≤ m)(hm:m≤h)
  (lf:∀C τ:ℕ,2*h+m≤C→ C≤τ→47226+h≤τ+2*m→ baw.Lift.dQC g w t h τ C):
  @Sea.boa mode g w t h:=by
 refine⟨pk,by change 1145≤h+0;omega,by change h+0≤5588;omega,lo,by change 2*(h+0)≤3*h;omega,?_⟩
 change baw.Lift.dQC g w t (h+0) (45624+h) (3*h)
 exact lf _ _ (by omega) (by omega) (by omega)
theorem agx {j : ℕ} (hj : j < nZV.dQN.size)
    (st : @Sea.boa mode g w t h) (hi : h ≤ 1336)
    (hs : 801 ≤ m) (p5 : ahl.dQA.nUA g w t h m) (p6 : dRh.Uniform.dQA.nUB g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : baC P F 1) (v : bay P F H) (lt : dQI P)
    (cov : (bpa j).covers (bbh F) (bbi F) (bbf F) (bbg F))
    (ha0 : 0 < bbf F) (ha1 : bbf F ≤ 11000) (hb0 : 0 < bbg F)
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*aae.scale ≤ Γ.card)
    (q₄ : bbh F = 4 → bbi F = 1 →
       Γ.card ≤ 392000*(2130706433*bbg F+30100))
    (q₃ : 3 ≤ bbi F → 0 < ngn (bbh F) (bbi F) →
       Γ.card ≤ ngl 1145 (bbh F) (bbi F) (bbg F)) :
    N ≤ Dual.val (bpa j).rate := by
  letI : Sea.Mode := mode
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have byRow : N ≤ val (bpa j).rate := by
    have ok := hJ9.mp aKV j hj
    rw [fSn,Bool.or_eq_true] at ok
    rcases ok with ok|ok
    · rw [gxB] at ok
      have complete := (Bool.and_eq_true_iff.mp ok).2
      let k := bbg F - (bpa j).bl
      have hk : k < (bpa j).bh+1-(bpa j).bl := by unfold k; omega
      have eq : (bpa j).bl + k = bbg F := Nat.add_sub_of_le hb
      have cfa := hJ9.mp complete k hk
      have use (c : (nZ1 j k).nY6 mode.start 1336) : N ≤ val (bpa j).rate :=
        c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' (Nat.le_of_eq eq) (Nat.le_of_eq eq.symm) hn hu hc
          (fun x y _ => q₄ x y) q₃
      simp only [nZZ] at cfa
      split at cfa
      · exact use (Sea.Cue.nmg (Sea.nmh Sea.nlw)
          (Sea.nk7 Sea.nlw) Sea.nls cfa)
      exact use (Sea.Cue.valid (Sea.nlj Sea.nlw)
        (Sea.nk7 Sea.nlw) Sea.nls cfa)
    simp only [Sea.verify,Bool.or_eq_true] at ok
    have use (c : (bpa j).nY6 mode.start 1336) : N ≤ val (bpa j).rate :=
      c st st.2.2.2.1 (by omega) sub hon p v lt hx hy ha ha' hb hb' hn hu hc (fun x y _ => q₄ x y) q₃
    rcases ok with hq | ((ok | ok) | ok)
    · obtain ⟨px,py,pr⟩ := of_decide_eq_true hq
      exact Sea.nlM hc ((q₄ (hx.trans px) (hy.trans py)).trans
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _)).trans pr))
    · exact use (Sea.nlN ok)
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
      have c := p5 sub (hx.trans h₁) (hy.trans h₂) ha0 ha1 hb0 (hb'.trans h₆) hon p v lt
      rw [show ahl.dQA.oAU h m = true by
        unfold ahl.dQA.oAU; exact decide_eq_true ⟨by omega,hs⟩] at c
      have mono : ahl.dQA.charge true (bbf F) (bbg F) ≤
          ahl.dQA.charge true (bpa j).ah (bpa j).bh := by
        unfold ahl.dQA.charge
        split_ifs <;> omega
      have hr := (Nat.mul_le_mul_right 10000000 mono).trans h₇
      apply Sea.nlM hc
      exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                           exact Nat.mul_le_mul_right _ hr)
    split at ok
    · exact use (Sea.Cue.nmg (Sea.nmh Sea.nlw)
        (Sea.nk7 Sea.nlw) Sea.nls ok)
    exact use (Sea.Cue.valid (Sea.nlj Sea.nlw)
      (Sea.nk7 Sea.nlw) Sea.nls ok)
  exact byRow
end ahk.Certificate.a9e.a9c.Port.aAy
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c.Port.aAy
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow ahk.Dual ahk.Geo.ahm
open scoped Classical
variable{P:Ideal R}{F:R}{N:ℚ}
variable{g:a5j}{w:K}{t Γ:Finset K}{h m:ℕ}{H:Raw}
theorem oA1(m:ℕ):m≤(m+9999999)/10000000*10000000:=by
 have a:=Nat.div_add_mod (m+9999999) 10000000
 have b:=Nat.mod_lt (m+9999999) (by decide:0<10000000)
 rw[Nat.mul_comm]
 omega
theorem a4T{n k:ℕ}(h:N*aae.scale≤k)(hu:k≤n*10000000):
  N≤Dual.val n:=by
 have ht:=Nat.cast_le (α:=ℚ) |>.mpr hu
 norm_num[aae.scale,Dual.val,Dual.unit,rat] at h ht ⊢
 linarith only[h,ht]
theorem oAT{r:atH}(hi:h≤1336)(hs:801≤ m)
  (p5:ahl.dQA.nUA g w t h m)(p6:dRh.Uniform.dQA.nUB g w t h m)
  (sub:Γ⊆t)(hon:On g w P Γ)
  (p:baC P F 1)(v:bay P F H)(lt:dQI P)
  (cov:r.covers (bbh F) (bbi F) (bbf F) (bbg F))
  (ha0:0<bbf F)(ha1:bbf F≤11000)(hb0:0<bbg F)
  (hc:N*aae.scale≤Γ.card)
  (q₄:bbh F=4→ bbi F=1 →
    Γ.card≤392000*(2130706433*bbg F+30100))
  (q₄₂:bbh F=4→ bbi F=2→ ∀b:ℕ,bbg F≤b→Γ.card≤100000*(2130706433*b+4011010)+826400000000000)
  (q₅₂:bbh F=5→ bbi F=2→ ∀b:ℕ,bbg F≤b→Γ.card≤1800000*(2130706433*b+4011010)+826400000000000)
  (base:N≤Dual.val r.rate):N≤Dual.val (aqm r):=by
 obtain⟨hx,hy,ha,ha',hb,hb'⟩:=cov
 have cheap (n:ℕ) (q:Γ.card≤n*10000000):N≤Dual.val (min r.rate n):=by
  rcases le_total r.rate n with l|l
  · rwa[min_eq_left l]
  rw[min_eq_right l]
  exact a4T hc q
 unfold aqm
 split
 · rename_i h
   refine cheap _ ?_
   have cost:=q₄ (hx.trans h.1) (hy.trans h.2)
   exact cost.trans ((Nat.mul_le_mul_left 392000
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2130706433 hb') 30100)).trans (oA1 _))
 split
 · rename_i u
   obtain⟨px,py,pb⟩:=u
   have cap:=p5 sub (hx.trans px) (hy.trans py) ha0 ha1 hb0 (by omega) hon p v lt
   rw[show ahl.dQA.oAU h m=true by
     unfold ahl.dQA.oAU;exact decide_eq_true ⟨by omega,hs⟩] at cap
   have mono:ahl.dQA.charge true (bbf F) (bbg F)≤ahl.dQA.charge true r.ah r.bh:=by
    unfold ahl.dQA.charge
    split_ifs<;>omega
   apply cheap
   rw[mul_assoc]
   exact cap.le.trans (Nat.mul_le_mul_right _ mono)
 split
 · rename_i u
   obtain⟨px,py,pa,pb⟩:=u
   have cap:=p6 sub (hx.trans px) (hy.trans py) ha0 (ha'.trans pa) hb0 (hb'.trans pb) hon p v lt
   have mono:dRh.dQA.charge (bbf F)≤dRh.dQA.charge r.ah:=by
    unfold dRh.dQA.charge
    split_ifs<;>omega
   apply cheap
   rw[mul_assoc]
   exact cap.le.trans (Nat.mul_le_mul_right _ mono)
 split
 · rename_i u
   exact cheap _ ((q₄₂ (hx.trans u.1) (hy.trans u.2) r.bh hb').trans (oA1 _))
 split
 · rename_i u
   exact cheap _ ((q₅₂ (hx.trans u.1) (hy.trans u.2) r.bh hb').trans (oA1 _))
 exact base
theorem oaK{j:ℕ}(hj:j<nZV.dQN.size)
  (st: @Sea.boa mode g w t h)(hi:h≤1336)
  (hs:801≤ m)(p5:ahl.dQA.nUA g w t h m)(p6:dRh.Uniform.dQA.nUB g w t h m)
  (sub:Γ⊆t)(hon:On g w P Γ)
  (p:baC P F 1)(v:bay P F H)(lt:dQI P)
  (cov:(bpa j).covers (bbh F) (bbi F) (bbf F) (bbg F))
  (ha0:0<bbf F)(ha1:bbf F≤11000)(hb0:0<bbg F)
  (hn:0≤N)(hu:N≤265)(hc:N*aae.scale≤Γ.card)
  (q₄:bbh F=4→ bbi F=1 →
    Γ.card≤392000*(2130706433*bbg F+30100))
  (q₄₂:bbh F=4→ bbi F=2→ ∀b:ℕ,bbg F≤b→Γ.card≤100000*(2130706433*b+4011010)+826400000000000)
  (q₅₂:bbh F=5→ bbi F=2→ ∀b:ℕ,bbg F≤b→Γ.card≤1800000*(2130706433*b+4011010)+826400000000000)
  (q₃:3≤bbi F→0<ngn (bbh F) (bbi F) →
    Γ.card≤ngl 1145 (bbh F) (bbi F) (bbg F)):
  n8u (bbh F) (bbi F) (bbf F) (bbg F) N:=by
 have aKV:=agx hj st hi hs p5 p6 sub hon p v lt cov ha0 ha1 hb0 hn hu hc q₄ q₃
 apply transport hj cov
 intro r hr he
 exact oAT hi hs p5 p6 sub hon p v lt hr ha0 ha1 hb0 hc q₄ q₄₂ q₅₂ (he.symm ▸ aKV)
end ahk.Certificate.a9e.a9c.Port.aAy
end
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual ahk.Geo.ahm
open scoped Classical
variable{P:Ideal R}{F:R}{r:Entry}{d:ℕ}{E:ℚ}
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}{H:Raw}
theorem gin.oam(q:gin g w t Γ h P r)(p:baC P F d)(v:bay P F H)
  (ha:bbf F≤11000)(hx:bbh F=4)(hy:bbi F=2)
  (b:ℕ)(hb:bbg F≤b):Γ.card≤100000*(2130706433*b+4011010)+826400000000000:=by
 obtain⟨G,l⟩:=Slope.h5B v.lift v.dS9 p q.cover
 obtain⟨_,_,_,_,_,u⟩:=q.h5x
 exact a6I.a6H.a6L.oA0 u q.subset l.dZ7 (l.width.trans hx) (l.slope.trans hy)
  (l.first.trans_le ha) (l.second.trans_le hb) l.afs
theorem gin.oan(q:gin g w t Γ h P r)(p:baC P F d)(v:bay P F H)
  (ha:bbf F≤11000)(hx:bbh F=5)(hy:bbi F=2)
  (b:ℕ)(hb:bbg F≤b):Γ.card≤1800000*(2130706433*b+4011010)+826400000000000:=by
 obtain⟨G,l⟩:=Slope.h5B v.lift v.dS9 p q.cover
 obtain⟨_,_,_,_,_,u⟩:=q.h5x
 exact a6I.a6H.a6L.a8B u q.subset l.dZ7 (l.width.trans hx) (l.slope.trans hy)
  (l.first.trans_le ha) (l.second.trans_le hb) l.afs
end ahk.Certificate.a9e.Section
end
end
end
section
namespace ahk.Certificate.a9e.a9c.hEQ
open ahk.Dual
def cut:Nat:=215000
def gate:Nat:=900000
def offset:Nat:=170000
def hEc(w:Span):Nat:=if w.start≤900000 then 0 else w.start-215000
def eta(p:af2)(r:Nat):=
 let y:=r+170000
 y*y*p.goal/max (p.fuK*1000000) (10*p.slope*y+1000000*p.rel)
def pay(p:af2)(r n:Nat):Nat:=
 if r=0 then 0 else min (eta p r) (max (p.ga9 r) n)
def project(p:af2)(r d cap:Nat):Nat:=
 pay p r (min (p.line r (gch 101000000 d)) («over» (p.tax.base*r) (8*cap)))
noncomputable section
def gaV(e:Entry)(r:ℚ):Prop:=
 val 900000<e.t∧0<r∧r≤e.t-val 215000
def limit(p:af2)(r:ℚ):=
 let y:=r+val 170000
 y^2*p.goal/max (p.fuK/100:ℚ) (10*p.slope*y+p.rel/100)
def dHd(p:af2)(s r:ℚ):=min (limit p r) (max (p.phase.ga9 r) s)
def gaW(p:af2)(e:Entry)(f:ℚ→ℚ):=
 ∀r,gaV e r→dHd p (f r) r*e.N≤e.Q
def gaY(p:af2)(e:Entry)(d:ℚ→ℚ):=
 ∀c≥e.H,gaW p e (fun r=>p.phase.direct r (val 101000000*d r) c)
variable{w:Span}{p:af2}{e:Entry}{q d c r:ℕ}{f:ℚ→ℚ}
theorem akE(hw:val w.start≤e.t)(hr:0<(hEc w)):gaV e (val (hEc w)):=by
 have lt:900000<w.start:=by
  unfold hEc at hr
  split at hr<;>omega
 refine⟨(lt_of_not_ge (mt val_le.mp (not_le.mpr lt))).trans_le hw,val_pos hr,?_⟩
 unfold hEc
 rw[if_neg (not_le.mpr lt)]
 rw[gco,max_eq_right (sub_nonneg.mpr (val_le.mpr (by omega:215000≤w.start)))]
 exact sub_le_sub hw le_rfl
theorem gbG(p:af2)(r:ℕ):val (eta p r)≤limit p (val r):=by
 let y:=r+170000
 let a:=y*y*p.goal
 let b:=max (p.fuK*1000000) (10*p.slope*y+1000000*p.rel)
 change ((a/b:ℕ):ℚ)/100000000≤_
 apply le_trans (div_le_div_of_nonneg_right (gbi a b) (by norm_num:(0:ℚ)≤100000000))
 have h:(b:ℚ)=max (p.fuK/100:ℚ) (10*p.slope*val y+p.rel/100)*100000000:=by
  unfold b
  rw[max_mul_of_nonneg _ _ (by norm_num:(0:ℚ)≤100000000)]
  unfold val rat unit
  push_cast
  congr 1<;>ring
 rw[h]
 unfold limit
 rw[←val_add]
 change (a:ℚ)/_/100000000≤val y^2*p.goal/_
 unfold a y val rat unit
 push_cast
 exact le_of_eq (by ring)
theorem gaW.local(h:gaW p e f)(hp:0<p.tax.C)
  (hn:0≤e.N)(hq:0≤e.Q)
  (left:val w.start≤e.t)
  (gbp:gaV e (val (hEc w))→val q≤f (val (hEc w))):
  val (pay p (hEc w) q)*e.N≤e.Q:=by
 rcases Nat.eq_zero_or_pos (hEc w) with he|hr
 · simp[pay,he,hq]
 have a:=akE left hr
 apply le_trans _ (h _ a)
 apply mul_le_mul_of_nonneg_right _ hn
 unfold pay dHd
 rw[if_neg hr.ne',val_min,val_max]
 exact min_le_min (gbG p (hEc w))
  (max_le_max (Phase.gba (P:=p.phase) hp hr) (gbp a))
theorem gaY.aav(u:gaY p e f)(hp:0<p.tax.C)
  (hn:0≤e.N)(hq:0≤e.Q)(left:val w.start≤e.t)
  (hc:0<c)(hh:e.H≤val c)
  (hd:gaV e (val (hEc w))→0<f (val (hEc w))∧f (val (hEc w))≤val d):
  val (project p (hEc w) d c)*e.N≤e.Q:=by
 apply gaW.local (u _ hh) hp hn hq left
 intro ha
 obtain⟨hl,hr⟩:=hd ha
 exact p.phase.gbe (hEc w) (mul_pos (val_pos (by decide)) hl)
  ((mul_le_mul_of_nonneg_left hr (gcn _)).trans (gbE _ _)) hc
end
end ahk.Certificate.a9e.a9c.hEQ
end
section
/-! Sheet charges in the near time interval; the physical ratio is an explicit parameter. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Certificate.a9e.a9c
open ahk.Dual
namespace hEk
open ahk.aae (p scale p_pos gj8)
def Card.hEj(C:Card)(ρ:ℚ)(P:Phase)(d cap:ℚ):=
 ∀x≥0,x*d≤a5d (P.L*d)→x*(8*cap)≤1 →
  x*C.N*scale≤p*(C.H+ρ*C.n)
variable{C:Card}{ρ d cap:ℚ}{P:Phase}
theorem hHP(h:C.Span P d)(hd:0<d)(hρ:0≤ρ):
  Card.hEj C ρ P d cap:=by
 intro x _ hx _
 unfold ahk.Dual.avX.Span at h
 apply le_of_mul_le_mul_right _ hd
 have hm:C.H≤C.H+ρ*C.n:=le_add_of_nonneg_right (mul_nonneg hρ C.degree)
 linarith only[h,mul_le_mul_of_nonneg_right hx (mul_nonneg C.afs gj8.le),
  mul_le_mul_of_nonneg_left hm (mul_nonneg hd.le p_pos.le)]
theorem Card.hEj.abi{y:ℚ}(h:Card.hEj C ρ P d cap)(hd:d≤y):
  Card.hEj C ρ P y cap:=by
 intro a ha hh ht
 exact h a ha ((mul_le_mul_of_nonneg_left hd ha).trans
  (hh.trans (m7e (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))))) ht
end hEk
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
variable{C:ℕ}{N:Net Ω (Fin 5)}{i j:Bin}{E:ℚ}{g:a5j}{w:K}
 {t:Finset K}{e:Dual.Entry}{c:Children N C i j}
def hHM(u:Batch c g w t E e)(p:f8P)(ρ:ℚ):Prop:=
 ∀d:ℚ→ℚ,(∀r,hEQ.gaV e r→0<d r) →
  (∀J∈u.nodes,c.dim J=1→ ∀r,hEQ.gaV e r →
   ∀π:hHL J p.ag9.law.phase g w (u.fibre J),
   hEk.Card.hEj (hF6 J π.size.le (u.fibre J).card)
    ρ p.ag9.law.phase (value 101000000*d r) e.H) →
  hEQ.gaY p.ag9.law e d
def hEP(u:Batch c g w t E e):Prop:=
 ∀J∈u.nodes,c.dim J=1→ ∀r,hEQ.gaV e r→hFx J*r≤e.G
end ahk.Certificate.a9e.a9c
end
end
section
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo.Lens
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
open MvPolynomial (degreeOf pderiv rename)
open ahk.Geo.rek
theorem vbi:kRc.ap0:=by
 intro f i
 change intrinsic _≤1*intrinsic _+2*(intrinsic f-1*intrinsic f)
 simp
theorem vbk(p:hGk):p.lens.ap0:=by
 intro f i
 let j:=p.o (.inl 0)
 let C₀:ℚ:=4*((adu p.o baw.avW.baD.hHK 0:ℚ)+1)
 have hd:(wt (fsT slots j) (minor f (pderiv i f)):ℚ)≤2*(wt (fsT slots j) f:ℚ):=
  by exact_mod_cast reD f i j
 have hs:0<C₀:=by unfold C₀;positivity
 change p.rate _≤3/4*intrinsic _+2*(p.rate f-3/4*intrinsic f)
 unfold hGk.rate
 rw[add_sub_cancel_left]
 apply add_le_add_right
 rw[←mul_div_assoc]
 apply div_le_div_of_nonneg_right _ hs.le
 linarith only[hd]
end ahk.Geo.Lens
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Certificate.a9e ahk.Dual
open ahk.Certificate (rat)
open scoped Classical
local notation "unitC" => baw.avW.factor
variable{G C M:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}{rows:aeP (value M)}
variable{z s:ℚ}{ayn:Finset (Ideal R)}{r:Ideal R→Entry}{b:Ideal R→Bool}
variable{i j:Bin}{l:List Bin}{ajC:ℕ→ℕ→ Prop}
variable{F:aeH}
/-- The zero ideal is reserved for the unassigned part of the count. -/
structure kRT(N:Net Ω (Fin 5)) (C:ℕ) (E:ℚ) (i:Bin)
  (ayn:Finset (Ideal R))(b:Ideal R→Bool)(r:Ideal R→Entry):Prop where
 time:∀P∈ayn,value 215000≤(r P).t
 stop:∀P∈ayn,(r P).t≤value i.stop
 afs:∀P∈ayn,0≤(r P).N
 idle:∀P∈ayn,P= ⊥ → (r P).family= .base∧(r P).H=0∧(r P).J=0
 parent:∀P∈ayn,P≠ ⊥ → Parent P (b P)
 start:∀P∈ayn,P≠ ⊥ → lGN N C P (value 215000) (value i.gap) (r P).t
 jet:∀P∈ayn,P≠ ⊥ → (r P).G=akY (b P) E*a7k P
 first:∀P∈ayn,P≠ ⊥ → (r P).H=hEb.a9j E (b P) P
 second:∀P∈ayn,P≠ ⊥ → (r P).J=hFU.a9j E (b P) P
namespace kRT
theorem outer(reg:kRT N C E i ayn b r)(ss:hEY N G C E rows)
  (hp:i.check=true)(p:hGk)(w:Entry→ℚ)
  (hF:Focus N p.π fyS (adu p.o baw.avW.baD.hHK) (unitC C) 4 rows)
  (ha:∀P∈ayn,P≠ ⊥ → w (r P)=p.a9j E (b P) P)
  (hz:∀P∈ayn,P= ⊥ → w (r P)=0):
  kBq rows (value 215000) (value i.gap) (E*Dual.V) ayn
   (fun P=>w (r P)) (fun P=>(r P).t):=by
 let U:=ayn.filter (· ≠ ⊥)
 have hv (P) (h:P∈U):=mem_filter.mp h
 have hc:=p.kBy (U₀:=U) (M:=id) (f:=b) (t:=fun P=>(r P).t) ss.weights ss.scale
  (Dual.gcn 215000) (hFO hp).1 hF (fun _ _ _ _ h=>h)
  (fun P h=>reg.parent P (hv P h).1 (hv P h).2)
  (fun P h=>reg.start P (hv P h).1 (hv P h).2)
  (fun P h=>reg.time P (hv P h).1)
 refine rex hc (fun P h=>(ha P (hv P h).1 (hv P h).2).symm) ?_ ?_
 · intro P h hn
   exact hz P h (by by_contra h₀;exact hn (mem_filter.mpr ⟨h,h₀⟩))
 intro P h
 by_cases he:P= ⊥
 · exact(hz P h he).ge
 rw[ha P h he]
 exact p.hF7 ss.scale.aaS (reg.parent P h he)
end kRT
end ahk.Geo
end
end
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Dual ahk.Certificate ahk.Certificate.a9e ahk.Certificate.a9e.a9c
open scoped Classical
variable{M C G k f:ℕ}{E:ℚ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{i j:ahk.Certificate.a9e.Bin}{p:f8P}{a b:ahk.Certificate.Interval.gio E}{xx:ℕ→ℕ}{P:Ideal R}
variable{I:Finset (Ideal R)}{row:Ideal R→Entry}{ax:Ideal R→Bool}
variable{v:Family}
theorem kRT.single(reg:kRT N C E i I ax row)(hp:P∈I):
  kRT N C E i {P} ax row:=by
 have hsub:({P}:Finset (Ideal R))⊆I:=singleton_subset_iff.mpr hp
 exact⟨fun P h=>reg.time P (hsub h),fun P h=>reg.stop P (hsub h),
  fun P h=>reg.afs P (hsub h),fun P h=>reg.idle P (hsub h),
  fun P h=>reg.parent P (hsub h),fun P h=>reg.start P (hsub h),
  fun P h=>reg.jet P (hsub h),fun P h=>reg.first P (hsub h),fun P h=>reg.second P (hsub h)⟩
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.a9c
open baw baw.baA baw.avW abk.Geometry Finset Module
open ahk.Geo ahk.Dual
open scoped Classical
variable{M C G:ℕ}{N:Net Ω (Fin 5)}{E:ℚ}{L:aeP (value M)}
variable{k f:ℕ}{i j:Bin}
def Children.hGF(c:Children N C i j)(p:hGk)(E:ℚ):=
 ∑a∈c.nodes,p.cfa E (value 170000) (c.hEc a) a (c.dim a)
theorem Children.hFK(c:Children N C i j){l:List Bin}
  (s:hD7 N G C E L f l i j):
  max (c.hGF hEb E) (c.hGF hFU E)<rat 200 i.hi:=by
 apply max_lt
 · exact s.hFQ.cfa (Or.inl rfl) s.hFy.left s.hFy.weights s.hFy.scale
    c.separate c.valid c.d5e c.nonneg c.stop
 exact s.hFQ.cfa (Or.inr rfl) s.hFy.right s.hFy.weights s.hFy.scale
  c.separate c.valid c.d5e c.nonneg c.stop
end ahk.Certificate.a9e.a9c
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Dual
open scoped Classical
variable{N:Net Ω (Fin 5)}{C:ℕ}{E:ℚ}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
def vcm(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(E:ℚ)(a:Ideal R):=
 hEb.cfa E (value 170000)
  (hE5 i N C (hFq N C i a)-value 215000) a (nX8 a)
def hGg(p:hGk)(E:ℚ)(P:Ideal R):=
 if P= ⊥ then 0 else p.a9j E (hGo P) P
def hGh(E:ℚ)(P:Ideal R):=
 586300000000*hGg hEb E P+41700000000*hGg hFU E P
def hGO(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(E:ℚ)(Δ:Finset K)
  (cut:K→Ideal R)(P:Ideal R):=
 hGh E P + ∑A∈hGf (hGd Δ cut) (hFq N C i) P,hF9 N C i A
/-- Group the multiplicity, time and two section degrees at the same prime.
    The extra element accounts for children without a threefold parent. -/
def hFn(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(E:ℚ)(Δ:Finset K)(cut:K→Ideal R)
  (pick:Ideal R→Family)(P:Ideal R):Entry where
 family:=if P= ⊥ then .base else pick P
 t:=hE5 i N C P
 N:=hGX (fiber Δ (aSG N C i cut) P).card (hGO N C i E Δ cut P)
 Q:= ∑A∈hGf (hGd Δ cut) (hFq N C i) P,vcm N C i E A
 G:=if P= ⊥ then 0 else akY (hGo P) E*a7k P
 H:=if P= ⊥ then 0 else hEb.a9j E (hGo P) P
 J:=if P= ⊥ then 0 else hFU.a9j E (hGo P) P
namespace Regular
variable(q:Regular N C i j g w Γ Δ cut)(E:ℚ)(pick:Ideal R→Family)
include q
theorem vcn:
  (∑a∈hGd Δ cut,hEb.cfa E (value 170000)
   (hE5 i N C (hFq N C i a)-value 215000) a (nX8 a)) =
   q.children.hGF hEb E:=rfl
theorem hG4:
  (∑P∈hFt N C i Δ cut,(hFn N C i E Δ cut pick P).Q) =
   q.children.hGF hEb E:=by
 have kar:∀A∈hGd Δ cut,hFq N C i A∈hFt N C i Δ cut:=by
  intro A ha
  obtain⟨z,hz,rfl⟩:=mem_image.mp (mem_filter.mp ha).1
  exact mem_insert_of_mem (mem_image_of_mem (aSG N C i cut) hz)
 rw[←q.vcn]
 exact sum_fiberwise_of_maps_to kar (vcm N C i E)
end Regular
end ahk.Certificate.a9e.Section
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Dual
open scoped Classical
variable{N:Net Ω (Fin 5)}{C:ℕ}{E:ℚ}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
namespace Regular
variable(q:Regular N C i j g w Γ Δ cut)(E:ℚ)(pick:Ideal R→Family)
include q
theorem hGt(gap:i.gap≤j.gap):
  kRT N C E i (hFt N C i Δ cut) hGo (hFn N C i E Δ cut pick) where
 time:=by
  intro P _
  change value 215000≤hE5 i N C P
  unfold hE5
  split
  · exact(show value 215000≤value 900000 by norm_num[value,rat]).trans q.time.le
  exact le_max_left _ _
 stop:=by
  intro P hp
  by_cases hn:P= ⊥
  · change hE5 i N C P≤_
    rw[hE5,ite_eq_left hn]
  exact(q.hFr hp hn).2.2
 afs:=by
  intro P _
  exact le_max_left ..
 idle:=by
  intro P _ he
  simp only[hFn,ite_eq_left he,and_self]
 parent:=fun P hp hn=>(q.hFr hp hn).1
 start:=by
  intro P hp hn
  obtain⟨ht,ho⟩:=(q.hFr hp hn).2.1
  exact⟨ht,fun A ha hP hd=>(add_le_add le_rfl (Dual.val_le.mpr gap)).trans (ho A ha hP hd)⟩
 jet:=fun _ _ hn=>if_neg hn
 first:=fun _ _ hn=>if_neg hn
 second:=fun _ _ hn=>if_neg hn
end Regular
end ahk.Certificate.a9e.Section
end
end
end
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Dual
open scoped Classical
variable{N:Net Ω (Fin 5)}{C:ℕ}{E:ℚ}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}{i j:Bin}
open a9c
variable{ls:List Bin}{τ:ℚ}{M G k f:ℕ}{L:aeP (value M)}{J P:Ideal R}
variable{a:Certificate.Interval.gio E}
theorem vcs(hp:hEX J)(he:0<E)(hm:E≤16)
  (ht:value 900000<τ):
  hF4 J≤50000000000*hFU.cfa E (value 170000)
   (τ-value 215000) J 1:=by
 change hFx J+800000*hF3 J≤50000000000*((τ-value 215000)*
  ((hF3 J+(4000000/88024:ℚ)*hFx J)/(4*(4000000/88024:ℚ)*Dual.V*E)))
 have hv:0<(4000000/88024:ℚ):=by norm_num
 have hw:=Dual.hHe
 have h₂:=hF5 hp.size.le
 have h₃:=rQR hp.size.le
 have hz:685/100000≤τ-value 215000:=by norm_num[value,rat] at ht ⊢;linarith
 rw[←mul_div_assoc,←mul_div_assoc,le_div_iff₀ (by positivity)]
 apply le_trans (mul_le_mul_of_nonneg_left
  (mul_le_mul_of_nonneg_left hm (show 0≤4*(4000000/88024:ℚ)*Dual.V by positivity)) (by positivity))
 apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz
  (add_nonneg h₃ (mul_nonneg hv.le h₂))) (by norm_num))
 norm_num[Dual.V]
 linarith only[h₂,h₃]
namespace Regular
variable(q:Regular N C i j g w Γ Δ cut)
include q
theorem vcq(s:hD7 N G C E L f ls i j)
  (h:hGl M i a):
  (∑P∈hFt N C i Δ cut,hGg hEb E P)≤1490 ∧
  (∑P∈hFt N C i Δ cut,hGg hFU E P)≤1490:=by
 have reg:=q.hGt E (fun _=> .base) s.hFQ.gap
 exact⟨h.bound (reg.outer s.hFy s.hFQ.valid hEb Entry.H
   s.hFy.left reg.first (fun P hp he=>(reg.idle P hp he).2.1)) reg.stop,
  h.bound (reg.outer s.hFy s.hFQ.valid hFU Entry.J
   s.hFy.right reg.second (fun P hp he=>(reg.idle P hp he).2.2)) reg.stop⟩
theorem vco(he:0<E)(P:Ideal R)(hP:P∈hFt N C i Δ cut):0≤hGO N C i E Δ cut P:=by
 have hadj (A) (hA:A∈hGd Δ cut):0≤hF9 N C i A:=by
  obtain⟨hp,h₁,h₂,hc⟩:=q.kid hA
  have ht:=(hFo N C i A).low q.time hp h₂
  unfold hF9
  split
  · exact hG1 h₂
  next hf=>
   have hd:dim A≤1:=by unfold nX8 at hf;omega
   have hu:0≤hG2 (hE5 i N C (hFq N C i A)):=by
    unfold hG2 hGU
    norm_num[value,rat] at ht
    linarith only[ht]
   have hR:0≤hGL A:=gdM (l:=[T]) (by simpa[hEW] using hGD) hd
   have hN:=ggN hd
   have hH:=hGJ hd
   unfold hGV
   positivity
 have hpost (p:hGk):0≤hGg p E P:=by
  unfold hGg
  split
  · exact le_rfl
  next hn=>exact p.hF7 he (q.hFr hP hn).1
 exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (hpost _))
  (mul_nonneg (by norm_num) (hpost _))) (sum_nonneg fun _ h=>hadj _ (mem_filter.mp h).1)
theorem vcp(s:hD7 N G C E L f ls i j)
  (h:hGl M i a)(hm:E≤16):
  (∑A∈hGd Δ cut,hF9 N C i A)≤2025000000000 +
   nX0 (hGd Δ cut) (fun A=>hE5 i N C (hFq N C i A)):=by
 let R:=hGd Δ cut
 have hx:=(max_lt_iff.mp (q.children.hFK s)).2.le.trans (h.dSc)
 have he:=s.hFy.scale.aaS
 have ht (A) (ha:A∈R):=(hFo N C i A).low q.time (q.kid ha).1 (q.kid ha).2.2.1
 unfold nX0 nXY
 rw[sum_filter]
 apply le_trans _ (add_le_add
  (show 50000000000*q.children.hGF hFU E≤2025000000000 by linarith only[hx]) le_rfl)
 unfold Children.hGF
 rw[mul_sum]
 change (∑A∈R,hF9 N C i A) ≤
  (∑A∈R,50000000000*hFU.cfa E (value 170000)
   (hE5 i N C (hFq N C i A)-value 215000) A (nX8 A))+_
 rw[←sum_add_distrib]
 apply sum_le_sum
 intro A ha
 have hc:=(q.kid ha).2.2.2
 unfold hF9
 by_cases hf:nX8 A=1
 · rw[if_pos hf,if_neg (not_not.mpr hf),add_zero,hf]
   exact vcs ((hc.resolve_left (fun z=>by have:=z.1;omega)).2) he hm (ht A ha)
 rw[if_neg hf,if_pos hf]
 exact le_add_of_nonneg_left (mul_nonneg (by norm_num)
  (hFU.hFR he (Dual.gcn _) (q.children.nonneg A ha) hc))
theorem vct(s:hD7 N G C E L f ls i j)
  (h:hGl M i a)(hm:E≤16):
  (∑P∈hFt N C i Δ cut,hGO N C i E Δ cut P) ≤
   nX0 (hGd Δ cut) (fun A=>hE5 i N C (hFq N C i A))+940/1000*f8Q.scale:=by
 have kar:∀A∈hGd Δ cut,hFq N C i A∈hFt N C i Δ cut:=by
  intro A ha
  obtain⟨z,hz,rfl⟩:=mem_image.mp (mem_filter.mp ha).1
  exact mem_insert_of_mem (mem_image_of_mem (aSG N C i cut) hz)
 unfold hGO hGh hGf
 rw[sum_add_distrib,sum_fiberwise_of_maps_to kar,sum_add_distrib,←mul_sum,←mul_sum]
 obtain⟨h₁,h₂⟩:=q.vcq s h
 unfold f8Q.scale
 linarith only[h₁,h₂,q.vcp s h hm]
theorem vcr(s:hD7 N G C E L f ls i j)
  (h:hGl M i a)(hm:E≤16)(pick:Ideal R→Family):
  (Δ.card:ℚ) ≤
   (∑P∈hFt N C i Δ cut,(hFn N C i E Δ cut pick P).N)*f8Q.scale +
   (nX0 (hGd Δ cut) (fun A=>hE5 i N C (hFq N C i A))+940/1000*f8Q.scale):=by
 apply le_trans _ (add_le_add le_rfl (q.vct s h hm))
 rw[←q.nXV,Finset.sum_mul,←sum_add_distrib]
 exact sum_le_sum fun P hp=>nX1 _ (q.vco s.hFy.scale.aaS P hp)
end Regular
end ahk.Certificate.a9e.Section
end
end
end
section
namespace ahk.Certificate.a9e.a9c
open ahk.Dual (Phase val)
namespace hD6
open hDi
def A:ℚ:=4000000/88024
def B[bpB]:ℚ:=(bpB.b:ℚ)/88024
def rev(p:af2)(E:ℚ):=rat 200 p.hi*4*A*hDi.V*E^2/(gap*field)
def forward[bpB](E:ℚ):=gap*scale/(4*B*hDi.V*field*E^2)
def dcu[bpB](p:af2)(E:ℚ):Prop:=
 0<E∧0<p.fuK∧0<p.goal ∧
 fuK (rev p E)*100000000≤p.fuK∧c*100000≤p.slope ∧
 off (rev p E)*100000000≤p.rel∧p.goal≤1000000*forward E∧rev p E≤1 ∧
 rat 200 p.hi*(4*B*hDi.V*E^2)≤8/1000*field*gap
instance [bpB] (p:af2) (E:ℚ):Decidable (dcu p E):=by
 unfold dcu
 infer_instance
end hD6
namespace hD9
def norm[bpB](E:ℚ):=4*hD6.B*hDi.V*E
def amg[bpB](P:Phase)(E:ℚ):Prop:=
 0<E∧val 101000000*(E+2)≤val P.C∧val P.s≤hDi.V*E ∧
  P.base*ahk.aae.p*norm E≤ahk.aae.scale∧val P.axis*norm E≤1∧P.L≤72936∧E≤18
instance [bpB] (P:Phase) (E:ℚ):Decidable (amg P E):=by
 unfold amg
 infer_instance
end hD9
/-- One financial and dimensional check per sheet, independent of every claim. -/
def hD3[bpB](p:af2)(E:ℚ):Prop:=
 hD6.dcu p E∧hD9.amg p.phase E∧p.hi≤8420 ∧
 11186≤p.tax.L₀∧30996≤p.tax.L∧142138≤p.tax.L₂
instance [bpB] (p:af2) (E:ℚ):Decidable (hD3 p E):=by
 unfold hD3
 infer_instance
end ahk.Certificate.a9e.a9c
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.a9c.hD6
open ahk.Dual (val unit)
open hDi (field gap V scale arZ hGw fuK off aav tax hGu hGx
 gj8 hGv d5a hGB gxr charge)
variable{p:af2}{E a u n n' H N r y:ℚ}
theorem hEi:0<B:=by unfold B bpB.b;positivity
theorem nonneg(p:af2)(E:ℚ):0≤rev p E:=by
 unfold rev rat A V gap field
 positivity
theorem ajr(h:dcu p E)(hy:0<y):
  y^2*p.goal/max (p.fuK/100:ℚ) (10*p.slope*y+p.rel/100)*arZ (rev p E) y
   ≤ y*forward E:=by
 obtain⟨he,hp,hg,h₁,h₂,h₃,h₄,_⟩:=h
 have hp':0<(p.fuK:ℚ):=by exact_mod_cast hp
 let d:=max (p.fuK/100:ℚ) (10*p.slope*y+p.rel/100)
 have hd:0<d:=lt_of_lt_of_le (by positivity) (le_max_left ..)
 have hx:1000000*y*arZ (rev p E) y≤d:=by
  unfold arZ
  rw[mul_max_of_nonneg _ _ (by positivity:(0:ℚ)≤1000000*y)]
  apply max_le_max
  · field_simp
    linarith only[h₁]
  rw[mul_add,show(1000000*y)*(off (rev p E)/y)=1000000*off (rev p E) by field_simp]
  linarith only[h₃,mul_le_mul_of_nonneg_right h₂ hy.le]
 rw[div_mul_eq_mul_div]
 apply(div_le_iff₀ hd).mpr
 have hf:0<forward E:=by have:=hEi;unfold forward gap scale V field;positivity
 have hb:=hGw.trans_le (hGv _ _ (nonneg p E) hy)
 linarith only[mul_le_mul_of_nonneg_left hx (mul_nonneg hy.le hf.le),
  mul_le_mul_of_nonneg_left h₄ (mul_nonneg (sq_nonneg y) hb.le)]
theorem hGA(h:dcu p E)(hr:0<r)(hu:r+gap≤u)(hn:0≤n):
  p.limit r*(arZ (rev p E) u*field*n/scale)≤u*gap*n/(4*B*V*E^2):=by
 have hy:0<r+gap:=by unfold gap;positivity
 have he:=h.1
 have hf:0<forward E:=by have:=hEi;unfold forward gap scale V field;positivity
 have hz:0≤p.limit r:=by
  unfold af2.limit
  rw[show val 170000=gap by norm_num[val,rat,unit,gap]]
  have hm:0≤ max (p.fuK/100:ℚ) (10*p.slope*(r+gap)+p.rel/100):=
   le_trans (by positivity) (le_max_left _ _)
  exact div_nonneg (by positivity) hm
 have hs:p.limit r*arZ (rev p E) u≤u*forward E:=by
  apply le_trans (mul_le_mul_of_nonneg_left (d5a (nonneg p E) hy hu) hz)
  unfold af2.limit
  rw[show val 170000=gap by norm_num[val,rat,unit,gap]]
  exact(ajr h hy).trans (mul_le_mul_of_nonneg_right hu hf.le)
 have hb:0<4*B*V*E^2:=by have:=hEi;unfold V;positivity
 calc
  _=p.limit r*arZ (rev p E) u*(field*n/scale):=by ring
  _≤u*forward E*(field*n/scale):=mul_le_mul_of_nonneg_right hs
   (div_nonneg (mul_nonneg hGx.le hn) gj8.le)
  _=_:=by
   unfold forward
   have:=hGx
   have:=gj8
   have hB:0<B:=hEi
   have hV:0<V:=by norm_num[V]
   field_simp
theorem dcu.hGy(h:dcu p E)(hu:171/20000≤u)
  (hn:0<n)(hr:0≤n')(hh:0≤H)
  (hq:u*gap*(n/(4*B*V*E^2))≤rat 200 p.hi)
  (hq':u*gap*(n'/(4*A*V*E^2))≤rat 200 p.hi):
  n<field∧hGu (rev p E) u n n' H:=by
 obtain⟨he,_,_,_,_,_,_,ha,hf⟩:=h
 have bg:0<4*B*V*E^2:=by have:=hEi;unfold V;positivity
 have ag:0<4*A*V*E^2:=by unfold A V;positivity
 rw[←mul_div_assoc,div_le_iff₀ bg] at hq
 rw[←mul_div_assoc,div_le_iff₀ ag] at hq'
 refine⟨?_,nonneg p E,ha,hu,hn,hr,hh,?_⟩
 · have hl:=hq.trans hf
   unfold gap at hl
   linarith only[hl,mul_le_mul_of_nonneg_right hu hn.le,hGx]
 have hg:0<gap:=by norm_num[gap]
 unfold rev
 rw[div_mul_eq_mul_div,le_div_iff₀ (mul_pos hg hGx)]
 linarith only[mul_le_mul_of_nonneg_right hq' hGx.le]
theorem dcu.aQI(h:dcu p E)(hr:0<r)(hu:r+gap≤u)(hn:0≤n)
  (hb:N≤aav (rev p E) u n n' H):
  p.limit r*((N-tax u n n' H)/scale)≤u*gap*(n/(4*B*V*E^2)):=by
 have hz:0≤p.limit r:=by
  unfold af2.limit
  exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_left ..))
 rw[←mul_div_assoc (u*gap) n]
 apply le_trans _ (hGA h hr hu hn)
 apply mul_le_mul_of_nonneg_left _ hz
 exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr hb) gj8.le
end ahk.Certificate.a9e.a9c.hD6
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.a9c
open ahk.Geo baw.baA abk.Geometry Finset
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable{g:a5j}{w:K}{t Γ:Finset K}{h:ℕ}{E:ℚ}
variable{M G C f:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:f8P}{base:Scheme}
variable{J:Ideal R}{τ r:ℚ}
namespace hD6
open hDi (field gap V scale arZ hGw fuK off aav tax hGu hGx
 gj8 hGv d5a hGB gxr charge)
def due(P:hGk)(E τ:ℚ)(J:Ideal R):=
 P.cfa E (value 170000) τ J 0
theorem regular(hr:dcu p.ag9.law E)(hp:gc8 g w t h)
  (lo:1097≤h)(hi:h≤5588)(hg:Γ⊆t)
  (hl:Line J)(hon:On g w J Γ)(ht:value 900000≤τ+value 215000)
  (hf:due hEb E τ J≤rat 200 p.ag9.law.hi)
  (hb:due hFU E τ J≤rat 200 p.ag9.law.hi)
  (hr₀:0<r)(hr₁:r≤τ):
  p.ag9.law.limit r*gxr J τ Γ≤due hEb E τ J:=by
 have hu:171/20000≤τ+gap:=by
  norm_num[value,rat] at ht
  unfold gap
  linarith only[ht]
 have hn:0<gdJ J:=lt_of_lt_of_le (by norm_num) (hGK hl.prime hl.size hl.seed)
 have hn':0≤hGL J:=gdM (l:=[T]) (by simpa[hEW] using hGD) hl.size.le
 unfold due at hf hb ⊢
 rw[hGB] at hf hb ⊢
 change (τ+gap)*gap*(gdJ J/(4*B*V*E^2))≤_ at hf
 change (τ+gap)*gap*(hGL J/(4*A*V*E^2))≤_ at hb
 change _≤(τ+gap)*gap*(gdJ J/(4*B*V*E^2))
 obtain⟨hs,hc⟩:=hr.hGy hu hn hn' (hGJ hl.size.le) hf hb
 have small:gdJ J<bb9:=by norm_num[bb9,field] at hs ⊢;exact hs
 have hmarked:hGC J g w Γ:=⟨hl.prime,hl.size,hl.seed,hl.value,hl.other,
  small,hon,t,h,hp,lo,hi,hg⟩
 have hbill:=hmarked.hGE hc
 unfold gxr hDi.charge
 rcases le_total (((Γ.card:ℚ)-tax (τ+gap) (gdJ J) (hGL J) (hGH J))/scale) 0 with hz|hz
 · rw[max_eq_left hz,mul_zero]
   have hh:0<τ+gap:=hc.akE
   have he:=hr.1
   have hg':0<gap:=by norm_num[gap]
   have hd:0<4*B*V*E^2:=by have:=hEi;unfold V;positivity
   positivity
 rw[max_eq_right hz]
 exact hr.aQI hr₀ (add_le_add_left hr₁ _) hn.le hbill
def hD4(g:a5j)(w:K)(t:Finset K)(N:Net Ω (Fin 5))(C:ℕ)
  (i j:Bin)(E:ℚ)(p:f8P):Prop:=
 ∀(c:Children N C i j) (J:Ideal R),J∈c.nodes→c.dim J=0 →
  ∀Γ⊆t,On g w J Γ→value 900000≤c.hEc J+value 215000 →
  ∀r,0<r→ r≤c.hEc J →
  p.ag9.law.limit r*gxr J (c.hEc J) Γ≤due hEb E (c.hEc J) J
theorem hEe{ls:List Bin}(hp:gc8 g w t h)(lo:1097≤h)(hi:h≤5588)
  (s:hD7 N G C E L f ls i j)(hh:p.ag9.law.hi=i.hi)(hr:dcu p.ag9.law E):
  hD4 g w t N C i j E p:=by
 intro c J hj hd Γ hg hon ht r hr₀ hr₁
 have hc:=c.valid J hj
 rw[hd] at hc
 have hl:Line J:=(hc.resolve_right (by simp)).2
 have bound (P:hGk) (hq:c.hGF P E<rat 200 i.hi):
   due P E (c.hEc J) J≤rat 200 p.ag9.law.hi:=by
  rw[hh]
  unfold due
  apply le_trans _ hq.le
  unfold Children.hGF
  have hnn (a) (ha:a∈c.nodes):=
   P.hFR hr.1 (show 0≤value 170000 by norm_num[value,rat]) (c.nonneg a ha) (c.valid a ha)
  have hy:=single_le_sum hnn hj
  rw[hd] at hy
  exact hy
 obtain⟨hf,hb⟩:=max_lt_iff.mp (c.hFK s)
 exact regular hr hp lo hi hg hl hon ht (bound _ hf) (bound _ hb) hr₀ hr₁
end hD6
end ahk.Certificate.a9e.a9c
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open MvPolynomial (aeval)
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
variable{J:Ideal R}{N:Net Ω (Fin 5)}{G C d w j:ℕ}
variable{g:a5j}{b:K}{Γ:Finset K}{h a e:ℕ}
variable{E:Type} [Field E][Algebra Ω E][Algebra (Generic 2) E][IsScalarTower Ω (Generic 2) E]
variable{f:R →ₐ[Ω] E}
variable{D:ℚ}
theorem hEX.hHH(hJ:hEX J)(q:bbV N G C)(ht:j≤N.T)
  (hs:N.V j≤ba8 slots Ω 88021 28892 baw.avW.baD.hHK)
  (hi:∀M:Ideal R,M.IsPrime→M<J→j≤N.top M)
  (hα:(G+2*C)*88021<(j-N.top J)*(d+1))
  (hβ:(G+2*C)*28892<(j-N.top J)*(w+1)):
  ∀x:hHq,covered (fsQ fzd) (fsP fzd) d w (J.map (dIt slots Ω)) x:=by
 let:=hJ.prime
 obtain⟨u,hu,hd,hc⟩:=hJ.hHG q
 have de:(instDecidableEqFin 5)=(fun _ _=>Classical.propDecidable _):=Subsingleton.elim _ _
 rw[de] at hc
 obtain⟨hp,he⟩:=hFc slots hJ.prime (hFg hJ.dGM)
 have h₀:=Height.hHE slots hJ.prime (hFg hJ.dGM) (by simp[hJ.size])
 have hδ:RingHom.ker (bb3 J)=(J.map (dIt slots Ω)).comap (dIt slots Ω):=by
  rw[bb6,he]
 refine N.hHx q.valid ht (bcs fzd) (bcr fzd) (D:=88021) (W:=28892)
  ?_ hp h₀ hδ hu hd ?_ ?_ ?_
 · intro f hf
   have hz:=(ba9 fzd).mp (fyw.fto hs (fyF (Generic 2) (dIt slots Ω) hf))
   exact⟨hz.1,hz.2.1⟩
 · rwa[bb6]
 · rw[bb6]
   exact(Nat.mul_le_mul_right _ hc).trans_lt hα
 · rw[bb6]
   exact(Nat.mul_le_mul_right _ hc).trans_lt hβ
theorem hEX.hFT(hJ:hEX J)(q:bbV N G C)(ht:j≤N.T)
  (hs:N.V j≤ba8 slots Ω 88021 28892 baw.avW.baD.hHK)
  (hi:∀M:Ideal R,M.IsPrime→M<J→j≤N.top M)
  (hD:1≤D)(hc:((G+2*C:ℕ):ℚ)*88024≤((j-N.top J:ℕ):ℚ)*D):
  hHs J D:=by
 have hB:0<G+2*C:=by have:=q.pos;omega
 obtain⟨d,w,h₁,hd,hw,hα,hβ⟩:=hHv hB hD hc
 exact⟨fun _ _ _ _ _ _ _ hf=>
  ⟨d,w,h₁,hd,hw,hf.hHC (hJ.hHH q ht hs hi hα hβ)⟩⟩
end ahk.Geo
end
noncomputable section
variable[iρ:bpB]
set_option backward.isDefEq.respectTransparency false
namespace ahk.Geo
open baw baw.baA baw.avW abk.Geometry Finset Module
open scoped Classical
open ahk.Dual (val)
open ahk.Certificate.a9e (value)
variable{J P:Ideal R}{G C M:ℕ}{N:Net Ω (Fin 5)}{E τ s:ℚ}
variable{tab:aeP (value M)}
local notation "unitC" => baw.avW.factor
theorem hEY.hHB (ss : hEY N G C E tab) : value M ≤ age N C ⊥ := by
  have hh : tab.hHt (aha 1 0) (age N C ⊥) := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) ss.scale.fac.le
    intro i hi hr
    rw [aha,Nat.cast_zero,zero_div] at hr
    obtain ⟨t,d,ht,he,q⟩ := ss.five.axa i hi hr
    rw [← he,age]
    apply div_le_div_of_nonneg_right _ ss.scale.fac.le
    apply Nat.cast_le.mpr
    by_contra! hn
    have hzero : N.V t = ⊥ :=
      bot_unique fun _ hf => by have hv := N.acv ht hn hf; rw [Submodule.mem_bot] at hv ⊢;exact hv
    apply q.pos
    rw [hzero,show fyZ Ω (AlgHom.id Ω R) ⊥ = ⊥ by simp [fyZ]]
    exact bot_unique (fyN (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  simpa using tab.integrate (N:=1) (by decide) (x:=fun _ => age N C ⊥)
    (fun j hj => by have : j=0 := by omega
                    subst j;exact hh)
theorem hEY.hHy(ss:hEY N G C E tab)
  (hp:hEX J)(hl:hHr N C J 1 (value 215000) s (value 170000) (τ-value 215000))
  (hm:τ≤value M)(hc:τ≤value 215000+s)(hu:P.IsPrime)(hj:P<J):
  τ≤age N C P:=by
 by_cases hb:P= ⊥
 · rw[hb]
   exact hm.trans ss.hHB
 have h₀:=hHF hu hb
 have h₁:=hHz hu hj hp.prime.ne_top
 rw[hp.size] at h₁
 rcases (show dim P=3∨dim P=4 by omega) with he|he
 · exact le_trans (by linarith:τ≤value 215000+(τ-value 215000)) (hl.2.2.1 P hu hj he)
 exact hc.trans (hl.2.1 P hu hj he)
theorem hEY.hFT(ss:hEY N G C E tab)
  (hp:hEX J)(hl:hHr N C J 1 (value 215000) s (value 170000) (τ-value 215000))
  (hm:τ≤value M)(hc:τ≤value 215000+s)(hu:τ≤value 5411000)
  (hn:value 900000<τ):hHs J (hHu E τ):=by
 obtain⟨j,hj,hi,M,hM,hlt,he⟩:=under_top (N:=N) hp.prime (by rw[hp.size];decide)
 have ha:τ≤(j:ℚ)/unitC C:=he.symm ▸ ss.hHy hp hl hm hc hM hlt
 have hb:τ-value 215000≤((j-N.top J:ℕ):ℚ)/unitC C:=
  hHA ss.scale.fac ha (show age N C J≤value 215000 from hl.1)
 have hu₀:=hu
 have hu:0<τ-value 215000:=sub_pos.mpr (lt_trans (show value 215000<value 900000 by norm_num[value,Dual.val,Dual.unit,Certificate.rat]) hn)
 have hd:1≤hHu E τ:=by
  apply(le_div_iff₀ hu).mpr
  have hh:value 5411000<1:=by norm_num[value,Dual.val,Dual.unit,Certificate.rat]
  have hz:0≤value 215000:=Dual.gcn _
  linarith only[hu₀,hh,hz,ss.scale.aaS]
 apply hp.hFT ss.weights hj (ss.box _) hi hd
 have heq:((G+2*C:ℕ):ℚ)*88024=(E+2)*unitC C:=by
  push_cast
  rw[ss.scale.ratio,baw.avW.factor]
  ring
 rw[heq,hHu,←mul_div_assoc]
 apply(le_div_iff₀ hu).mpr
 have hx:=(le_div_iff₀ ss.scale.fac).mp hb
 have he:=ss.scale.aaS
 change (E+2)*unitC C*(τ-value 215000)≤_
 convert mul_le_mul_of_nonneg_right hx (show 0≤E+2 by linarith) using 1
 ring
end ahk.Geo
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.a9c
open ahk.Dual
theorem hD3.arY{p:af2}{E:ℚ}{h:ℕ}(g:hD3 p E)
  (hl:1097≤h)(hu:h≤1144):Geo.gdb p.phase h:=by
 obtain⟨_,_,_,hc,hj,hd⟩:=g
 have h₀:h≤1336:=by omega
 refine⟨hl,by omega,?_,?_,?_⟩<;>simp[hEw,hEy,h₀,hu,af2.phase]<;>omega
end ahk.Certificate.a9e.a9c
namespace ahk.Certificate.a9e.a9c.hD9
open ahk.Dual
open ahk.aae (p scale p_pos gj8)
theorem norm_pos{E:ℚ}(h:0<E):0<norm E:=by have:=hD6.hEi;unfold norm hDi.V;positivity
theorem hEi:0<hD6.B:=hD6.hEi
structure Frame(P:Phase) (E:ℚ):Prop where
 positive:0<E
 ga9:val 101000000*(E+2)≤val P.C
 side:val P.s≤hDi.V*E
 base:P.base*p*norm E≤ scale
 axis:val P.axis*norm E≤1
 bound:P.L≤72936
 slope:E≤18
theorem frame{P:Phase}{E:ℚ}(h:amg P E):Frame P E:=by
 rcases h with ⟨a,b,c,d,e,f,g⟩;exact⟨a,b,c,d,e,f,g⟩
abbrev Card:=ahk.Dual.avX
def Card.mass(C:Card):=C.H+hD6.B*C.n
def Card.q(C:Card)(E t:ℚ):=(t-val 215000)*(Card.mass C)/norm E
abbrev Card.Cartesian:=hEk.Card.Cartesian
variable{P:Phase}{C:Card}{E r d d' cap:ℚ}{z:Entry}
theorem aNJ(ha:gaV z r):0<z.t-val 215000:=ha.2.1.trans_le ha.2.2
theorem hEv(C:Card):C.H≤(Card.mass C):=
 le_add_of_nonneg_right (mul_nonneg hEi.le C.degree)
theorem hEC(C:Card):0≤(Card.mass C):=C.height.trans (hEv C)
theorem rate{y:ℚ}(hf:Frame P E)(ha:gaV z r)
  (hy:y*C.N*scale≤P.base*r*p*(Card.mass C)):y*C.N≤Card.q C E z.t:=by
 apply(le_div_iff₀ (norm_pos hf.positive)).mpr
 apply le_of_mul_le_mul_right _ gj8
 have ht:=mul_le_mul_of_nonneg_right ha.2.2 (mul_nonneg (hEC C) gj8.le)
 have hb:=mul_le_mul_of_nonneg_right hf.base (mul_nonneg ha.2.1.le (hEC C))
 linarith only[mul_le_mul_of_nonneg_right hy (norm_pos hf.positive).le,ht,hb]
theorem hEz(hf:Frame P E)(ha:gaV z r)
  (hd:0<d)(h:C.Span P d):P.line r d*C.N≤Card.q C E z.t:=by
 apply rate hf ha
 unfold Phase.line
 rw[div_mul_eq_mul_div,div_mul_eq_mul_div]
 apply(div_le_iff₀ hd).mpr
 have hr:=mul_nonneg (Nat.cast_nonneg P.base) ha.2.1.le
 linarith only[mul_le_mul_of_nonneg_left h hr,mul_le_mul_of_nonneg_left (hEv C)
  (mul_nonneg hr (mul_nonneg hd.le p_pos.le))]
theorem Frame.hEm(hf:Frame P E):0<val P.C:=by
 apply lt_of_lt_of_le _ hf.ga9
 exact mul_pos (val_pos (by decide)) (by linarith only[hf.positive])
theorem Card.Cartesian.bound(h:Card.Cartesian C P E z.t)(hf:Frame P E)
  (ha:gaV z r):P.ga9 r*C.N≤Card.q C E z.t:=by
 unfold Phase.ga9 Phase.hEl
 split
 · rename_i ht
   have h₀:=hf.ga9
   rw[show val 101000000=101/100 by norm_num[val,unit,Certificate.rat]] at h₀
   have h₁:100*P.C≤101*P.narrow:=by unfold Phase.narrow;omega
   have h₂:=val_le.mpr h₁
   rw[gcp,gcp] at h₂
   norm_num at h₂
   have hv:E+2≤val P.narrow:=by linarith only[h₀,h₂]
   have hpos:0<val P.narrow:=by linarith only[hv,hf.positive]
   have hc:(E+2)/(z.t-val 215000)≤600:=by
    apply(div_le_iff₀ (aNJ ha)).mpr
    norm_num at ht
    linarith only[hv,ht,ha.2.2]
   apply hEz hf ha (div_pos hpos ha.2.1)
   exact ahk.Dual.avX.Span.mono (h.2 hc) (div_le_div₀ hpos.le hv ha.2.1 ha.2.2)
 · apply hEz hf ha (div_pos hf.hEm ha.2.1)
   apply ahk.Dual.avX.Span.mono h.1
   rw[←mul_div_assoc]
   exact div_le_div₀ hf.hEm.le hf.ga9 ha.2.1 ha.2.2
theorem hEo(h:hEk.Card.hEj C hD6.B P d cap)(hf:Frame P E)
  (ha:gaV z r)(hd:0<d)(hc:0<cap):
  P.direct r d cap*C.N≤Card.q C E z.t:=by
 have hr:=ha.2.1
 have ht:=P.hEu hr.le hd.le hc.le
 have h₀:=(min_le_left (P.line r d) (P.base*r/(8*cap)))
 have h₁:=(min_le_right (P.line r d) (P.base*r/(8*cap)))
 change P.direct r d cap≤_ at h₀ h₁
 apply rate hf ha
 rcases Nat.eq_zero_or_pos P.base with hz|hp
 · have hy:P.direct r d cap≤0:=by simpa[hz] using h₁
   rw[le_antisymm hy ht,hz]
   simp
 have he:=mul_pos (Nat.cast_pos (α:=ℚ) |>.mpr hp) hr
 have hb:=h (P.direct r d cap/(P.base*r)) (div_nonneg ht he.le)
  (by
   rw[div_mul_eq_mul_div]
   apply(div_le_iff₀ he).mpr
   linarith only[(le_div_iff₀ hd).mp h₀])
  (by
   rw[div_mul_eq_mul_div]
   apply(div_le_iff₀ he).mpr
   linarith only[(le_div_iff₀ (by positivity:(0:ℚ)<8*cap)).mp h₁])
 rw[div_mul_eq_mul_div,div_mul_eq_mul_div] at hb
 unfold Card.mass
 linarith only[(div_le_iff₀ he).mp hb]
end ahk.Certificate.a9e.a9c.hD9
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.a9c.hD9
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable{M G C f h:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:f8P}{base:Scheme}
variable{J:Ideal R}{τ E r:ℚ}{g:a5j}{w:K}{t Γ:Finset K}
variable{ls:List Bin}
theorem sizes(s:hD7 N G C E L f ls i j)(c:Children N C i j)
  (hj:J∈c.nodes)(hd:c.dim J=1)(hp:hEX J)(hm:i.hi≤8420)(he:E≤18)
  (ht:value 900000<τ)(hh:c.hEc J=τ-value 215000):
  hF3 J≤3490000∧hFx J<bb9:=by
 have hnn (a) (ha:a∈c.nodes):=
  hFU.hFR s.hFy.scale.aaS (show 0≤value 170000 by norm_num[value,rat])
   (c.nonneg a ha) (c.valid a ha)
 have h:=(single_le_sum hnn hj).trans ((max_lt_iff.mp (c.hFK s)).2.le.trans
  (show rat 200 i.hi≤8420/200 by unfold rat;norm_num;linarith only[show(i.hi:ℚ)≤8420 by exact_mod_cast hm]))
 rw[hd,hh] at h
 change (τ-value 215000)*((hF3 J+hD6.A*hFx J)/(4*hD6.A*hDi.V*E))≤(8420/200) at h
 have ha:0<hD6.A:=by norm_num[hD6.A]
 have hv:0<hDi.V:=by norm_num[hDi.V]
 have he':=s.hFy.scale.aaS
 rw[←mul_div_assoc,div_le_iff₀ (by positivity)] at h
 have h₁:0≤hF3 J:=hFU.hFW hp
 have h₂:0≤hFx J:=hF5 hp.size.le
 have hw:685/100000≤τ-value 215000:=by
  norm_num[value,rat] at ht ⊢
  linarith only[ht]
 have h':=(mul_le_mul_of_nonneg_right hw (add_nonneg h₁ (mul_nonneg ha.le h₂))).trans h
 norm_num[hD6.A,hDi.V,bb9] at h' ⊢
 constructor<;>linarith only[h₁,h₂,h',he]
theorem hFM(s:hD7 N G C E L f ls i j)(c:Children N C i j)
  (hj:J∈c.nodes)(hd:c.dim J=1)(hp:hEX J)(hm:i.hi≤8420)
  (hM:5411000≤M)(ht:value 900000<τ)(hh:c.hEc J=τ-value 215000)
  (pk:gc8 g w t h)(arY:gdb p.ag9.law.phase h)
  (hf:Frame p.ag9.law.phase E)(hg:Γ⊆t)(hon:On g w J Γ):
  Card.Cartesian (hF6 J hp.size.le Γ.card) p.ag9.law.phase E τ:=by
 obtain⟨hH,hn⟩:=sizes s c hj hd hp hm hf.slope ht hh
 have hlate:=c.d5e J hj
 rw[hd,hh] at hlate
 have hstop:=c.stop J hj
 rw[hh] at hstop
 have hc:=hstop.trans (hFO s.hFQ.valid).2.2.1
 have hu:τ≤value 5411000:=by norm_num[value,rat] at hc ⊢;linarith only[hc]
 have hgap:τ≤value 215000+value j.gap:=by
  have hs:=hc.trans (hFO s.hFQ.valid').2.2.2
  linarith only[hs]
 have hread:=s.hFy.hFT hp hlate (hu.trans (Dual.val_le.mpr hM)) hgap hu ht
 exact hp.hFN hread hH hn hon pk arY hg hf.bound hf.slope ht
theorem hEh(s:hD7 N G C E L f ls i j)(c:Children N C i j)
  (hj:J∈c.nodes)(hd:c.dim J=1)(hm:i.hi≤8420)
  (hM:5411000≤M){e:Dual.Entry}(hr:gaV e r)(hh:c.hEc J=e.t-value 215000)
  (pk:gc8 g w t h)(arY:gdb p.ag9.law.phase h)
  (hf:Frame p.ag9.law.phase E)(hg:Γ⊆t)(hon:On g w J Γ):
  p.ag9.law.phase.ga9 r*max 0 (((Γ.card:ℚ)-hF4 J)/hDi.scale)
   ≤ hEb.cfa E (value 170000) (c.hEc J) J (c.dim J):=by
 have q:=c.valid J hj
 rw[hd] at q
 have hp:hEX J:=(q.resolve_left (by simp)).2
 have hcart:=hFM s c hj hd hp hm hM hr.1 hh pk arY hf hg hon
 have hbound:=hcart.bound hf hr
 unfold Card.q at hbound
 rw[hd,hh]
 change _≤(e.t-value 215000)*((hFY J+hD6.B*hFx J)/norm E)
 rw[←mul_div_assoc]
 exact hbound
end ahk.Certificate.a9e.a9c.hD9
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.a9c
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable{M G C f h:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:f8P}{base:Scheme}
variable{J:Ideal R}{τ E r:ℚ}{g:a5j}{w:K}{t Γ:Finset K}
variable{e:Dual.Entry}{c:Children N C i j}
def Children.hEd(c:Children N C i j)(E:ℚ)(J:Ideal R):=
 hEb.cfa E (value 170000) (c.hEc J) J (c.dim J)
structure hDZ(c:Children N C i j) (g:a5j) (w:K) (t:Finset K)
  (E:ℚ)(e:Dual.Entry) where
 nodes:Finset (Ideal R)
 some:nodes⊆c.nodes
 fibre:Ideal R→Finset K
 subset:∀J∈nodes,fibre J⊆t
 afe:∀J∈nodes,On g w J (fibre J)
 time:∀J∈nodes,c.hEc J=e.t-value 215000
 count:value 900000<e.t→e.N≤ ∑J∈nodes,c.afs J (fibre J)
 agx:(∑J∈nodes,c.hEd E J)≤e.Q
structure hD8(g:a5j) (w:K) (t:Finset K) (N:Net Ω (Fin 5))
  (C:ℕ)(i j:Bin)(E:ℚ)(p:f8P):Prop where
 lines:hD6.hD4 g w t N C i j E p
 face:∀(c:Children N C i j) (J:Ideal R),J∈c.nodes→c.dim J=1 →
  ∀Γ⊆t,On g w J Γ→ ∀(e:Dual.Entry) r,gaV e r→c.hEc J=e.t-value 215000 →
  p.ag9.law.phase.ga9 r*c.afs J Γ≤c.hEd E J
theorem hEg{ls:List Bin}(pk:gc8 g w t h)
  (lo:1097≤h)(hi:h≤1144)(good:hD3 p.ag9.law E)
  (s:hD7 N G C E L f ls i j)(hM:5411000≤M)
  (hh:p.ag9.law.hi=i.hi):
  hD8 g w t N C i j E p:=by
 have arY:=good.arY lo hi
 refine⟨hD6.hEe pk arY.low arY.high s hh good.1,?_⟩
 intro c J hj hd Γ hg hon e r hr hh'
 unfold Children.afs Children.ajE
 rw[if_pos hd]
 exact hD9.hEh s c hj hd (hh.ge.trans good.2.2.1) hM hr hh' pk arY
  (hD9.frame good.2.1) hg hon
theorem hDZ.aKV(u:hDZ c g w t E e)(q:hD8 g w t N C i j E p)
  {d:ℚ→ℚ}(hx:∀J∈u.nodes,c.dim J=1→ ∀r,gaV e r →
   d r*c.afs J (u.fibre J)≤c.hEd E J):
  p.ag9.law.gaW e d:=by
 intro r hr
 have hl:0≤p.ag9.law.limit r:=by
  unfold af2.limit
  exact div_nonneg (by positivity) (le_trans (by positivity) (le_max_left ..))
 have hp:0≤p.ag9.law.dHd (d r) r:=
  le_min hl (le_max_of_le_left (p.ag9.law.phase.hEa hr.2.1.le))
 apply(mul_le_mul_of_nonneg_left (u.count hr.1) hp).trans
 apply le_trans _ u.agx
 rw[mul_sum]
 apply sum_le_sum
 intro J hj
 have hn:0≤c.afs J (u.fibre J):=le_max_left ..
 rcases c.valid J (u.some hj) with ⟨hd,_⟩|⟨hd,_⟩
 · apply(mul_le_mul_of_nonneg_right (min_le_left _ _) hn).trans
   have hh:value 900000≤c.hEc J+value 215000:=by rw[u.time J hj,sub_add_cancel];exact hr.1.le
   have hh':r≤c.hEc J:=by rw[u.time J hj];exact hr.2.2
   have hx':=q.lines c J (u.some hj) hd _ (u.subset J hj) (u.afe J hj) hh r hr.2.1 hh'
   simpa only[Children.afs,Children.ajE,Children.hEd,hd,zero_ne_one,if_false,
    hDi.gxr,hD6.due] using hx'
 · apply(mul_le_mul_of_nonneg_right (min_le_right _ _) hn).trans
   rw[max_mul_of_nonneg _ _ hn]
   exact max_le (q.face c J (u.some hj) hd _ (u.subset J hj) (u.afe J hj) e r hr
    (u.time J hj)) (hx J hj hd r hr)
theorem hDZ.plain(u:hDZ c g w t E e)(q:hD8 g w t N C i j E p):
  p.ag9.law.gaW e (fun _=>0):=by
 apply u.aKV q
 intro J hj hd r hr
 exact(mul_le_mul_of_nonneg_right (p.ag9.law.phase.hEa hr.2.1.le)
  (show 0≤c.afs J (u.fibre J) by exact le_max_left ..)).trans
  (q.face c J (u.some hj) hd _ (u.subset J hj) (u.afe J hj) e r hr (u.time J hj))
end ahk.Certificate.a9e.a9c
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo a9c f8Q
open scoped Classical
variable{N:Net Ω (Fin 5)}{C G M k f e h:ℕ}{L:aeP (value M)}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{i j:Bin}{A P:Ideal R}{E:ℚ}{D:Certificate.Interval.gio E}
theorem Regular.hGa{d8m:List Bin}(pick:Ideal R→Dual.Family)(q:Regular N C i j g w Γ Δ cut)
  (s:hD7 N G C E L f d8m i j)
  (P:Ideal R)(hp:P∈hFt N C i Δ cut)
  (ht:value 900000<hE5 i N C P):
  (hFn N C i E Δ cut pick P).N ≤
   ∑A∈hGf (hGd Δ cut) (hFq N C i) P,hF8 N C i Δ cut A:=by
 have hp':0≤hGh E P:=by
  by_cases hn:P= ⊥
  · simp[hGh,hGg,hn]
  have h₀:=(q.hFr hp hn).1
  have h₁:=hEb.hF7 s.hFy.scale.aaS h₀
  have h₂:=hFU.hF7 s.hFy.scale.aaS h₀
  simp only[hGh,hGg,ite_eq_right hn]
  exact add_nonneg (mul_nonneg (by norm_num) h₁) (mul_nonneg (by norm_num) h₂)
 let U:=hGf (hGd Δ cut) (hFq N C i) P
 have h:(∑A∈U,((((fiber Δ cut A).card:ℚ)-hF9 N C i A)/scale)) ≤
   ∑A∈U,hF8 N C i Δ cut A:=sum_le_sum fun _ _=>le_max_right ..
 rw[←Finset.sum_div,sum_sub_distrib] at h
 apply max_le (sum_nonneg fun _ _=>le_max_left ..)
 apply le_trans _ h
 exact div_le_div_of_nonneg_right
  (sub_le_sub (q.hGe P ht) ((le_add_of_nonneg_left hp').trans (le_max_right ..))) Frame.gj8.le
def Regular.hE3{d8m:List Bin}(pick:Ideal R→Dual.Family)(q:Regular N C i j g w Γ Δ cut)
  (s:hD7 N G C E L f d8m i j)(hp:P∈hFt N C i Δ cut):
  hDZ q.children g w Γ E (hFn N C i E Δ cut pick P) where
 nodes:=hGf (hGd Δ cut) (hFq N C i) P
 some:=fun _ hx=>(mem_filter.mp hx).1
 fibre:=fiber Δ cut
 subset:=fun _ _ _ hz=>q.sub (hGb.mp hz).1
 afe:=fun _ _=>q.toAssignment.hGc q.sub
 time:=by
  intro J hJ
  change hE5 i N C (hFq N C i J)-value 215000=hE5 i N C P-value 215000
  rw[(mem_filter.mp hJ).2]
 count:=by
  intro ht
  apply(q.hGa pick s P hp ht).trans
  apply sum_le_sum
  intro J _
  rw[Children.afs,q.bjt]
  exact le_rfl
 agx:=le_rfl
end ahk.Certificate.a9e.Section
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.a9c
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable{M G C f h:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:f8P}{base:Scheme}
variable{J:Ideal R}{τ E r:ℚ}{g:a5j}{w:K}{t Γ:Finset K}
variable{e:Dual.Entry}{c:Children N C i j}
private theorem hHg:hEb.β≤2*hHf.β:=by
 change (bpB.b:ℚ)/88024≤2*(((276800:ℕ):ℚ)/88024)
 have h:(bpB.b:ℚ)≤343392:=by exact_mod_cast bpB.range.2
 linarith
theorem Children.hHh(he:0<E)(hj:J∈c.nodes):
  c.pay (2*E) J≤c.hEd E J:=by
 have h₁:=hHf.β_pos
 have h₂:=hEb.β_pos
 have hV:=Dual.hHe
 have hh:=c.nonneg J hj
 unfold Children.pay Children.hEd Projection.cfa hGk.cfa share Projection.cost hGk.cost
 rcases c.valid J hj with ⟨hd,h⟩|⟨hd,h⟩
 · rw[hd,if_pos rfl,if_pos rfl,if_pos rfl,if_pos rfl]
   have hz:0≤value 170000:=(Dual.val_pos (by decide)).le
   apply mul_le_mul_of_nonneg_left _ (mul_nonneg (add_nonneg hh hz) hz)
   change hHf.count J/(4*hHf.β*Dual.V*(2*E)^2) ≤
    hHf.count J/(4*hEb.β*Dual.V*E^2)
   have hn:0≤hHf.count J:=
    gdM (l:=[hHf.u]) (by simpa[hEW] using hHf.gu) h.size.le
   apply div_le_div_of_nonneg_left hn (by positivity)
   have h₃:hEb.β≤4*hHf.β:=by linarith [hHg]
   linarith only[mul_le_mul_of_nonneg_right h₃ (show 0≤Dual.V*E^2 by positivity)]
 · simp only[hd,one_ne_zero,if_false]
   apply mul_le_mul_of_nonneg_left _ hh
   change (hHf.hHi J+hHf.β*hFx J)/(4*hHf.β*Dual.V*(2*E)) ≤
    (hHf.hHi J+hEb.β*hFx J)/(4*hEb.β*Dual.V*E)
   have hs:=hHf.hFW h
   have hn:=hF5 h.size.le
   apply(div_le_div_iff₀ (by positivity) (by positivity)).mpr
   linarith only[mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHg hs)
    (show 0≤Dual.V*E by positivity),
    show 0≤hHf.β*hEb.β*hFx J*Dual.V*E by positivity]
def hDZ.old(u:hDZ c g w t E e)(he:0<E):
  Batch c g w t (2*E) e:=
 ⟨u.nodes,u.some,u.fibre,u.subset,u.afe,u.time,u.count,
  (sum_le_sum fun J hj=>Children.hHh he (u.some hj)).trans u.agx⟩
end ahk.Certificate.a9e.a9c
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Certificate.a9e.a9c
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable{M G C f h:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:f8P}{base:Scheme}
variable{J:Ideal R}{τ E r:ℚ}{g:a5j}{w:K}{t Γ:Finset K}
variable{e:Dual.Entry}{c:Children N C i j}
variable{ls:List Bin}
theorem hDZ.ak5(u:hDZ c g w t E e)(s:hD7 N G C E L f ls i j)
  (good:hD3 p.ag9.law E)(lo:1097≤h)(hi:h≤1144)
  (pk:gc8 g w t h)(hl:p.ag9.law.hi=i.hi)(hM:5411000≤M)
  (hj:J∈u.nodes)(hd:c.dim J=1)(ht:value 900000<e.t):
  hHL J p.ag9.law.phase g w (u.fibre J):=by
 have h₀:=c.valid J (u.some hj)
 rw[hd] at h₀
 have hp:hEX J:=(h₀.resolve_left (by simp)).2
 have arY:=good.arY lo hi
 have frame:=hD9.frame good.2.1
 have he:i.hi≤8420:=hl.ge.trans good.2.2.1
 have hz:=u.time J hj
 obtain⟨hH,hn⟩:=hD9.sizes s c (u.some hj) hd hp he frame.slope ht hz
 have ga9:=hD9.hFM s c (u.some hj) hd hp he hM ht hz pk arY frame (u.subset J hj) (u.afe J hj)
 refine⟨hp.prime,hp.size,hp.dGM,hH,hn,u.afe J hj,⟨t,h,pk,arY,u.subset J hj⟩,frame.bound,?_⟩
 apply ga9.1.mono
 rw[show Dual.val 101000000=101/100 by norm_num[Dual.val,rat,Dual.unit]]
 exact hHO frame.slope ht
structure hHN(u:hDZ c g w t E e) (p:f8P):Prop where
 service:hD8 g w t N C i j E p
 frame:hD9.Frame p.ag9.law.phase E
 ak5:∀J∈u.nodes,c.dim J=1→value 900000<e.t →
  hHL J p.ag9.law.phase g w (u.fibre J)
 positive:0<e.G
 abu:e.G/2≤e.H
theorem hDZ.screen(u:hDZ c g w t E e)(pk:gc8 g w t h)
  (lo:1097≤h)(hi:h≤1144)(good:hD3 p.ag9.law E)
  (s:hD7 N G C E L f ls i j)(hM:5411000≤M)
  (hl:p.ag9.law.hi=i.hi)(hg:0<e.G)(hh:e.G/2≤e.H):
  hHN u p:=
 ⟨hEg pk lo hi good s hM hl,hD9.frame good.2.1,
  fun _ hj hd ht=>u.ak5 s good lo hi pk hl hM hj hd ht,hg,hh⟩
variable{u:hDZ c g w t E e}
theorem hHN.proj(a:hHN u p):
  hHM (u.old a.frame.positive) p hD6.B:=by
 intro d hd read cap hc
 refine u.aKV a.service (d:=fun r=>p.ag9.law.phase.direct r (value 101000000*d r) cap) ?_
 intro J hj hd' r hr
 have π:=a.ak5 J hj hd' hr.1
 have hx:0<e.H:=(div_pos a.positive (by norm_num:(0:ℚ)<2)).trans_le a.abu
 have hu:hEk.Card.hEj (hF6 J π.size.le (u.fibre J).card)
   hD6.B p.ag9.law.phase (value 101000000*d r) cap:=by
  intro x hn hq hb
  exact read J hj hd' r hr π x hn hq ((mul_le_mul_of_nonneg_left
   (mul_le_mul_of_nonneg_left hc (by norm_num:(0:ℚ)≤8)) hn).trans hb)
 have hq:=hD9.hEo hu a.frame hr
  (mul_pos (Dual.val_pos (by decide)) (hd r hr)) (hx.trans_le hc)
 unfold hD9.Card.q at hq
 unfold Children.afs Children.ajE Children.hEd
 rw[hd',if_pos rfl,u.time J hj]
 change _≤(e.t-value 215000)*((hFY J+hD6.B*hFx J)/hD9.norm E)
 rw[←mul_div_assoc]
 exact hq
theorem hHN.span(a:hHN u p)
  (d:ℚ→ℚ)(hd:∀r,hEQ.gaV e r→0<d r)
  (read:∀J∈u.nodes,c.dim J=1→ ∀r,hEQ.gaV e r →
   ∀π:hHL J p.ag9.law.phase g w (u.fibre J),
    (hF6 J π.size.le (u.fibre J).card).Span p.ag9.law.phase (value 101000000*d r)):
  hEQ.gaY p.ag9.law e d:=by
 apply a.proj d hd
 intro J hj h r hr π
 exact hEk.hHP (read J hj h r hr π) (mul_pos (Dual.val_pos (by decide)) (hd r hr)) hD6.hEi.le
end ahk.Certificate.a9e.a9c
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable[iρ:bpB]
namespace ahk.Geo
open Module Submodule baw baw.baA abk.Geometry ahk.Dual
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
open Finset (univ sum_const card_univ)
local instance:Infinite (Generic 2):=Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable{J:Ideal R}
theorem hEX.hE8(hj:hEX J):
  deg (J.map (dIt slots Ω)) hFA=hFx J:=by
 have hd:=hE9 slots hj.prime (hFg hj.dGM)
 rw[hj.size,Fintype.card_fin] at hd
 rw[deg,show dim (J.map (dIt slots Ω))=0 by omega,List.replicate_zero]
 exact(hFi hj.prime hj.dGM (l:=[]) (by simp[hEW]) hj.size.le).symm
theorem hEY.hFv{N:Net Ω (Fin 5)}{G C M:ℕ}{tab:aeP (val M)}
  {E z r:ℚ}{axis:Bool}{P J:Ideal R}(ss:hEY N G C E tab)
  (hp:Parent P axis)(hj:hEX J)(h₀:0≤r)(ht:z+r≤age N C P)
  (hu:age N C J≤z)(he:P≤J):
  hFx J*r≤akY axis E*a7k P:=by
 let π:=dIt slots Ω
 have hP:=hEZ.prime hp
 have hdim:dim (P.map π)=0+1:=hEZ.dim_eq hp
 have hp':=hEZ.center hp
 have hJ:=hFc slots hj.prime (hFg hj.dGM)
 have hd:=hE9 slots hj.prime (hFg hj.dGM)
 rw[hj.size,Fintype.card_fin] at hd
 have hc:dim (J.map π)=0:=by unfold π;omega
 have ht':z+r≤height N π (baw.avW.factor C) (P.map π):=by
  change z+r≤height N hEZ.π _ (hEZ.image P)
  rw[height,hp'];exact ht
 have hu':height N π (baw.avW.factor C) (J.map π)≤z:=by
  rw[height,show(J.map π).comap π=J from hJ.2];exact hu
 have q:=ss.weights
 have hx:=q.two (restricted slots Ω) hJ.1 (by rw[hJ.2];exact hj.asH)
  (by rw[hJ.2,hj.size];decide) (r:=2) (n:=3) (by rw[hJ.2,hj.size];exact congrArg (·+2) hc) rfl
 rw[hJ.2,hj.size,show 3-2=1 by decide,pow_one] at hx
 obtain⟨Q,hQ⟩:=hx
 have hr:=hQ (P.map π) hP (Ideal.map_mono he)
  (by change dim ((hEZ.image P).comap hEZ.π)=_;rw[hp',hp.size,hdim]) (by omega)
 change ∀a,hES ((hEZ.image P).comap hEZ.π) N.w
  (dim (P.map π)+2) a→(a:ℚ)≤Q.T.mass (dim (P.map π)) (P.map π) at hr
 rw[hp',hdim] at hr
 have hm:=hr _ (q.floor hp)
 have hG:(0:ℚ)<G:=ss.scale.ratio.symm ▸ mul_pos ss.scale.aaS (Nat.cast_pos.mpr ss.scale.pos)
 have hC:=q.pos
 have h:=ss.base.hE4.single (U:=univ (α:=Unit)) (L:=fun _=>J.map π) (q:=fun _=>hFx J)
  (m:=C*C*G) (E:=hFA) (n:=3) (hFj ..) (hFj ..)
  hP hdim (by push_cast;positivity) (hEU.hFh ss.scale axis).le h₀ ht'
  (fun _ _ _ _ _=>Subsingleton.elim ..) (fun _ _=>hc) (fun _ _=>⟨Q,hm⟩)
  (fun _ _=>hu') (fun _ _=>hj.hE8.symm)
 have h':=hFC hp
 rw[deg,show dim (P.map (dIt slots Ω))=0+1 from hdim] at h'
 apply hE7 ss.scale
 simpa only[sum_const,card_univ,Fintype.card_unit,one_smul,List.replicate_zero] using
  h.trans_eq (congrArg (fun x:ℚ=>x*((C*C*G:ℕ):ℚ)) h')
end ahk.Geo
namespace ahk.Certificate.a9e.a9c
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable{M G C f h:ℕ}{N:Net Ω (Fin 5)}{L:aeP (value M)}
variable{laneNo:ℕ}{i j:Bin}{p:f8P}{base:Scheme}
variable{J:Ideal R}{τ E r:ℚ}{g:a5j}{w:K}{t Γ:Finset K}
variable{e:Dual.Entry}{c:Children N C i j}
open ahk.Certificate.a9e.Section
def hDZ.hFf(u:hDZ c g w t E e)(v:Dual.Family):
  hDZ c g w t E (hEJ e v):=
 ⟨u.nodes,u.some,u.fibre,u.subset,u.afe,u.time,u.count,u.agx⟩
theorem hDZ.hE6{P:Ideal R}{axis:Bool}
  (u:hDZ c g w t E e)(s:hEY N G C E L)
  (hp:Parent P axis)(hg:akY axis E*a7k P=e.G)
  (h:∀J∈u.nodes,P≤J)
  (ha:∀r,hEQ.gaV e r→value 215000+r≤age N C P):
  hEP (u.old s.scale.aaS):=by
 intro J hj hd r hr
 have hJ:=c.valid J (u.some hj)
 rw[hd] at hJ
 have hs:hEX J:=(hJ.resolve_left (by simp)).2
 have hu:=(c.d5e J (u.some hj)).1
 rw[hd] at hu
 exact(s.hFv hp hs hr.2.1.le (ha r hr) hu (h J hj)).trans_eq hg
end ahk.Certificate.a9e.a9c
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo a9c f8Q
open scoped Classical
variable{N:Net Ω (Fin 5)}{C G M k f e h:ℕ}{L:aeP (value M)}
variable{g:a5j}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{i j:Bin}{A P:Ideal R}{E:ℚ}{D:Certificate.Interval.gio E}
theorem Regular.hFz{d8m:List Bin}(pick:Ideal R→Dual.Family)
  (q:Regular N C i j g w Γ Δ cut)(s:hD7 N G C E L f d8m i j)
  (hp:P∈hFt N C i Δ cut)(v:Dual.Family):
  ∀J∈((q.hE3 pick s hp).hFf v).nodes,P≤J:=by
 intro J hj
 exact((mem_filter.mp hj).2:hFq N C i J=P) ▸ (hFo N C i J).cover
theorem Regular.hE6{d8m:List Bin}(pick:Ideal R→Dual.Family)
  (q:Regular N C i j g w Γ Δ cut)(s:hD7 N G C E L f d8m i j)
  (hp:P∈hFt N C i Δ cut)(hn:P≠ ⊥)(v:Dual.Family):
  hEP (((q.hE3 pick s hp).hFf v).old s.hFy.scale.aaS):=by
 apply hDZ.hE6 _ s.hFy (q.hFr hp hn).1 _ (q.hFz pick s hp v)
 · intro r hr
   have hlo:value 215000<hE5 i N C P:=
    (show value 215000<value 900000 by norm_num[value,rat]).trans hr.1
   have ht:r≤hE5 i N C P-value 215000:=hr.2.2
   rw[hE5,if_neg hn] at hlo ht
   rcases lt_max_iff.mp hlo with h|h
   · exact(lt_irrefl _ h).elim
   rw[max_eq_right h.le] at ht
   linarith only[ht]
 · simp[hEJ,hFn,hn]
end ahk.Certificate.a9e.Section
end
end
