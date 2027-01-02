import ProximityPrize.SubmissionBinaryLower.AbOctRank81
import ProximityPrize.SubmissionBinaryLower.AbOctCore81
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial NQ ubl ubi lY lY.kA
open ueP Hv VE uef sY
open BE (ueT)
open lY.pX uee Fl uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" => Polynomial.X
variable {D:kA}
attribute [local irreducible] jF
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K}{q:ℕ}(f:ubr S q)
noncomputable section
namespace TD
variable {f}{s:f.TD}
namespace adR
open ucb
variable {r:f.abH}{F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]{i:K →+* F}
variable {g:s.adR}{p:age (s:=s) r}
open oct81
namespace Batch
variable (b:Batch g p i){z:K}
theorem octDue81{z:K}(hz:z∈b.W)(x:F):
 let y:=b.row z hz
 let R:=pt (b.A z) (b.β z) (C (z^q))
 let n:=v4 i x g.t+(v4 i x y.E+2)/4
 GF i x (R ⬝ᵥ aTn (aUV g p)) n/\GF i x (R ⬝ᵥ mid8 (aUV g p)) n/\GF i x (R ⬝ᵥ aTb (aUV g p)) n:=by
 intro y R n
 have t:=(b.row z hz).fu3 i x
 rw[<-b.ae hz,<-b.βe hz] at t
 refine ⟨?_,?_,?_⟩
 ·convert t using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,aTn,aUV,age.dd,age.FF,age.BB,part,adR.hz,-map_pow]
  ring
 ·have h:=((PY i x (C (z^q))).mul t)
  rw[zero_add] at h
  convert h using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,mid8,aUV,age.dd,age.FF,age.BB,part,adR.hz,-map_pow]
  ring
 ·have h:=((PY i x (C (z^q)^2)).mul t)
  rw[zero_add] at h
  convert h using 1
  simp[R,pt,dotProduct,Fin.sum_univ_succ,aTb,aUV,age.dd,age.FF,age.BB,part,adR.hz,-map_pow]
  ring
theorem octLow8(hz:z∈b.W)(x:F)(ht:0<v4 i x b.T)
 {R:Eight}(idx:Fin 8)(atidx:R idx=pt (b.A z) (b.β z) (C (z^q)))
 (e:Fin 8→ℤ)
 (rows:∀a,∃w,∃hw:w∈b.W,R a=pt (b.A w) (b.β w) (C (w^q)) /\
   e a=(v4 i x (b.row w hw).E-3*v4 i x (loc (DF.ueZ (b.row z hz).D)))/4)
 (sel:e idx=(v4 i x (b.row z hz).E-3*v4 i x (loc (DF.ueZ (b.row z hz).D)))/4)
 (dn:R.det≠0)(small:¬(b.row z hz).cwr i x):
 let y:=b.row z hz
 24*v4 i x y.J+32*v4 i x y.Δ+160*v4 i x (loc (DF.ueZ y.D))+16*(∑a,e a)<=
 16*v4 i x R.det+32*v4 i x b.B+64*v4 i x r.l+128*e idx+16*v4 i x (loc (off y.σ)):=by
 intro y
 let u:=v4 i x (loc (DF.ueZ y.D))
 let n:=max u ((2*v4 i x y.Δ+9*u-v4 i x b.B+3)/4)
 have cn:u<=n:=le_max_left ..
 have cu:0<=u:=FM ..
 have rem (w:K)(hw:w∈b.W):
   let r₀:=(v4 i x (b.row w hw).E-3*u)/4
   n+r₀<=v4 i x (b.A w)/\u+r₀<=v4 i x (b.β w):=by
  have top (d u L E B A t:ℤ)(hu:u<=1)(ll:0<=L)
     (pa:2*d+6*u+L+E<=4*A+B)(va:(E+2)/4<=A)(vt:(E+2)/4<=t):
     max u ((2*d+9*u-B+3)/4)+(E-3*u)/4<=A/\u+(E-3*u)/4<=t:=by
    omega
  have ha:=((b.row w hw).uwi i x).1 (b.row w hw).an
  have hb:=((b.row w hw).uwi i x).2 (b.row w hw).bn
  rw[<-b.ae hw] at ha
  rw[<-b.βe hw] at hb
  have hu:u<=1:=by
   by_cases pos:0<u
   ·exact(DF.ukH i x pos).2.le
   exact(not_lt.mp pos).trans (by decide)
  exact top _ _ _ _ _ _ _ hu (FM i x r.l) (b.cpi hz hw x ht).1 ha hb
 let U:=v4 i x (b.A z)
 let V:=v4 i x (b.β z)
 let δ:=min (U-n) (V-u)
 let extra:=fun a=>if a=idx then δ else e a
 have billpt (a:K)(r₀:ℤ)(ru:n+r₀<=v4 i x (b.A a))(rt:u+r₀<=v4 i x (b.β a))(k:Fin 8):
     GF i x (pt (b.A a) (b.β a) (C (a^q)) k) ((if k.val<4 then n else u)+r₀):=by
  exact(VP x (C (a^q)) (a4 i x (b.A a)) (a4 i x (b.β a)) k).weaken
    (by by_cases z:k.val<4
        ·rw[if_pos z,if_pos z];exact ru
        rw[if_neg z,if_neg z];exact rt)
 have col:∀j k,GF i x (R j k) ((if k.val<4 then n else u)+extra j):=by
  intro j k
  unfold extra
  by_cases hj:j=idx
  ·rw[if_pos hj,hj,atidx]
   exact billpt z δ (by change n+min (U-n) (V-u)<=U;clear*-n U V u;omega)
     (by change u+min (U-n) (V-u)<=V;clear*-n U V u;omega) k
  obtain⟨w,hw,hj',ee⟩:=rows j
  have hm:=rem w hw
  rw[if_neg hj,hj',ee]
  exact billpt w _ hm.1 hm.2 k
 have OZ:=coX R x n u extra col dn
 have eq (d:ℤ)(E:Fin 8→ℤ)(k:Fin 8):
     (∑j,if j=k then d else E j)=(∑j,E j)+(d-E k):=by
  have tmp:(fun j=>if j=k then d else E j)=fun j=>E j+(if j=k then d-E k else 0):=by
   funext j
   by_cases ne:j=k
   ·rw[ne,if_pos rfl,if_pos rfl];omega
   rw[if_neg ne,if_neg ne,add_zero]
  rw[show (∑j,if j=k then d else E j)=(∑j,(E j+(if j=k then d-E k else 0))) from congrArg (Finset.sum Finset.univ) tmp,Finset.sum_add_distrib]
  simp only[Finset.sum_ite_eq',Finset.mem_univ,if_true]
 unfold extra at OZ
 rw[eq] at OZ
 have av:u<=v4 i x (f.a z):=by
  by_cases hit:0<u
  ·rw[y.a]
   exact(DF.ukH i x hit).2.le.trans (y.w.u9E i x hit).1
  exact(not_lt.mp hit).trans (FM ..)
 have beta71:v4 i x y.E+u-1<=4*V:=by
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,ah5.E,ah5.β,<-y.w.js,y.c.jj,<-pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[<-bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[Qg i x y.bn] at vb
  unfold V
  rw[b.βe hz]
  change _<=4*v4 i x y.β
  omega
 have lI (gen:(u=0/\(v4 i x y.E%4=2\/v4 i x y.E%4=3))\/(u=1/\(v4 i x y.E%4=1\/v4 i x y.E%4=2))):
    4*n+4*(u+1)+∑j,e j<=v4 i x R.det:=by
  have col' (j k:Fin 8):GF i x (R j k) ((if k.val<4 then n else u+1)+e j):=by
   obtain⟨w,hw,row,eq⟩:=rows j
   have ax:=rem w hw
   have bt:=((b.row w hw).uwi i x).2 (b.row w hw).bn
   rw[<-b.βe hw] at bt
   have cc:=b.cMW hz hw x ht
   change v4 i x y.E%4=_ at cc
   have bw:v4 i x (b.row w hw).E+u-1<=4*v4 i x (b.β w):=by
    let yw:=b.row w hw
    have bp:yw.β^4=(f.a w*yw.E).derivative:=by
     rw[yw.a,ah5.E,ah5.β,<-yw.w.js,yw.c.jj,<-pow_mul]
    have vb0:=((a4 i x (f.a w)).mul (a4 i x yw.E)).deriv
    rw[<-bp] at vb0
    have vb:=vb0 (pow_ne_zero _ yw.bn)
    rw[Qg i x yw.bn] at vb
    have sa:=b.sameA z hz w hw x ht
    have avw:u<=v4 i x (f.a w):=sa ▸ av
    rw[b.βe hw];change v4 i x yw.E+u-1<=4*v4 i x yw.β;omega
   rw[row]
   apply(VP x _ (a4 i x (b.A w)) (a4 i x (b.β w)) k).weaken
   change e j=(v4 i x (b.row w hw).E-3*u)/4 at eq
   clear*-ax eq gen bt bw cc
   split_ifs<;>omega
  exact coX R x n (u+1) e col' dn
 have zl:0<u->v4 i x r.l=0:=by
  intro pos
  have t:=DF.bxM i x pos
  rwa[<-y.lh] at t
 have off0:=FM i x (loc (off y.σ))
 have a1I:=b.i7Z hz x ht
 have finish (j d B L m r A t D S f₀ off:ℤ)(info:a9J.Info j d B L m r)
     (sm:j<=1+m)(edge3:0<r->m=3->j=4->d<=0)(no5:0<r->m≠5)(zl:0<r->L=0)(ps:2*d+6*r+L+m<=4*A+B)(ft:m+r-1<=4*t)
     (req:f₀=(m-3*r)/4)(on:0<=off)(a1I:m=1->L=0->B<=2->j=2->1<=off):
    let n:=max r ((2*d+9*r-B+3)/4)
    ((r=0/\(m%4=2\/m%4=3))\/(r=1/\(m%4=1\/m%4=2))->4*n+4*(r+1)+S<=D) ->
    n+(m-3*r)/4<=A/\r+(m-3*r)/4<=t ->
    4*n+4*r+(S+(min (A-n) (t-r)-f₀))<=D ->
    24*j+32*d+160*r+16*S<=16*D+32*B+64*L+128*f₀+16*off:=by
   intro n lI rp pd
   have m3:=info.high
   have p:=a9J.low881 (D:=D-S+f₀) info sm edge3 no5 zl n A t (le_max_left ..) (by unfold n;omega)
     (by omega) ps (by omega) (by omega) off on a1I
     (by intro gg;have:=lI gg;omega) (by omega)
   omega
 exact finish _ _ _ _ _ _ U V _ _ _ _ (b.dG8 hz x ht) (le_of_not_gt fun h=>small (.inl h))
   (fun a b c=>le_of_not_gt fun d=>small (.inr ⟨a,b,c,d⟩)) (y.esw i x) zl
   (b.cpi hz hz x ht).1 beta71 sel off0 a1I lI (rem z hz) OZ
theorem octHigh8(hz:z∈b.W)(x:F)(ht:0<v4 i x b.T)
 {R:Eight}(idx:Fin 8)(atidx:R idx=pt (b.A z) (b.β z) (C (z^q)))
 (e:Fin 8→ℤ)
 (rows:∀a,∃w,∃hw:w∈b.W,R a=pt (b.A w) (b.β w) (C (w^q)) /\
   e a=(v4 i x (b.row w hw).E-3*v4 i x (loc (DF.ueZ (b.row z hz).D)))/4)
 (sel:e idx=(v4 i x (b.row z hz).E-3*v4 i x (loc (DF.ueZ (b.row z hz).D)))/4)
 (dn:R.det≠0)(hi:(b.row z hz).cwr i x):
 let y:=b.row z hz
 24*v4 i x y.J+32*v4 i x y.Δ+160*v4 i x (loc (DF.ueZ y.D))+16*(∑a,e a)<=
 16*v4 i x R.det+32*v4 i x b.B+64*v4 i x r.l+128*e idx+16*v4 i x (loc (off y.σ)):=by
 intro y
 let u:=v4 i x (loc (DF.ueZ y.D))
 let b₀:=(v4 i x y.E+2)/4
 let δ:=u-b₀
 have u0:0<=u:=FM ..
 have u1:u<=1:=by
  by_cases pos:0<u
  ·exact(DF.ukH i x pos).2.le
  omega
 obtain⟨j,nj,lo⟩:=b.fuP hz x
 let c:=aUV g p
 let m:=v4 i x (c j)
 let h:=max 0 (v4 i x g.t-m)
 have f0:GF i x (p.FF z) m:=by
  exact(lo 2).add (((PY i x (C (z^q))).mul (lo 3)).weaken (by change m<=0+m;omega))
 have d0:GF i x (p.dd g z) m:=by
  rw[show p.dd g z=c 0+C (z^q)*c 1 by
   simp[c,aUV,age.dd,adR.hz,age.BB,part];ring]
  exact(lo 0).add (((PY i x (C (z^q))).mul (lo 1)).weaken (by change m<=0+m;omega))
 have zl:0<u->v4 i x r.l=0:=by
  intro pos
  have t:=DF.bxM i x pos
  rwa[<-y.lh] at t
 obtain⟨extra,ex⟩:∃a:ℤ,a=if (u=0/\(v4 i x y.E%4=2\/v4 i x y.E%4=3))\/(u=1/\v4 i x y.E%4=2) then 1 else 0:=⟨_,rfl⟩
 let adj:Fin 8→ℤ:=fun a=>(if a=idx then δ+e idx+extra else 0)-(e a+extra)
 have eq:(∑a,adj a)=δ+e idx-(∑a,e a)-7*extra:=by
  simp only[adj,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
   Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring
 have costs (a:Fin 8) :
     (∀k,GF i x (R a k) (u-adj a)) /\
     GF i x (R a ⬝ᵥ aTn c) (v4 i x g.t+u-adj a) /\
     GF i x (R a ⬝ᵥ mid8 c) (v4 i x g.t+u-adj a) /\
     GF i x (R a ⬝ᵥ aTb c) (v4 i x g.t+u-adj a):=by
  have row (w:K)(hw:w∈b.W)(rw₀:R a=pt (b.A w) (b.β w) (C (w^q)))
      (pay:u-adj a<=(v4 i x (b.row w hw).E+2)/4) :
      (∀k,GF i x (R a k) (u-adj a)) /\
      GF i x (R a ⬝ᵥ aTn c) (v4 i x g.t+u-adj a) /\
      GF i x (R a ⬝ᵥ mid8 c) (v4 i x g.t+u-adj a) /\
      GF i x (R a ⬝ᵥ aTb c) (v4 i x g.t+u-adj a):=by
   rw[rw₀]
   have GO:=b.octDue81 hw x
   have tt:v4 i x g.t+u-adj a<=v4 i x g.t+(v4 i x (b.row w hw).E+2)/4:=by
    rw[add_sub_assoc]
    exact add_le_add le_rfl pay
   refine⟨?_,GO.1.weaken tt,GO.2.1.weaken tt,GO.2.2.weaken tt⟩
   intro k
   rw[b.ae hw,b.βe hw]
   have t:=(b.row w hw).uwi i x
   exact(VP x (C (w^q)) t.1 t.2 k).weaken (by split<;>exact pay)
  by_cases aa:a=idx
  ·apply row z hz (aa.symm ▸ atidx)
   rw[aa]
   change u-((if idx=idx then u-b₀+e idx+extra else 0)-(e idx+extra))<=b₀
   rw[if_pos rfl]
   exact(show ∀ p q c d:ℤ,p-(p-q+c+d-(c+d))<=q from by intros;omega) _ _ _ _
  obtain⟨w,hw,k,ee⟩:=rows a
  apply row w hw k
  change e a=(v4 i x (b.row w hw).E-3*u)/4 at ee
  unfold adj
  rw[if_neg aa,ee]
  have cc:=b.cMW hz hw x ht
  change v4 i x y.E%4=_ at cc
  clear*-u1 cc ex
  rw[ex]
  split_ifs<;>omega
 have entry:∀a k,GF i x (R a k) (u-adj a):=fun a=>(costs a).1
 have hn:0<=h:=le_max_left ..
 have a2o:3*h+8*u+b₀-u+7*extra<=v4 i x R.det-(∑a,e a)+e idx:=by
  by_cases h0:h=0
  ·have col:∀a k,GF i x (R a k) ((if k.val<4 then u else u)+(-adj a)):=by
    intro a k;exact(entry a k).weaken (by split_ifs<;>omega)
   have p0:=coX R x u u (fun a=> -adj a) col dn
   rw[Finset.sum_neg_distrib,eq] at p0
   clear*-p0 h0
   unfold δ at p0
   omega
  have hm:h+u+m=v4 i x g.t+u:=by unfold h at *;omega
  have ok:∀a,GF i x (R a ⬝ᵥ aTn c) (h+u+m-adj a) /\
    GF i x (R a ⬝ᵥ mid8 c) (h+u+m-adj a) /\
    GF i x (R a ⬝ᵥ aTb c) (h+u+m-adj a):=by
   rw[hm];exact fun a=>(costs a).2
  have p0:=hNW (i:=i) (m:=m) (h:=h+u) (y:=u) adj x R dn c j nj rfl ok entry
  rw[eq] at p0
  clear*-p0
  unfold δ at p0
  omega
 suffices main:4*v4 i x y.Δ+2*v4 i x y.J+(if h=0 then 2 else 3)*u<=
     4*h+v4 i x b.B+3*v4 i x r.l+2*v4 i x y.E by
  have on:=FM i x (loc (off y.σ))
  have ep:0<=extra:=by rw[ex];split<;>decide
  have pay:=a9J.high881 (D:=v4 i x R.det-(∑a,e a)+e idx)
    (b.dG8 hz x ht) hi (y.esw i x) zl h hn (le_trans (le_add_of_nonneg_right (show 0<=7*extra by omega)) a2o)
    (by intro gg;have he1:extra=1:=(by rw[ex,if_pos gg]);simpa[he1,b₀,u,y] using a2o) main
  unfold y at *
  omega
 have bv:=b.uig z hz x ht
 by_cases h0:h=0
 ·rw[if_pos h0]
  have a:=y.eB2 i x (.inl hi) f0 d0
  unfold h m c u y at *
  clear*-bv a
  omega
 rw[if_neg h0]
 have a:=y.bdT i x hi f0 d0 (show u<=h by omega)
 unfold h m c u y at *
 clear*-bv a
 omega
theorem octPoint8(hz:z∈b.W){R:Eight}
 (idx:Fin 8)(k:R idx=pt (b.A z) (b.β z) (C (z^q)))(dn:R.det≠0)(x:F)
 (u:Fin 8→ℤ)
 (inside:0<v4 i x b.T->
    (∀a,∃w,∃hw:w∈b.W,R a=pt (b.A w) (b.β w) (C (w^q)) /\
     u a=(v4 i x (b.row w hw).E-3*v4 i x (loc (DF.ueZ (b.row z hz).D)))/4) /\
    u idx=(v4 i x (b.row z hz).E-3*v4 i x (loc (DF.ueZ (b.row z hz).D)))/4)
 (outside:v4 i x b.T=0->(∑j,u j)<=v4 i x R.det/\
    min (v4 i x (b.A z)) (v4 i x (b.β z))<=u idx):
 let y:=b.row z hz
 24*v4 i x y.J+32*v4 i x y.Δ+160*v4 i x (loc (DF.ueZ y.D))+16*(∑j,u j)<=
 16*v4 i x R.det+32*v4 i x b.B+64*v4 i x r.l+64*v4 i x (p.BB z)+128*u idx+16*v4 i x (loc (off y.σ)):=by
 intro y
 have e:=FM i x y.E
 have wb:=FM i x (p.BB z)
 have a:=FM i x R.det
 have t:=FM i x b.T
 have l:=FM i x r.l
 have B:=FM i x b.B
 have tr:=FM i x (loc (DF.ueZ y.D))
 by_cases h:0<v4 i x b.T
 ·obtain⟨rows,sel⟩:=inside h
  by_cases small:¬y.cwr i x
  ·have pay:=b.octLow8 hz x h idx k u rows sel dn small
   unfold y at *
   omega
  have pay:=b.octHigh8 hz x h idx k u rows sel dn (not_not.mp small)
  unfold y at *
  omega
 have t0:v4 i x b.T=0:=by omega
 have off0:=FM i x (loc (off y.σ))
 obtain⟨nm,nt,tr0,_⟩:=b.u7I hz x t0
 have n:=p.fn g _ b.hy
 have m:=p.fn g _ (b.sub hz)
 obtain⟨nh3,row⟩:=outside t0
 rw[b.ae hz,b.βe hz] at row
 have h1:=y.octCY81 i x nt nm m row
 have dv:p.FF z∣p.FF b.y*p.BB z:=⟨_,(p.pair g _ _).symm⟩
 have h2:=agM i x (mul_ne_zero n y.bb) dv
 rw[Kh i x n y.bb] at h2
 rw[b.sp,Kh i x (mul_ne_zero aat g.tn) n,Kh i x aat g.tn] at t0
 have h3:=FM i x (p.FF b.y)
 unfold y at *
 omega
theorem octLow7(hz:z∈b.W)(x:F)(ht:0<v4 i x b.T)
 {R:Eight}(idx:Fin 8)(ii:idx≠7)(atidx:R idx=pt (b.A z) (b.β z) (C (z^q)))
 (e:Fin 8→ℤ)(e7:e 7=0)
 (rows:∀a,a≠7->∃w,∃hw:w∈b.W,R a=pt (b.A w) (b.β w) (C (w^q)) /\
   e a=(v4 i x (b.row w hw).E-3*v4 i x (loc (DF.ueZ (b.row z hz).D)))/4)
 (sel:e idx=(v4 i x (b.row z hz).E-3*v4 i x (loc (DF.ueZ (b.row z hz).D)))/4)
 (dn:R.det≠0)(small:¬(b.row z hz).cwr i x):
 let y:=b.row z hz
 16*v4 i x y.J+24*v4 i x y.Δ+160*v4 i x (loc (DF.ueZ y.D))+16*(∑a,e a)<=
 16*v4 i x R.det+24*v4 i x b.B+44*v4 i x r.l+4*v4 i x y.E+112*e idx+8*v4 i x (loc (off y.σ)):=by
 intro y
 let u:=v4 i x (loc (DF.ueZ y.D))
 let n:=max u ((2*v4 i x y.Δ+9*u-v4 i x b.B+3)/4)
 have cn:u<=n:=le_max_left ..
 have cu:0<=u:=FM ..
 have rem (w:K)(hw:w∈b.W):
   let r₀:=(v4 i x (b.row w hw).E-3*u)/4
   n+r₀<=v4 i x (b.A w)/\u+r₀<=v4 i x (b.β w):=by
  have top (d u L E B A t:ℤ)(hu:u<=1)(ll:0<=L)
     (pa:2*d+6*u+L+E<=4*A+B)(va:(E+2)/4<=A)(vt:(E+2)/4<=t):
     max u ((2*d+9*u-B+3)/4)+(E-3*u)/4<=A/\u+(E-3*u)/4<=t:=by
    omega
  have ha:=((b.row w hw).uwi i x).1 (b.row w hw).an
  have hb:=((b.row w hw).uwi i x).2 (b.row w hw).bn
  rw[<-b.ae hw] at ha
  rw[<-b.βe hw] at hb
  have hu:u<=1:=by
   by_cases pos:0<u
   ·exact(DF.ukH i x pos).2.le
   exact(not_lt.mp pos).trans (by decide)
  exact top _ _ _ _ _ _ _ hu (FM i x r.l) (b.cpi hz hw x ht).1 ha hb
 let U:=v4 i x (b.A z)
 let V:=v4 i x (b.β z)
 let δ:=min (U-n) (V-u)
 let extra:=fun a=>if a=idx then δ else e a
 have billpt (a:K)(r₀:ℤ)(ru:n+r₀<=v4 i x (b.A a))(rt:u+r₀<=v4 i x (b.β a))(k:Fin 8):
     GF i x (pt (b.A a) (b.β a) (C (a^q)) k) ((if k.val<4 then n else u)+r₀):=by
  exact(VP x (C (a^q)) (a4 i x (b.A a)) (a4 i x (b.β a)) k).weaken
    (by by_cases z:k.val<4
        ·rw[if_pos z,if_pos z];exact ru
        rw[if_neg z,if_neg z];exact rt)
 have col:∀j k,GF i x (R j k) ((if k.val<4 then n else u)+(extra j-(if j=7 then n else 0))):=by
  intro j k
  by_cases j7:j=7
  ·rw[j7,if_pos rfl];unfold extra;rw[if_neg (Ne.symm ii),e7];apply (PY i x _).weaken;split<;>omega
  rw[if_neg j7,sub_zero]
  unfold extra
  by_cases hj:j=idx
  ·rw[if_pos hj,hj,atidx]
   exact billpt z δ (by change n+min (U-n) (V-u)<=U;clear*-n U V u;omega)
     (by change u+min (U-n) (V-u)<=V;clear*-n U V u;omega) k
  obtain⟨w,hw,hj',ee⟩:=rows j j7
  have hm:=rem w hw
  rw[if_neg hj,hj',ee]
  exact billpt w _ hm.1 hm.2 k
 have OZ:=coX R x n u (fun j=>extra j-(if j=7 then n else 0)) col dn
 have eq (d:ℤ)(E:Fin 8→ℤ)(k:Fin 8):
     (∑j,if j=k then d else E j)=(∑j,E j)+(d-E k):=by
  have tmp:(fun j=>if j=k then d else E j)=fun j=>E j+(if j=k then d-E k else 0):=by
   funext j
   by_cases ne:j=k
   ·rw[ne,if_pos rfl,if_pos rfl];omega
   rw[if_neg ne,if_neg ne,add_zero]
  rw[show (∑j,if j=k then d else E j)=(∑j,(E j+(if j=k then d-E k else 0))) from congrArg (Finset.sum Finset.univ) tmp,Finset.sum_add_distrib]
  simp only[Finset.sum_ite_eq',Finset.mem_univ,if_true]
 unfold extra at OZ
 rw[Finset.sum_sub_distrib,eq] at OZ
 simp only[Finset.sum_ite_eq',Finset.mem_univ,if_true] at OZ
 have av:u<=v4 i x (f.a z):=by
  by_cases hit:0<u
  ·rw[y.a]
   exact(DF.ukH i x hit).2.le.trans (y.w.u9E i x hit).1
  exact(not_lt.mp hit).trans (FM ..)
 have beta71:v4 i x y.E+u-1<=4*V:=by
  have bp:y.β^4=(f.a z*y.E).derivative:=by
   rw[y.a,ah5.E,ah5.β,<-y.w.js,y.c.jj,<-pow_mul]
  have vb0:=((a4 i x (f.a z)).mul (a4 i x y.E)).deriv
  rw[<-bp] at vb0
  have vb:=vb0 (pow_ne_zero _ y.bn)
  rw[Qg i x y.bn] at vb
  unfold V
  rw[b.βe hz]
  change _<=4*v4 i x y.β
  omega
 have lI (gen:(u=0/\(v4 i x y.E%4=2\/v4 i x y.E%4=3))\/(u=1/\(v4 i x y.E%4=1\/v4 i x y.E%4=2))):
    3*n+4*(u+1)-1+∑j,e j<=v4 i x R.det:=by
  have col' (j k:Fin 8):GF i x (R j k) ((if k.val<4 then n else u+1)+(e j-(if j=7 then n+1 else 0))):=by
   by_cases j7:j=7
   ·rw[j7,if_pos rfl,e7];apply (PY i x _).weaken;split<;>omega
   rw[if_neg j7,sub_zero]
   obtain⟨w,hw,row,eq⟩:=rows j j7
   have ax:=rem w hw
   have bt:=((b.row w hw).uwi i x).2 (b.row w hw).bn
   rw[<-b.βe hw] at bt
   have cc:=b.cMW hz hw x ht
   change v4 i x y.E%4=_ at cc
   have bw:v4 i x (b.row w hw).E+u-1<=4*v4 i x (b.β w):=by
    let yw:=b.row w hw
    have bp:yw.β^4=(f.a w*yw.E).derivative:=by
     rw[yw.a,ah5.E,ah5.β,<-yw.w.js,yw.c.jj,<-pow_mul]
    have vb0:=((a4 i x (f.a w)).mul (a4 i x yw.E)).deriv
    rw[<-bp] at vb0
    have vb:=vb0 (pow_ne_zero _ yw.bn)
    rw[Qg i x yw.bn] at vb
    have sa:=b.sameA z hz w hw x ht
    have avw:u<=v4 i x (f.a w):=sa ▸ av
    rw[b.βe hw];change v4 i x yw.E+u-1<=4*v4 i x yw.β;omega
   rw[row]
   apply(VP x _ (a4 i x (b.A w)) (a4 i x (b.β w)) k).weaken
   change e j=(v4 i x (b.row w hw).E-3*u)/4 at eq
   clear*-ax eq gen bt bw cc
   split_ifs<;>omega
  have tmp:=coX R x n (u+1) (fun j=>e j-(if j=7 then n+1 else 0)) col' dn
  rw[Finset.sum_sub_distrib] at tmp
  simp only[Finset.sum_ite_eq',Finset.mem_univ,if_true] at tmp
  exact (show ∀ n u s:ℤ,3*n+4*(u+1)-1+s<=4*n+4*(u+1)+(s-(n+1)) from by intros;omega) _ _ _ |>.trans tmp
 have zl:0<u->v4 i x r.l=0:=by
  intro pos
  have t:=DF.bxM i x pos
  rwa[<-y.lh] at t
 have off0:=FM i x (loc (off y.σ))
 have a1I:=b.i7Z hz x ht
 have finish (j d B L m r A t D S f₀ off:ℤ)(info:a9J.Info j d B L m r)
     (sm:j<=1+m)(edge3:0<r->m=3->j=4->d<=0)(no5:0<r->m≠5)(zl:0<r->L=0)(ps:2*d+6*r+L+m<=4*A+B)(ft:m+r-1<=4*t)
     (req:f₀=(m-3*r)/4)(on:0<=off)(a1I:m=1->L=0->B<=2->j=2->1<=off):
    let n:=max r ((2*d+9*r-B+3)/4)
    ((r=0/\(m%4=2\/m%4=3))\/(r=1/\(m%4=1\/m%4=2))->3*n+4*(r+1)-1+S<=D) ->
    n+(m-3*r)/4<=A/\r+(m-3*r)/4<=t ->
    4*n+4*r+(S+(min (A-n) (t-r)-f₀)-n)<=D ->
    16*j+24*d+160*r+16*S<=16*D+24*B+44*L+4*m+112*f₀+8*off:=by
   intro n lI rp pd
   have m3:=info.high
   have p:=a9J.low781 (D:=D-S+f₀) info sm edge3 no5 zl n A t (le_max_left ..) (by unfold n;omega)
     (by omega) ps (by omega) (by omega) off on a1I
     (by intro gg;have:=lI gg;omega) (by omega)
   omega
 exact finish _ _ _ _ _ _ U V _ _ _ _ (b.dG8 hz x ht) (le_of_not_gt fun h=>small (.inl h))
   (fun a b c=>le_of_not_gt fun d=>small (.inr ⟨a,b,c,d⟩)) (y.esw i x) zl
   (b.cpi hz hz x ht).1 beta71 sel off0 a1I lI (rem z hz) OZ
theorem octHigh7(hz:z∈b.W)(x:F)(ht:0<v4 i x b.T)
 {R:Eight}(idx:Fin 8)(ii:idx≠7)(atidx:R idx=pt (b.A z) (b.β z) (C (z^q)))
 (e:Fin 8→ℤ)(e7:e 7=0)
 (rows:∀a,a≠7->∃w,∃hw:w∈b.W,R a=pt (b.A w) (b.β w) (C (w^q)) /\
   e a=(v4 i x (b.row w hw).E-3*v4 i x (loc (DF.ueZ (b.row z hz).D)))/4)
 (sel:e idx=(v4 i x (b.row z hz).E-3*v4 i x (loc (DF.ueZ (b.row z hz).D)))/4)
 (dn:R.det≠0)(hi:(b.row z hz).cwr i x):
 let y:=b.row z hz
 16*v4 i x y.J+24*v4 i x y.Δ+160*v4 i x (loc (DF.ueZ y.D))+16*(∑a,e a)<=
 16*v4 i x R.det+24*v4 i x b.B+44*v4 i x r.l+4*v4 i x y.E+112*e idx+8*v4 i x (loc (off y.σ)):=by
 intro y
 let u:=v4 i x (loc (DF.ueZ y.D))
 let b₀:=(v4 i x y.E+2)/4
 let δ:=u-b₀
 have u0:0<=u:=FM ..
 have u1:u<=1:=by
  by_cases pos:0<u
  ·exact(DF.ukH i x pos).2.le
  omega
 obtain⟨j,nj,lo⟩:=b.fuP hz x
 let c:=aUV g p
 let m:=v4 i x (c j)
 let h:=max 0 (v4 i x g.t-m)
 have f0:GF i x (p.FF z) m:=by
  exact(lo 2).add (((PY i x (C (z^q))).mul (lo 3)).weaken (by change m<=0+m;omega))
 have d0:GF i x (p.dd g z) m:=by
  rw[show p.dd g z=c 0+C (z^q)*c 1 by
   simp[c,aUV,age.dd,adR.hz,age.BB,part];ring]
  exact(lo 0).add (((PY i x (C (z^q))).mul (lo 1)).weaken (by change m<=0+m;omega))
 have zl:0<u->v4 i x r.l=0:=by
  intro pos
  have t:=DF.bxM i x pos
  rwa[<-y.lh] at t
 obtain⟨extra,ex⟩:∃a:ℤ,a=if (u=0/\(v4 i x y.E%4=2\/v4 i x y.E%4=3))\/(u=1/\v4 i x y.E%4=2) then 1 else 0:=⟨_,rfl⟩
 let adj:Fin 8→ℤ:=fun a=>(if a=idx then δ+e idx+extra else 0)-(e a+extra)+(if a=7 then h+u+extra else 0)
 have eq:(∑a,adj a)=δ+e idx-(∑a,e a)-6*extra+h+u:=by
  simp only[adj,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
   Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring
 have costs (a:Fin 8) :
     (∀k,GF i x (R a k) (u-adj a)) /\
     GF i x (R a ⬝ᵥ aTn c) (v4 i x g.t+u-adj a) /\
     GF i x (R a ⬝ᵥ mid8 c) (v4 i x g.t+u-adj a) /\
     GF i x (R a ⬝ᵥ aTb c) (v4 i x g.t+u-adj a):=by
  have row (w:K)(hw:w∈b.W)(rw₀:R a=pt (b.A w) (b.β w) (C (w^q)))
      (pay:u-adj a<=(v4 i x (b.row w hw).E+2)/4) :
      (∀k,GF i x (R a k) (u-adj a)) /\
      GF i x (R a ⬝ᵥ aTn c) (v4 i x g.t+u-adj a) /\
      GF i x (R a ⬝ᵥ mid8 c) (v4 i x g.t+u-adj a) /\
      GF i x (R a ⬝ᵥ aTb c) (v4 i x g.t+u-adj a):=by
   rw[rw₀]
   have GO:=b.octDue81 hw x
   have tt:v4 i x g.t+u-adj a<=v4 i x g.t+(v4 i x (b.row w hw).E+2)/4:=by
    rw[add_sub_assoc]
    exact add_le_add le_rfl pay
   refine⟨?_,GO.1.weaken tt,GO.2.1.weaken tt,GO.2.2.weaken tt⟩
   intro k
   rw[b.ae hw,b.βe hw]
   have t:=(b.row w hw).uwi i x
   exact(VP x (C (w^q)) t.1 t.2 k).weaken (by split<;>exact pay)
  by_cases a7:a=7
  ·have eq7:adj a=h+u:=by rw[a7];simp[adj,Ne.symm ii,e7]
   rw[eq7]
   obtain⟨l,r,t⟩:=kgB x c lo (R a)
   have e₀:v4 i x g.t+u-(h+u)<=m:=by unfold h;omega
   exact ⟨fun k=>(PY i x _).weaken (by unfold h;omega),l.weaken e₀,r.weaken e₀,t.weaken e₀⟩
  by_cases aa:a=idx
  ·apply row z hz (aa.symm ▸ atidx)
   unfold adj;rw[if_neg a7,add_zero,aa]
   change u-((if idx=idx then u-b₀+e idx+extra else 0)-(e idx+extra))<=b₀
   rw[if_pos rfl]
   exact(show ∀ p q c d:ℤ,p-(p-q+c+d-(c+d))<=q from by intros;omega) _ _ _ _
  obtain⟨w,hw,k,ee⟩:=rows a a7
  apply row w hw k
  change e a=(v4 i x (b.row w hw).E-3*u)/4 at ee
  unfold adj
  rw[if_neg aa,if_neg a7,add_zero,ee]
  have cc:=b.cMW hz hw x ht
  change v4 i x y.E%4=_ at cc
  clear*-u1 cc ex
  rw[ex]
  split_ifs<;>omega
 have entry:∀a k,GF i x (R a k) (u-adj a):=fun a=>(costs a).1
 have hn:0<=h:=le_max_left ..
 have a2o:2*h+7*u+b₀-u+6*extra<=v4 i x R.det-(∑a,e a)+e idx:=by
  by_cases h0:h=0
  ·have col:∀a k,GF i x (R a k) ((if k.val<4 then u else u)+(-adj a)):=by
    intro a k;exact(entry a k).weaken (by split_ifs<;>omega)
   have p0:=coX R x u u (fun a=> -adj a) col dn
   rw[Finset.sum_neg_distrib,eq] at p0
   clear*-p0 h0
   unfold δ at p0
   omega
  have hm:h+u+m=v4 i x g.t+u:=by unfold h at *;omega
  have ok:∀a,GF i x (R a ⬝ᵥ aTn c) (h+u+m-adj a) /\
    GF i x (R a ⬝ᵥ mid8 c) (h+u+m-adj a) /\
    GF i x (R a ⬝ᵥ aTb c) (h+u+m-adj a):=by
   rw[hm];exact fun a=>(costs a).2
  have p0:=hNW (i:=i) (m:=m) (h:=h+u) (y:=u) adj x R dn c j nj rfl ok entry
  rw[eq] at p0
  clear*-p0
  unfold δ at p0
  omega
 suffices main:4*v4 i x y.Δ+2*v4 i x y.J+(if h=0 then 2 else 3)*u<=
     4*h+v4 i x b.B+3*v4 i x r.l+2*v4 i x y.E by
  have on:=FM i x (loc (off y.σ))
  have ep:0<=extra:=by rw[ex];split<;>decide
  have pay:=a9J.high781 (D:=v4 i x R.det-(∑a,e a)+e idx)
    (b.dG8 hz x ht) hi (y.esw i x) zl h hn (le_trans (le_add_of_nonneg_right (show 0<=6*extra by omega)) a2o)
    (by intro gg;have he1:extra=1:=(by rw[ex,if_pos gg]);simpa[he1,b₀,u,y] using a2o) main
  unfold y at *
  omega
 have bv:=b.uig z hz x ht
 by_cases h0:h=0
 ·rw[if_pos h0]
  have a:=y.eB2 i x (.inl hi) f0 d0
  unfold h m c u y at *
  clear*-bv a
  omega
 rw[if_neg h0]
 have a:=y.bdT i x hi f0 d0 (show u<=h by omega)
 unfold h m c u y at *
 clear*-bv a
 omega
theorem octPoint7(hz:z∈b.W){R:Eight}
 (idx:Fin 8)(ii:idx≠7)(k:R idx=pt (b.A z) (b.β z) (C (z^q)))(dn:R.det≠0)(x:F)
 (u:Fin 8→ℤ)(e7:u 7=0)
 (inside:0<v4 i x b.T->
    (∀a,a≠7->∃w,∃hw:w∈b.W,R a=pt (b.A w) (b.β w) (C (w^q)) /\
     u a=(v4 i x (b.row w hw).E-3*v4 i x (loc (DF.ueZ (b.row z hz).D)))/4) /\
    u idx=(v4 i x (b.row z hz).E-3*v4 i x (loc (DF.ueZ (b.row z hz).D)))/4)
 (outside:v4 i x b.T=0->(∑j,u j)<=v4 i x R.det/\
    min (v4 i x (b.A z)) (v4 i x (b.β z))<=u idx):
 let y:=b.row z hz
 16*v4 i x y.J+24*v4 i x y.Δ+160*v4 i x (loc (DF.ueZ y.D))+16*(∑j,u j)<=
 16*v4 i x R.det+24*v4 i x b.B+44*v4 i x r.l+4*v4 i x y.E+48*v4 i x (p.BB z)+112*u idx+8*v4 i x (loc (off y.σ)):=by
 intro y
 have e:=FM i x y.E
 have wb:=FM i x (p.BB z)
 have a:=FM i x R.det
 have t:=FM i x b.T
 have l:=FM i x r.l
 have B:=FM i x b.B
 have tr:=FM i x (loc (DF.ueZ y.D))
 by_cases h:0<v4 i x b.T
 ·obtain⟨rows,sel⟩:=inside h
  by_cases small:¬y.cwr i x
  ·have pay:=b.octLow7 hz x h idx ii k u e7 rows sel dn small
   unfold y at *
   omega
  have pay:=b.octHigh7 hz x h idx ii k u e7 rows sel dn (not_not.mp small)
  unfold y at *
  omega
 have t0:v4 i x b.T=0:=by omega
 have off0:=FM i x (loc (off y.σ))
 obtain⟨nm,nt,tr0,_⟩:=b.u7I hz x t0
 have n:=p.fn g _ b.hy
 have m:=p.fn g _ (b.sub hz)
 obtain⟨nh3,row⟩:=outside t0
 rw[b.ae hz,b.βe hz] at row
 have posA:=FM i x y.A
 have posβ:=FM i x y.β
 have h1:=y.l4e i x nt nm m row
 have dv:p.FF z∣p.FF b.y*p.BB z:=⟨_,(p.pair g _ _).symm⟩
 have h2:=agM i x (mul_ne_zero n y.bb) dv
 rw[Kh i x n y.bb] at h2
 rw[b.sp,Kh i x (mul_ne_zero aat g.tn) n,Kh i x aat g.tn] at t0
 have h3:=FM i x (p.FF b.y)
 unfold y at *
 omega
