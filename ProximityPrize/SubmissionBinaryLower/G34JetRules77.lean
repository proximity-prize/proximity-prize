import ProximityPrize.SubmissionBinaryLower.G34JetRules77Part2
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.G34JetRules77
open ube.ubf ubQ
open Site
def book_g3joint64_3:Line53:=
 ⟨0,0,0,-40708,248836,-208128,-40708,5280,25653,0,22464,0,-91615,0,588,0,9831⟩
theorem rules_g3joint64_3:JRulesB72 .e .psi 64 book_g3joint64_3 0 196:=by
 refine certify (by decide +kernel) ?_ ?_ ?_ ?_
 ·intro k r e w a A b v i p T u z L xx S J h zs src r2 w2 ki kw tight divi paid band
  simp only [book_g3joint64_3,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  obtain ⟨si,wr,gap,neg,vn⟩:=zs
  rcases band with m|m|m
  ·clear * - m e1 i0 v0 iv er b0 bi so p0 u1 ua ur uk au pay src r2 w2 ki
   omega
  ·rcases paid with wet|⟨uz,big,zp,short|⟨wide,δ,d0,dt,caps⟩⟩
   ·clear * - m wet l0 e0 e1 v0 iv r0 a0 er lim p0 fl u1 an wr
    omega
   ·clear * - m uz short l0 e0 e1 v0 iv r0 er lim fl an wr
    omega
   ·rcases caps with q|q|q|q|q
    ·have af:a-1<=A:=by clear * - ae uz;omega
     have step:a=1\/10<=δ:=by clear * - dt;omega
     have split:k-r+w=16\/32<=k-r+w:=by clear * - m divi;omega
     clear * - m split q d0 step uz l0 lim v0 e0 wr src af fl i0 tight ae par
     rcases split with t|t
     ·by_cases ii:i<=0
      ·clear ae par;omega
      obtain ⟨rfl,rfl,rfl⟩ : e=0/\i=1/\v=0:=by clear * - ii src e0 v0;omega
      by_cases sm:(r-0)/2<=5
      ·by_cases lo:a<=21
       ·clear ae;omega
       have ha:22<=A:=by clear * - ae lo uz;omega
       clear ae;omega
      ·by_cases lo:a<=23
       ·clear ae;omega
       have ha:24<=A:=by clear * - ae lo uz;omega
       clear ae;omega
     ·clear ae par;omega
    ·have af:a-1<=A:=by clear * - ae uz;omega
     clear * - m d0 q uz wide l0 e0 e1 i0 v0 iv r0 lim p0 wr af
     omega
    ·have af:a-1<=A:=by clear * - ae uz;omega
     clear * - m d0 q uz wide l0 e0 e1 i0 v0 iv r0 fl wr af
     omega
    ·have af:a-1<=A:=by clear * - ae uz;omega
     clear * - m d0 q uz wide l0 e0 e1 i0 v0 iv r0 lim p0 wr af
     omega
    ·have af:a-1<=A:=by clear * - ae uz;omega
     clear * - m d0 q uz wide l0 e0 e1 i0 v0 iv r0 lim p0 wr af
     omega
  ·clear * - m l0 e1 i0 v0 iv a0 k0 p0 u1 an kw neg
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J h gg cl ie wr edge neg gr he jl band
  simp only [book_g3joint64_3,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with m|m|m|m|m|m
  ·clear * - m l0 e1 v0 iv a0 k0 b0 so p0 fl u1 ua uk an wr neg gg cl edge jl
   omega
  ·clear * - m l0 e1 v0 iv a0 b0 so p0 u1 an wr gg cl edge jl
   omega
  ·clear * - m e1 v0 iv a0 p0 u1 an wr gg cl edge jl
   omega
  ·clear * - m l0 e1 v0 iv a0 p0 u1 ae wr gg cl edge jl
   omega
  ·clear * - m l0 e1 v0 iv r0 a0 p0 fl u1 ua ae wr gg cl edge jl
   omega
  ·clear * - m l0 e1 v0 iv r0 a0 p0 fl u1 ua ae wr gg cl edge jl
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J M h ie kr lp miss band
  simp only [book_g3joint64_3,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with m|m|m|m|m
  ·clear * - m e0 e1 v0 iv r0 a0 k0 so p0 u1 an kr lp miss
   omega
  ·clear * - m e0 e1 v0 iv r0 a0 k0 b0 so p0 u1 an kr lp miss
   omega
  ·clear * - m e0 e1 v0 iv r0 a0 k0 so p0 u1 an kr lp miss
   omega
  ·clear * - m e0 e1 v0 iv r0 a0 k0 par so p0 u1 ua uk au pay kr lp
   omega
  ·clear * - m e0 e1 v0 iv r0 a0 k0 b0 so p0 u1 ae kr lp miss
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J h ie rw we w2 w5 pk pb paid band
  simp only [book_g3joint64_3,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with ⟨g,cn,m⟩|⟨g,cn,s,j,m⟩|⟨g,cn,s,j,m⟩|m
  ·rcases m with m|m|m|m|m|m|m|m|m
   ·clear * - m g cn e0 e1 v0 iv a0 b0 so p0 fl u1 ua an w2 ie we pk pb
    omega
   ·clear * - m g cn l0 e0 e1 v0 iv a0 b0 so p0 fl u1 ua an w2 we pk pb
    omega
   ·clear * - m g cn e0 e1 v0 iv a0 b0 so p0 fl u1 ua an w2 we pk pb
    omega
   ·clear * - m g cn l0 e0 e1 v0 iv a0 b0 so p0 fl u1 ua an w2 we pk pb
    omega
   ·clear * - m g cn e0 e1 v0 iv a0 b0 so p0 fl u1 ua an w2 we pk pb
    omega
   ·clear * - m g cn l0 e0 e1 v0 iv a0 b0 so p0 fl u1 ua an w2 we pk pb
    omega
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn wet e0 v0 iv u1 ae w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn uz dry e0 e1 i0 v0 iv a0 ae w2 ie we w5
     by_cases ev:e=0 <;> by_cases ii:i=0 <;> by_cases vv:v=0 <;>
      first | omega | (by_cases lo:w<=85 <;> by_cases aa:a<=1 <;> omega)
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn wet l0 e0 v0 iv u1 ae w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn uz dry l0 e0 e1 i0 v0 iv a0 ae w2 ie we w5
     omega
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn wet l0 e1 v0 iv b0 so u1 an w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn uz dry l0 e0 e1 i0 v0 iv a0 p0 ae w2 ie we w5
     omega
  ·rcases m with m|m|m
   ·clear * - m g cn s j l0 e0 e1 v0 iv a0 b0 so p0 u1 an we
    omega
   ·clear * - m g cn s j e0 e1 v0 iv a0 b0 so p0 u0 u1 ua an we
    omega
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn s j wet l0 e1 v0 iv p0 u1 an w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn s j uz dry l0 e0 e1 i0 v0 iv a0 fl an w2 ie we w5
     omega
  ·rcases m with m|m|m
   ·clear * - m g cn s j l0 e0 e1 v0 iv a0 b0 so p0 u1 an we
    omega
   ·clear * - m g cn s j e0 e1 v0 iv a0 par b0 so p0 u1 ua au we
    by_cases up:u<=0 <;> by_cases rr:(r-e)/2<=63 <;> omega
   ·clear * - m g cn s j l0 e0 e1 v0 iv a0 fl u1 ae w2 we w5
    omega
  ·clear * - m l0 e0 e1 v0 iv a0 p0 fl u1 an w2 we
   omega
def book_j4g64x2:Line53:=
 ⟨364800,364800,0,-16508,166652,-150144,-16508,0,14202,233088,9600,0,-80630,0,5601,0,5562⟩
theorem rules_j4g64x2:JRulesB72 .e .psi 64 book_j4g64x2 0 2042:=by
 refine certify (by decide +kernel) ?_ ?_ ?_ ?_
 ·intro k r e w a A b v i p T u z L xx S J h zs src r2 w2 ki kw tight divi paid band
  simp only [book_j4g64x2,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  obtain ⟨si,wr,gap,neg,vn⟩:=zs
  rcases band with m|m|m
  ·clear * - m e1 i0 v0 iv er b0 bi so p0 u1 ua ur uk pay src r2 w2 ki
   omega
  ·rcases paid with wet|⟨uz,big,zp,short|⟨wide,δ,d0,dt,caps⟩⟩
   ·clear * - m wet l0 e0 e1 i0 v0 iv r0 a0 er lim p0 fl u1 wr
    omega
   ·clear * - m uz short l0 e0 e1 v0 iv r0 er lim fl wr
    omega
   ·rcases caps with q|q|q|q|q
    ·have step:a=1\/10<=δ:=by clear * - dt;omega
     have split:k-r+w=16\/32<=k-r+w:=by clear * - m divi;omega
     clear * - m split q d0 step uz l0 lim v0 e0 wr src fl i0 w2 zp par
     rcases split with t|t
     ·by_cases ii:i<=0
      ·have iz:i=0:=by omega
       subst i
       by_cases ep:e<=0
       ·have ez:e=0:=by omega
        subst e
        by_cases rr:(r-0)/2<=5
        ·by_cases ha:a<=20
         ·clear zp;omega
         by_cases hot:0<=8*k-4*w-34-31*0+a+0
         ·have paid:=zp hot
          clear zp
          omega
         ·clear zp;omega
        ·clear zp;omega
       ·clear par zp;omega
      obtain ⟨rfl,rfl,rfl⟩ : e=0/\i=1/\v=0:=by clear * - ii src e0 v0;omega
      clear zp
      by_cases rr:(r-0)/2<=5 <;> omega
     ·clear par zp;omega
    ·clear * - m d0 q uz wide l0 e0 e1 i0 v0 iv r0 lim wr
     omega
    ·clear * - m d0 q uz wide l0 e0 e1 i0 v0 iv r0 p0 wr
     omega
    ·clear * - m d0 q uz wide l0 e0 e1 i0 v0 iv r0 lim wr
     omega
    ·clear * - m d0 q uz wide l0 e0 e1 i0 v0 iv r0 lim p0 wr
     omega
  ·clear * - m l0 e1 i0 a0 k0 p0 u1 uk kw neg
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J h gg cl ie wr edge neg gr he jl band
  simp only [book_j4g64x2,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with m|m|m|m|m|m
  ·clear * - m l0 e0 e1 i0 v0 a0 b0 so p0 fl u1 wr neg gg cl edge jl
   omega
  ·clear * - m l0 e0 e1 i0 v0 a0 b0 so p0 u1 ua wr gg cl edge jl
   omega
  ·clear * - m e0 e1 i0 v0 a0 p0 u1 wr gg cl edge jl
   omega
  ·clear * - m l0 e0 e1 i0 v0 a0 p0 u1 wr gg cl edge jl
   omega
  ·clear * - m l0 e0 e1 i0 v0 a0 p0 u1 wr gg cl edge jl
   omega
  ·clear * - m l0 e0 e1 i0 v0 r0 a0 p0 fl u1 ua wr gg cl edge jl
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J M h ie kr lp miss band
  simp only [book_j4g64x2,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with m|m|m|m|m
  ·clear * - m e0 e1 i0 v0 iv r0 a0 k0 so p0 u1 kr lp miss
   omega
  ·clear * - m e0 e1 i0 v0 iv r0 a0 k0 so p0 u1 kr lp miss
   omega
  ·clear * - m e0 e1 i0 v0 iv r0 a0 k0 so p0 u1 kr lp miss
   omega
  ·clear * - m e0 e1 i0 v0 iv r0 a0 k0 so p0 u1 ur kr lp
   omega
  ·clear * - m e0 e1 i0 v0 iv r0 a0 k0 so p0 u1 ua ur kr lp miss
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J h ie rw we w2 w5 pk pb paid band
  simp only [book_j4g64x2,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with ⟨g,cn,m⟩|⟨g,cn,s,j,m⟩|⟨g,cn,s,j,m⟩|m
  ·rcases m with m|m|m|m|m|m|m|m|m
   ·clear * - m g cn e0 e1 v0 iv a0 b0 so p0 fl u1 ua w2 ie rw we pk pb
    omega
   ·clear * - m g cn l0 e0 e1 i0 v0 iv a0 b0 so p0 fl u1 ua w2 we pk pb
    omega
   ·clear * - m g cn e0 e1 i0 v0 iv a0 b0 so p0 fl u1 ua w2 we pk pb
    omega
   ·clear * - m g cn l0 e0 e1 i0 v0 iv a0 par b0 so p0 u1 ua w2 we
    rcases (show r<=57\/r=58\/59<=r by omega) with rr|rr|rr <;>
     first | omega | (by_cases up:u<=0 <;> by_cases ii:i=0 <;> omega)
   ·clear * - m g cn l0 e0 e1 i0 v0 iv a0 par b0 so p0 u1 ua w2 we
    rcases (show r<=50\/r=51\/r=52\/r=53\/54<=r by omega) with rr|rr|rr|rr|rr <;>
     first | omega | (by_cases up:u<=0 <;> by_cases ii:i=0 <;> omega)
   ·clear * - m g cn l0 e0 e1 i0 v0 iv a0 par b0 so p0 u1 ua w2 we
    rcases (show r<=44\/r=45\/r=46\/47<=r by omega) with rr|rr|rr|rr <;>
     first | omega | (by_cases up:u<=0 <;> by_cases ii:i=0 <;> omega)
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn wet e0 i0 v0 u1 w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn uz dry e0 e1 i0 v0 iv a0 par w2 ie we w5
     by_cases ev:e=0 <;> by_cases ii:i=0 <;> by_cases vv:v=0 <;>
      first | omega | (by_cases rr:(r-e)/2<=21 <;> by_cases lo:w<=86 <;> omega)
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn wet l0 e0 i0 v0 u1 w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn uz dry l0 e0 e1 i0 v0 iv a0 w2 ie we w5
     omega
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn wet l0 e0 i0 v0 u1 w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn uz dry l0 e0 e1 i0 v0 iv a0 w2 ie we w5
     omega
  ·rcases m with m|m|m
   ·clear * - m g cn s j l0 e0 e1 i0 v0 iv a0 b0 so p0 u1 we
    omega
   ·clear * - m g cn s j e0 e1 i0 v0 iv a0 b0 so p0 u1 we
    omega
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn s j wet l0 e0 i0 v0 b0 so u1 w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn s j uz dry l0 e0 e1 i0 v0 iv a0 fl w2 ie we w5
     omega
  ·rcases m with m|m|m
   ·clear * - m g cn s j l0 e0 e1 i0 v0 iv a0 b0 so p0 u1 we
    omega
   ·clear * - m g cn s j e0 e1 i0 v0 iv a0 b0 so p0 u1 ua we
    omega
   ·clear * - m g cn s j l0 e0 e1 v0 iv a0 p0 fl u1 ua w2 we
    omega
  ·clear * - m l0 e0 e1 i0 v0 iv a0 p0 fl u1 w2 we
   omega
def book_g3smooth128_1:Line53:=
 ⟨0,0,0,0,0,0,0,0,-1,-256,0,0,2,0,0,0,0⟩
theorem rules_g3smooth128_1:JRulesB72 .e .psi 128 book_g3smooth128_1 0 0:=by
 have pos {k r e w a H G c b v i p T u z L xx:ℤ}
  (h:uba k r e w a H G c b v i p T u z L xx) (lev:ubJ 128 H) (gg:H<=G) :
  0<=2*G-c-256*e:=by
  have hh:H=128:=lev
  subst H
  have hg:=h.hg
  have hc:=h.hc
  have he:=h.q.he.2
  clear * - hg hc he gg
  by_cases g:G=128
  ·subst G
   norm_num at hc
   omega
  have large:256<=G:=by omega
  omega
 constructor
 ·intro k r e w a H c b v i p T u z L xx S W J h lev _ _ _ _ _ _ _ _
  have cz:c=0:=by simpa using h.hc
  simp [book_g3smooth128_1,Line53.price,Line53.val,cz]
 ·intro k r e w a H G c b v i p T u z L xx S W J h lev _ gg _ _ _ _ _ _ _
  have q:=pos h lev gg
  simp only [book_g3smooth128_1,Line53.price,Line53.val,zero_mul,add_zero,zero_add]
  clear * - q
  omega
 ·intro k r e w a H G c b v i p T u z L xx S W J h lev gg _ _ _ _ _ _ _ _ _ _
  have q:=pos h lev gg
  simp only [book_g3smooth128_1,Line53.price,Line53.val,zero_mul,add_zero,zero_add]
  clear * - q
  omega
 ·intro k r e w a H G c b v i p T u z L xx S W J h lev _ hi _ _ _ _ _ _ _
  have q:=pos h lev hi.hi
  simp only [book_g3smooth128_1,Line53.price,Line53.val,zero_mul,add_zero,zero_add]
  clear * - q
  omega
section
variable {x : ℕ → ℚ} {db dt du back z joint cr xr sr boost mix JB : ℚ}
private theorem project_g3joint128_0
 (h:0<=book_g3joint128_0.total 128 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+(0:ℤ)*mix+(0:ℤ)*JB) :
 618152471808-99514*back-99514*boost-78718*cr+1865890*db+5597670*dt+1865890*du-71914*sr+67055*(x 10)-134110*(x 14)-2000000*(x 15)-2000000*(x 17)+589504*(x 18)+1410496*(x 19)-1865890*(x 4)<=0:=by
 norm_num [book_g3joint128_0,Line53.total,Line53.offset] at h
 linear_combination 2*h
theorem g3joint128_0
 (jw : ∀ (d:Line53) (C E:ℤ),JRulesB72 .e .psi 128 d C E->
  0<=d.total 128 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 618152471808-99514*back-99514*boost-78718*cr+1865890*db+5597670*dt+1865890*du-71914*sr+67055*(x 10)-134110*(x 14)-2000000*(x 15)-2000000*(x 17)+589504*(x 18)+1410496*(x 19)-1865890*(x 4)<=0:=
 project_g3joint128_0 (jw _ _ _ rules_g3joint128_0)
theorem g3joint128_0_of_ule
 (jetPay : ∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E->
  0<=d.total 128 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 618152471808-99514*back-99514*boost-78718*cr+1865890*db+5597670*dt+1865890*du-71914*sr+67055*(x 10)-134110*(x 14)-2000000*(x 15)-2000000*(x 17)+589504*(x 18)+1410496*(x 19)-1865890*(x 4)<=0:=
 project_g3joint128_0 (jetPay book_g3joint128_0 0 0
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,rules_g3joint128_0⟩)
private theorem project_g3joint64_2
 (h:0<=book_g3joint64_2.total 64 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+(0:ℤ)*mix+(0:ℤ)*JB) :
 13308643008-1568*back-1568*boost-1405*cr+53824*db+116544*dt+42592*du-11232*joint-1322*sr-2511*(x 10)-6210*(x 14)+5022*(x 15)-37570*(x 17)+12692*(x 18)-60306*(x 19)-11232*(x 4)<=0:=by
 norm_num [book_g3joint64_2,Line53.total,Line53.offset] at h
 linear_combination h
theorem g3joint64_2
 (jw : ∀ (d:Line53) (C E:ℤ),JRulesB72 .e .psi 64 d C E->
  0<=d.total 64 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 13308643008-1568*back-1568*boost-1405*cr+53824*db+116544*dt+42592*du-11232*joint-1322*sr-2511*(x 10)-6210*(x 14)+5022*(x 15)-37570*(x 17)+12692*(x 18)-60306*(x 19)-11232*(x 4)<=0:=
 project_g3joint64_2 (jw _ _ _ rules_g3joint64_2)
theorem g3joint64_2_of_ule
 (jetPay : ∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E->
  0<=d.total 64 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 13308643008-1568*back-1568*boost-1405*cr+53824*db+116544*dt+42592*du-11232*joint-1322*sr-2511*(x 10)-6210*(x 14)+5022*(x 15)-37570*(x 17)+12692*(x 18)-60306*(x 19)-11232*(x 4)<=0:=
 project_g3joint64_2 (jetPay book_g3joint64_2 0 0
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,rules_g3joint64_2⟩)
private theorem project_g3joint64_3
 (h:0<=book_g3joint64_3.total 64 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+(0:ℤ)*mix+(196:ℤ)*JB) :
 138750797312-392*JB-44928*back-44928*boost-51306*cr+416256*db+1248768*dt+416256*du-19662*sr+40708*(x 10)-81416*(x 14)-81416*(x 15)-497672*(x 17)+132323*(x 18)-467163*(x 19)+10560*z-10560*(x 8)<=0:=by
 norm_num [book_g3joint64_3,Line53.total,Line53.offset] at h
 linear_combination 2*h
theorem g3joint64_3
 (jw : ∀ (d:Line53) (C E:ℤ),JRulesB72 .e .psi 64 d C E->
  0<=d.total 64 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 138750797312-392*JB-44928*back-44928*boost-51306*cr+416256*db+1248768*dt+416256*du-19662*sr+40708*(x 10)-81416*(x 14)-81416*(x 15)-497672*(x 17)+132323*(x 18)-467163*(x 19)+10560*z-10560*(x 8)<=0:=
 project_g3joint64_3 (jw _ _ _ rules_g3joint64_3)
theorem g3joint64_3_of_ule
 (jetPay : ∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E->
  0<=d.total 64 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 138750797312-392*JB-44928*back-44928*boost-51306*cr+416256*db+1248768*dt+416256*du-19662*sr+40708*(x 10)-81416*(x 14)-81416*(x 15)-497672*(x 17)+132323*(x 18)-467163*(x 19)+10560*z-10560*(x 8)<=0:=
 project_g3joint64_3 (jetPay book_g3joint64_3 0 196
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,rules_g3joint64_3⟩)
private theorem project_g3smooth64_6
 (h:0<=book_g3smooth64_6.total 64 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+(0:ℤ)*mix+(227:ℤ)*JB) :
 9451907648-227*JB-1387*cr+55744*db+69952*dt+31424*du-62848*joint-552*sr-7446*(x 10)-9428*(x 14)+14892*(x 15)-16532*(x 17)+9014*(x 18)-55330*(x 19)-24320*(x 4)+62848*(x 6)<=0:=by
 norm_num [book_g3smooth64_6,Line53.total,Line53.offset] at h
 linear_combination h
theorem g3smooth64_6
 (jw : ∀ (d:Line53) (C E:ℤ),JRulesB72 .e .psi 64 d C E->
  0<=d.total 64 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 9451907648-227*JB-1387*cr+55744*db+69952*dt+31424*du-62848*joint-552*sr-7446*(x 10)-9428*(x 14)+14892*(x 15)-16532*(x 17)+9014*(x 18)-55330*(x 19)-24320*(x 4)+62848*(x 6)<=0:=
 project_g3smooth64_6 (jw _ _ _ rules_g3smooth64_6)
theorem g3smooth64_6_of_ule
 (jetPay : ∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E->
  0<=d.total 64 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 9451907648-227*JB-1387*cr+55744*db+69952*dt+31424*du-62848*joint-552*sr-7446*(x 10)-9428*(x 14)+14892*(x 15)-16532*(x 17)+9014*(x 18)-55330*(x 19)-24320*(x 4)+62848*(x 6)<=0:=
 project_g3smooth64_6 (jetPay book_g3smooth64_6 0 227
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,rules_g3smooth64_6⟩)
private theorem project_j4g128x0
 (h:0<=book_j4g128x0.total 128 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+(0:ℤ)*mix+(0:ℤ)*JB) :
 939206091392-142592*back-142592*boost-104043*cr+2892288*db+8595968*dt+2872064*du-107168*sr+80178*(x 10)-180580*(x 14)-160356*(x 15)-3032420*(x 17)+895677*(x 18)-3607385*(x 19)-3157248*(x 4)<=0:=by
 norm_num [book_j4g128x0,Line53.total,Line53.offset] at h
 linear_combination h
theorem j4g128x0
 (jw : ∀ (d:Line53) (C E:ℤ),JRulesB72 .e .psi 128 d C E->
  0<=d.total 128 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 939206091392-142592*back-142592*boost-104043*cr+2892288*db+8595968*dt+2872064*du-107168*sr+80178*(x 10)-180580*(x 14)-160356*(x 15)-3032420*(x 17)+895677*(x 18)-3607385*(x 19)-3157248*(x 4)<=0:=
 project_j4g128x0 (jw _ _ _ rules_j4g128x0)
theorem j4g128x0_of_ule
 (jetPay : ∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E->
  0<=d.total 128 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 939206091392-142592*back-142592*boost-104043*cr+2892288*db+8595968*dt+2872064*du-107168*sr+80178*(x 10)-180580*(x 14)-160356*(x 15)-3032420*(x 17)+895677*(x 18)-3607385*(x 19)-3157248*(x 4)<=0:=
 project_j4g128x0 (jetPay book_j4g128x0 0 0
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,rules_j4g128x0⟩)
private theorem project_j4g64x2
 (h:0<=book_j4g64x2.total 64 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+(0:ℤ)*mix+(2042:ℤ)*JB) :
 50928646208-2042*JB-9600*back-9600*boost-14202*cr+150144*db+450432*dt+150144*du-233088*joint-5562*sr+8254*(x 10)-16508*(x 14)-16508*(x 15)-166652*(x 17)+48569*(x 18)-182205*(x 19)-364800*(x 4)-364800*(x 5)<=0:=by
 norm_num [book_j4g64x2,Line53.total,Line53.offset] at h
 linear_combination h
theorem j4g64x2
 (jw : ∀ (d:Line53) (C E:ℤ),JRulesB72 .e .psi 64 d C E->
  0<=d.total 64 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 50928646208-2042*JB-9600*back-9600*boost-14202*cr+150144*db+450432*dt+150144*du-233088*joint-5562*sr+8254*(x 10)-16508*(x 14)-16508*(x 15)-166652*(x 17)+48569*(x 18)-182205*(x 19)-364800*(x 4)-364800*(x 5)<=0:=
 project_j4g64x2 (jw _ _ _ rules_j4g64x2)
theorem j4g64x2_of_ule
 (jetPay : ∀ (d:Line53) (C E:ℤ),ule .e .psi 64 d C E->
  0<=d.total 64 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 50928646208-2042*JB-9600*back-9600*boost-14202*cr+150144*db+450432*dt+150144*du-233088*joint-5562*sr+8254*(x 10)-16508*(x 14)-16508*(x 15)-166652*(x 17)+48569*(x 18)-182205*(x 19)-364800*(x 4)-364800*(x 5)<=0:=
 project_j4g64x2 (jetPay book_j4g64x2 0 2042
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,rules_j4g64x2⟩)
private theorem project_g3smooth128_1
 (h:0<=book_g3smooth128_1.total 128 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+(0:ℤ)*mix+(0:ℤ)*JB) :
 -1048576+1*cr+256*joint-1*(x 18)+1*(x 19)<=0:=by
 norm_num [book_g3smooth128_1,Line53.total,Line53.offset] at h
 linear_combination h
theorem g3smooth128_1
 (jw : ∀ (d:Line53) (C E:ℤ),JRulesB72 .e .psi 128 d C E->
  0<=d.total 128 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 -1048576+1*cr+256*joint-1*(x 18)+1*(x 19)<=0:=
 project_g3smooth128_1 (jw _ _ _ rules_g3smooth128_1)
theorem g3smooth128_1_of_ule
 (jetPay : ∀ (d:Line53) (C E:ℤ),ule .e .psi 128 d C E->
  0<=d.total 128 db (2*dt+du) (back+boost) dt (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr+C*mix+E*JB) :
 -1048576+1*cr+256*joint-1*(x 18)+1*(x 19)<=0:=
 project_g3smooth128_1 (jetPay book_g3smooth128_1 0 0
  ⟨by decide +kernel,by decide +kernel,by decide +kernel,rules_g3smooth128_1⟩)
end
end ProximityPrize.SubmissionBinaryLower.G34JetRules77
end
