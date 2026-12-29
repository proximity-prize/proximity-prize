import ProximityPrize.SubmissionBinaryLower.G34JetRules77Part1
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.G34JetRules77
open ube.ubf ubQ
open Site
def book_g3smooth64_6:Line53:=
 ⟨24320,0,-62848,14892,16532,-31424,-9428,0,1387,62848,0,0,-8600,0,681,0,552⟩
theorem rules_g3smooth64_6:JRulesB72 .e .psi 64 book_g3smooth64_6 0 227:=by
 refine certify (by decide +kernel) ?_ ?_ ?_ ?_
 ·intro k r e w a A b v i p T u z L xx S J h zs src r2 w2 ki kw tight divi paid band
  simp only [book_g3smooth64_6,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  obtain ⟨si,wr,gap,neg,vn⟩:=zs
  rcases band with m|m|m
  ·clear * - m v0 iv i0 e1 er va ua so bi si gap vn ur r2 w2 ki kw r0 k0 src u0 u1
   by_cases vv:v=1
   ·have:=vn vv;have:=va vv;omega
   by_cases ii:i=0
   ·omega
   by_cases sw:w<=0
   ·omega
   by_cases sb:b<=0
   ·omega
   by_cases sr:r<=0
   ·omega
   by_cases sk:k<=-1 <;> omega
  ·clear * - m l0 e1 v0 iv i0 ur wr gap vn si bi r2 w2 src er r0
   omega
  ·clear * - m l0 e1 v0 iv i0 so k0 kw neg si u1 bi src
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J h gg cl ie wr edge neg gr he jl band
  simp only [book_g3smooth64_6,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with m|m|m|m|m|m
  ·clear * - m l0 e0 e1 i0 v0 a0 k0 bi so p0 fl u1 wr neg gg cl ie edge jl
   omega
  ·clear * - m l0 e0 e1 i0 v0 iv a0 va par b0 bi so u1 ua wr gg cl ie edge gr he jl
   by_cases vv:v=1
   ·have:=va vv;omega
   by_cases re:(r-e)/2<=35
   ·by_cases bb:b=0 <;> by_cases ev:e=0 <;> by_cases sw:w<=58 <;> omega
   ·by_cases ev:e=0 <;> by_cases rr:(r-e)/2<=36 <;> by_cases sw:w<=58 <;> omega
  ·clear * - m e0 e1 v0 a0 bi so p0 u1 ua wr gg cl ie edge jl
   omega
  ·clear * - m l0 e1 v0 a0 b0 bi so p0 u1 wr gg cl ie edge jl
   omega
  ·clear * - m l0 e1 v0 iv r0 a0 b0 bi so p0 u1 wr gg cl ie edge jl
   omega
  ·clear * - m l0 e1 i0 v0 a0 bi so p0 u1 wr gg cl ie edge jl
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J M h ie kr lp miss band
  simp only [book_g3smooth64_6,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with m|m|m|m|m
  ·clear * - m e0 e1 i0 v0 iv r0 a0 k0 bi so p0 u1 ie kr lp miss
   omega
  ·clear * - m e0 e1 i0 v0 iv r0 a0 k0 bi so p0 u1 ie kr lp miss
   omega
  ·clear * - m e0 e1 i0 v0 iv r0 a0 k0 bi so p0 u1 ie kr lp miss
   omega
  ·clear * - m e0 e1 i0 v0 iv r0 a0 k0 bi so p0 u1 ur ie kr lp
   omega
  ·obtain ⟨gm,ch,cl,ml,s,j⟩:=m
   have gc:2*G<=3*c:=by clear * - cl ch;omega
   clear * - gm gc ch ml s j miss bi a0 i0 u1 so r0 lp v0 ie kr
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J h ie rw we w2 w5 pk pb paid band
  simp only [book_g3smooth64_6,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with ⟨g,cn,m⟩|⟨g,cn,s,j,m⟩|⟨g,cn,s,j,m⟩|m
  ·rcases m with m|m|m|m|m|m|m|m|m
   ·clear * - m g cn e0 e1 i0 v0 iv a0 bi so u1 ie we
    omega
   ·clear * - m g cn l0 e0 e1 i0 v0 iv a0 bi so u1 we
    omega
   ·clear * - m g cn e0 e1 i0 v0 iv a0 bi so u1 we
    omega
   ·clear * - m g cn l0 e0 e1 i0 v0 iv a0 va par b0 bi so u1 ua w2 ie rw we w5
    have vv:1<=v->a=1:=by clear * - i0 iv va;omega
    clear va
    by_cases rr:(r-e)/2<=29 <;> by_cases ev:e=0 <;> by_cases av:a=0 <;>
     first | omega | (by_cases vl:v<=0 <;> by_cases ii:i=0 <;> omega)
   ·clear * - m g cn l0 e0 e1 i0 v0 iv a0 va par b0 bi so u1 ua w2 ie rw we w5
    rcases (show r<=50\/r=51\/r=52\/r=53\/54<=r by omega) with rr|rr|rr|rr|rr <;>
     first | omega | (by_cases up:u<=0 <;> by_cases bb:b=0 <;> omega)
   ·clear * - m g cn l0 e0 e1 i0 v0 iv a0 va par b0 bi so u1 ua w2 ie rw we w5
    rcases (show r<=44\/r=45\/r=46\/r=47\/r=48\/49<=r by omega) with rr|rr|rr|rr|rr|rr <;>
     first | omega | (by_cases up:u<=0 <;> by_cases bb:b=0 <;> omega)
   ·clear * - m g cn l0 e0 e1 i0 v0 iv a0 va par b0 bi so u1 ua w2 ie rw we w5
    rcases (show r<=41\/r=42\/r=43\/r=44\/r=45\/46<=r by omega) with rr|rr|rr|rr|rr|rr <;>
     first | omega | (by_cases up:u<=0 <;> by_cases bb:b=0 <;> omega)
   ·clear * - m g cn l0 e0 e1 i0 v0 iv a0 va par b0 bi so u1 ua w2 ie rw we w5
    rcases (show r<=41\/r=42\/r=43\/r=44\/r=45\/46<=r by omega) with rr|rr|rr|rr|rr|rr <;>
     first | omega | (by_cases up:u<=0 <;> by_cases bb:b=0 <;> omega)
   ·clear * - m g cn l0 e0 e1 i0 v0 iv a0 bi u1 w2 ie w5
    omega
  ·rcases m with m|m|m
   ·clear * - m g cn s j l0 e0 e1 i0 v0 iv a0 bi so u1 we
    omega
   ·clear * - m g cn s j e0 e1 i0 v0 iv a0 bi so u0 u1 ua we
    omega
   ·clear * - m g cn s j l0 e0 e1 i0 v0 iv a0 bi u1 w2 ie w5
    omega
  ·rcases m with m|m|m
   ·clear * - m g cn s j l0 e0 e1 i0 v0 iv a0 bi so u1 we
    omega
   ·clear * - m g cn s j e0 e1 i0 v0 iv a0 bi so u0 u1 ua ie we
    omega
   ·clear * - m g cn s j l0 e0 e1 i0 v0 iv a0 bi so u1 w2 ie we
    omega
  ·clear * - m l0 e0 e1 i0 v0 iv a0 bi so u1 w2 we
   omega
def book_j4g128x0:Line53:=
 ⟨3157248,0,0,-160356,3032420,-2872064,-180580,0,104043,0,142592,0,-1610774,0,161605,0,107168⟩
theorem rules_j4g128x0:JRulesB72 .e .psi 128 book_j4g128x0 0 0:=by
 refine certify (by decide +kernel) ?_ ?_ ?_ ?_
 ·intro k r e w a A b v i p T u z L xx S J h zs src r2 w2 ki kw tight divi paid band
  simp only [book_j4g128x0,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  obtain ⟨si,wr,gap,neg,vn⟩:=zs
  rcases band with m|m|m
  ·clear * - m e1 i0 v0 iv er b0 bi so p0 u1 ua ur uk pay src r2 w2 ki
   omega
  ·rcases paid with wet|⟨uz,big,zp,short|⟨wide,δ,d0,dt,caps⟩⟩
   ·clear * - m wet l0 e0 e1 v0 iv r0 a0 er bi lim fl u1 wr
    omega
   ·clear * - m uz short big l0 e0 e1 v0 iv r0 er bi lim fl src wr
    omega
   ·rcases caps with q|q|q|q|q
    ·clear * - m d0 dt q uz wide l0 e0 e1 v0 iv r0 er bi lim src w2 wr
     omega
    ·clear * - m d0 dt q uz wide l0 e0 e1 v0 iv r0 er bi lim src w2 wr
     omega
    ·clear * - m d0 q uz wide l0 e0 e1 v0 iv r0 er bi lim src w2 wr
     omega
    ·clear * - m d0 dt q uz wide l0 e0 e1 v0 iv r0 er bi lim src w2 wr
     omega
    ·clear * - m q uz d0 wide l0 bi lim v0 iv e0 e1 wr er src i0 dt fl
     by_cases ha:a=1
     ·omega
     have hd:=dt ha
     clear dt
     omega
  ·clear * - m l0 e1 i0 v0 iv a0 k0 bi p0 u0 u1 ua uk kw neg
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J h gg cl ie wr edge neg gr he jl band
  simp only [book_j4g128x0,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with m|m|m|m|m|m
  ·clear * - m l0 e1 v0 iv a0 bi so p0 fl u1 ua uk wr neg gg cl edge
   omega
  ·clear * - m l0 e1 v0 iv a0 b0 bi so p0 u1 wr gg cl edge
   have rr:141<=r:=by omega
   by_cases hg:G<=128 <;> omega
  ·clear * - m e1 v0 iv a0 bi so p0 u1 wr gg cl edge
   omega
  ·clear * - m l0 e1 v0 iv a0 k0 b0 bi so p0 u1 ua wr gg cl edge
   omega
  ·clear * - m l0 e1 v0 iv a0 bi p0 fl u1 wr gg cl edge
   omega
  ·clear * - m l0 e1 v0 iv a0 bi p0 fl u1 wr gg cl edge
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J M h ie kr lp miss band
  simp only [book_j4g128x0,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with m|m|m|m|m
  ·clear * - m e0 e1 v0 iv r0 a0 k0 bi so p0 u1 uk kr lp miss
   omega
  ·clear * - m e0 e1 v0 iv r0 a0 k0 bi so p0 u1 kr lp miss
   omega
  ·clear * - m e0 e1 v0 iv r0 a0 k0 bi so p0 u0 u1 ua kr lp miss
   omega
  ·clear * - m e0 e1 i0 v0 iv r0 a0 k0 er par b0 bi so p0 u1 ua ur uk pay ie kr lp
   by_cases il:i<=0 <;> by_cases wl:w<=1 <;> omega
  ·clear * - m e0 e1 v0 iv r0 a0 k0 bi so p0 fl u1 ua uk kr lp miss
   omega
 ·intro k r e w a A G c b v i p T u z L xx S J h ie rw we w2 w5 pk pb paid band
  simp only [book_j4g128x0,Line53.val,zero_mul,mul_zero,zero_add,add_zero]
  obtain ⟨l0,e0,e1,i0,v0,iv,r0,a0,k0,va,er,par,b0,bi,so,lim,p0,fl,u0,u1,ua,ur,uk,an,ae,au,pay⟩:=h
  rcases band with ⟨g,cn,m⟩|⟨g,cn,s,j,m⟩|⟨g,cn,s,j,m⟩|m
  ·rcases m with m|m|m|m|m|m|m|m|m
   ·clear * - m g cn e0 e1 v0 iv a0 bi so p0 fl u1 ua w2 ie we pk pb
    omega
   ·clear * - m g cn l0 e0 e1 v0 iv a0 bi so p0 fl u1 ua w2 we pk pb
    omega
   ·clear * - m g cn e0 e1 v0 iv a0 bi so p0 fl u1 ua w2 we pk pb
    omega
   ·clear * - m g cn l0 e0 e1 v0 iv a0 bi so p0 fl u1 ua w2 ie we pk pb
    omega
   ·clear * - m g cn e0 e1 v0 iv a0 bi so p0 fl u1 ua w2 we pk pb
    omega
   ·clear * - m g cn l0 e0 e1 i0 v0 iv a0 par b0 bi so p0 u1 ua pay w2 ie we
    rcases (show r<=88\/r=89\/r=90\/r=91\/92<=r by omega) with rr|rr|rr|rr|rr <;>
     first | omega | (by_cases up:u<=0 <;> by_cases ii:i=0 <;> omega)
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn wet e1 v0 iv bi u1 w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn uz dry e0 e1 i0 v0 iv a0 bi w2 ie we w5
     omega
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn wet l0 e1 v0 iv bi u1 w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn uz dry l0 e0 e1 i0 v0 iv a0 bi w2 ie we w5
     omega
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn wet l0 e1 i0 v0 bi so u1 w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn uz dry l0 e0 e1 i0 v0 iv a0 bi w2 ie we w5
     omega
  ·rcases m with m|m|m
   ·clear * - m g cn s j l0 e0 e1 v0 iv a0 bi so p0 u1 we
    omega
   ·clear * - m g cn s j e0 e1 v0 iv a0 bi so p0 u1 we
    omega
   ·rcases paid with wet|⟨uz,dry⟩
    ·clear * - m g cn s j wet l0 e1 v0 iv bi u1 w2 we w5
     omega
    ·simp only [uct.SH,uct.HighLimit] at dry
     clear * - m g cn s j uz dry l0 e0 e1 i0 v0 iv a0 bi w2 ie we w5
     by_cases ev:e=0 <;> by_cases ii:i=0 <;>
      first | omega | (by_cases rr:r<=171 <;> by_cases va:a<=1 <;> omega)
  ·rcases m with m|m|m
   ·clear * - m g cn s j l0 e0 e1 v0 iv a0 bi so p0 u1 we
    omega
   ·clear * - m g cn s j e0 e1 v0 iv a0 bi so p0 u1 we
    omega
   ·clear * - m g cn s j l0 e0 e1 v0 iv a0 bi fl u1 w2 we
    omega
  ·clear * - m l0 e0 e1 v0 iv a0 bi p0 fl u1 w2 we
   omega
end ProximityPrize.SubmissionBinaryLower.G34JetRules77
end
