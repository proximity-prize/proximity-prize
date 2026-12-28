import ProximityPrize.SubmissionBinaryLower.EvenWeight74
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.T60
structure HullMoving74 (i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ):Prop where
 h0:0<=i
 h1:0<=b
 h2:0<=i-b
 h3:0<=v
 h4:0<= -i-v+1
 h5:0<=i+k
 h6:0<=r
 h7:0<=e
 h8:0<= -e+1
 h9:0<=a
 h10:0<=6*i+4*k+r-2*w
 h11:0<=3*i-b-4*v+2*k-w
 h12:0<=i+f
 h13:0<=r-f
 h14:0<=i-a+2*f+1
 h15:0<=G
 h16:0<= -c+G
 h17:0<=c-G+32
 h18:0<=a-2*aa
 h19:0<= -a+2*aa+1
 h20:0<=k-r+w-16*q
 h21:0<= -k+r-w+16*q
 h22:0<= -e+f-2*ff
 h23:0<=e-f+2*ff
 h24:0<=c-64*gg
 h25:0<= -c+64*gg
 h26:0<=G-32*z
 h27:0<= -G+32*z
 h28:0<=r-f-2*d
 h29:0<= -r+f+2*d
 h30:0<=t
 h31:0<=t-2*tt
 h32:0<= -t+2*tt
 h33:0<=w-a-G+f+t+1
 vt:(0<= -v)\/(0<=v-1/\0<= -v+1/\0<=a-1/\0<= -a+1/\0<=2*k-w-4/\0<=r-1)
 br:((0<=G/\0<= -G/\0<=j/\0<= -j/\0<=2*i-2*w+a/\0<= -i-e+1/\0<=i+r-w/\0<=i+r-e-w)/\((0<=w)\/(0<=k+w))/\((0<= -v)\/(0<= -e/\0<=r-2/\0<= -w))/\((0<= -v)\/(0<=w)\/(0<=k+w-1)))\/(0<=G-32/\0<= -e+j/\0<=e-j/\0<= -i-v+e/\0<=t-d+1/\0<=i+r-w)\/(0<=G-32/\0<= -e+j/\0<=e-j/\0<= -i-v+e/\0<=t-d+1/\0<= -i-r+w-1/\0<=r+w-a-2*G/\0<= -r-w+a+2*G/\0<=i-4*v+2*r-w/\0<=5*i+4*r-2*e-5*w+4*G+2)
theorem PointEven74.uAA1 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r-f)/2-(r-f)/2%2<=t)) :
 HullMoving74 i b v k r e w a c j G f t ((k-r+w)/16) (a/2) ((G/32)/2) (f/2) ((r-f)/2) (t/2) 0 (G/32):=by
 obtain ⟨base,three,ords,fst,br⟩:=p
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - fst;omega
 ·clear * - fst;omega
 ·clear * - fst;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - three;omega
 clear three
 rcases br with ⟨hz,hj,ha,hie,hw,hew,hneg,h3⟩|⟨hg,hj,hie,hl|hh⟩
 ·left
  refine ⟨?_,hneg.imp_right (by omega),?_,?_⟩
  ·clear * - hz hj ha hie hw hew base;omega
  ·clear * - h3;omega
  ·clear * - h3;omega
 ·right;left
  clear * - hg hj hie hl h
  omega
 right;right
 clear * - hg hj hie hh h
 omega
structure HullFlat74 (i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ):Prop where
 h0:0<=i
 h1:0<=b
 h2:0<=i-b
 h3:0<=v
 h4:0<= -i-v+1
 h5:0<=i+k
 h6:0<=r
 h7:0<=e
 h8:0<= -e+1
 h9:0<=a
 h10:0<=6*i+4*k+r-2*w
 h11:0<=3*i-b-4*v+2*k-w
 h12:0<=i+f
 h13:0<=r-f
 h14:0<=i-a+2*f+1
 h15:0<=G
 h16:0<= -c+G
 h17:0<=c-G+32
 h18:0<=a-2*aa
 h19:0<= -a+2*aa+1
 h20:0<=k-r+w-16*q
 h21:0<= -k+r-w+16*q
 h22:0<= -e+f-2*ff
 h23:0<=e-f+2*ff
 h24:0<=c-64*gg
 h25:0<= -c+64*gg
 h26:0<=G-32*z
 h27:0<= -G+32*z
 h28:0<=r-f-2*d
 h29:0<= -r+f+2*d
 h30:0<= -r-w+a-2*u
 h31:0<=r+w-a+2*u
 h32:0<=r-f-4*tt
 h33:0<= -r+f+4*tt
 h34:0<= -a+t+2*aa
 h35:0<=a-t-2*aa
 vt:(0<= -v)\/(0<=v-1/\0<= -v+1/\0<=a-1/\0<= -a+1/\0<=2*k-w-4/\0<=r-1)
 br:((0<=G/\0<= -G/\0<=j/\0<= -j/\0<=2*i-2*w+a/\0<= -i-e+1/\0<=i+r-w/\0<=i+r-e-w)/\((0<=w)\/(0<=k+w))/\((0<= -v)\/(0<= -e/\0<=r-2/\0<= -w))/\((0<= -v)\/(0<=w)\/(0<=k+w-1)))\/(0<=G-32/\0<= -e+j/\0<=e-j/\0<= -i-v+e/\0<=i+r-w)\/(0<=G-32/\0<= -e+j/\0<=e-j/\0<= -i-v+e/\0<= -i-r+w-1/\0<=r+w-a-2*G/\0<= -r-w+a+2*G/\0<=i-4*v+2*r-w/\0<=5*i+4*r-2*e-5*w+4*G+2)
theorem PointEven74.uCN5 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:(a-w-r)%2=0/\(r-f)%4=0/\t=a%2) :
 HullFlat74 i b v k r e w a c j G f t ((k-r+w)/16) (a/2) ((G/32)/2) (f/2) ((r-f)/2) ((r-f)/4) ((a-w-r)/2) (G/32):=by
 obtain ⟨base,three,ords,fst,br⟩:=p
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - base;omega
 ·clear * - fst;omega
 ·clear * - fst;omega
 ·clear * - fst;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - ords fst h;omega
 ·clear * - three;omega
 clear three
 rcases br with ⟨hz,hj,ha,hie,hw,hew,hneg,h3⟩|⟨hg,hj,hie,hl|hh⟩
 ·left
  refine ⟨?_,hneg.imp_right (by omega),?_,?_⟩
  ·clear * - hz hj ha hie hw hew base;omega
  ·clear * - h3;omega
  ·clear * - h3;omega
 ·right;left
  clear * - hg hj hie hl h
  omega
 right;right
 clear * - hg hj hie hh h
 omega
private theorem a7 (i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ) {cs:List FQ.C} (h:FQ.YKv 21 cs=true) (idx:Nat):
 FQ.ApplyRows [i,b,v,k,r,e,w,a,c,j,G,f,t,q,aa,gg,ff,d,tt,u,z] (FQ.getC cs idx).rs:=
 FQ.YKD _ 21 cs h idx rfl
private theorem uit (w:ℤ):(0<= -w-1)\/(0<=w):=by omega
private theorem udm (w:ℤ):(0<= -w)\/(0<=w-1):=by omega
private theorem bF (w:ℤ):(0<= -w+1)\/(0<=w-2):=by omega
private theorem cN (w:ℤ):(0<= -w+2)\/(0<=w-3):=by omega
private theorem io (w:ℤ):(0<= -w+3)\/(0<=w-4):=by omega
private theorem hN (w:ℤ):(0<= -w+4)\/(0<=w-5):=by omega
private theorem go (w:ℤ):(0<= -w+5)\/(0<=w-6):=by omega
private theorem gp (w:ℤ):(0<= -w+7)\/(0<=w-8):=by omega
private theorem fN (w:ℤ):(0<= -w+8)\/(0<=w-9):=by omega
private theorem i1 (w:ℤ):(0<= -w+9)\/(0<=w-10):=by omega
private theorem gq (w:ℤ):(0<= -w+10)\/(0<=w-11):=by omega
private theorem gr (w:ℤ):(0<= -w+11)\/(0<=w-12):=by omega
private theorem g8 (w:ℤ):(0<= -w+12)\/(0<=w-13):=by omega
private theorem g9 (w:ℤ):(0<= -w+13)\/(0<=w-14):=by omega
private theorem gb (w:ℤ):(0<= -w+14)\/(0<=w-15):=by omega
private theorem ure (w:ℤ):(0<= -w+15)\/(0<=w-16):=by omega
private theorem ip (w:ℤ):(0<= -w+16)\/(0<=w-17):=by omega
private theorem iu (w:ℤ):(0<= -w+29)\/(0<=w-30):=by omega
private theorem iy (w:ℤ):(0<= -w+30)\/(0<=w-31):=by omega
private theorem gx (w:ℤ):(0<= -w+31)\/(0<=w-32):=by omega
private theorem gy (w:ℤ):(0<= -w+32)\/(0<=w-33):=by omega
private theorem gz (w:ℤ):(0<= -w+38)\/(0<=w-39):=by omega
private theorem gB (w:ℤ):(0<= -w+39)\/(0<=w-40):=by omega
private def bH:FQ.R:=.le (.k 0) (.v 10)
private def ak:FQ.R:=.le (.k 0) (.add (.sub (.v 8) (.v 10)) (.k 32))
private def aS:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.mul 64 (.v 15)))
private def ew:FQ.R:=.le (.k 0) (.sub (.neg (.v 15)) (.k 1))
private def aK:FQ.R:=.le (.k 0) (.v 0)
private def ai:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 1))
private def cg:FQ.R:=.le (.k 0) (.add (.v 0) (.v 3))
private def cQ:FQ.R:=.le (.k 0) (.v 4)
private def aj:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 3 (.v 0)) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.v 6))
private def bM:FQ.R:=.le (.k 0) (.add (.v 0) (.v 11))
private def aG:FQ.R:=.le (.k 0) (.sub (.v 8) (.mul 64 (.v 15)))
private def ch:FQ.R:=.le (.k 0) (.v 12)
private def bN:FQ.R:=.le (.k 0) (.neg (.v 10))
private def cO:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.v 4)) (.v 5)) (.v 6))
private def aW:FQ.R:=.le (.k 0) (.neg (.v 2))
private def bf:FQ.R:=.le (.k 0) (.v 15)
private def aU:FQ.R:=.le (.k 0) (.neg (.v 14))
private def bq:FQ.R:=.lt (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 41852423 (.v 1))) (.mul 73778485 (.v 2))) (.mul 30609576 (.v 3))) (.mul 18914689 (.v 4))) (.mul 9897803 (.v 5))) (.mul 22842762 (.v 6))) (.mul 6800069 (.v 8))) (.mul 10492696 (.v 10))) (.mul 10590105 (.v 11))) (.mul 10590105 (.v 12))) (.mul 13776892 (.v 14))) (.k 0)
private def a8:FQ.R:=.le (.k 0) (.v 2)
private def aM:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 11))
private def aI:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 0) (.v 7)) (.mul 2 (.v 11))) (.k 1))
private def a9:FQ.R:=.le (.k 0) (.sub (.v 7) (.mul 2 (.v 14)))
private def ab:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 3)) (.v 4)) (.v 6)) (.mul 16 (.v 13)))
private def av:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.v 6) (.v 7)) (.v 10)) (.v 11)) (.v 12)) (.k 1))
private def b9:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 1))
private def aw:FQ.R:=.le (.k 0) (.neg (.v 13))
private def bA:FQ.R:=.le (.k 0) (.neg (.v 5))
private def bC:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 1))
private def aP:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.mul 16 (.v 13)))
private def bG:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.v 4)) (.v 6))
private def cw:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 1))
private def cH:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private def cW:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.k 1))
private def cx:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.k 1))
private def fQ:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 2))
private def cy:FQ.R:=.le (.k 0) (.neg (.v 6))
private def al:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.k 1))
private def aF:FQ.R:=.le (.k 0) (.add (.sub (.v 5) (.v 11)) (.mul 2 (.v 16)))
private def aq:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.mul 2 (.v 17)))
private def bj:FQ.R:=.le (.k 0) (.sub (.neg (.v 16)) (.k 1))
private def bJ:FQ.R:=.le (.k 0) (.neg (.v 17))
private def aD:FQ.R:=.le (.k 0) (.v 7)
private def aT:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.mul 2 (.v 17)))
private def ao:FQ.R:=.le (.k 0) (.sub (.v 10) (.k 32))
private def cm:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 1))
private def am:FQ.R:=.le (.k 0) (.add (.sub (.v 12) (.v 17)) (.k 1))
private def aX:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.mul 2 (.v 18)))
private def cP:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.k 14))
private def a_:FQ.R:=.le (.k 0) (.neg (.v 16))
private def aB:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.v 11)) (.mul 2 (.v 16)))
private def bl:FQ.R:=.le (.k 0) (.sub (.v 16) (.k 1))
private def bx:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.k 15))
private def aV:FQ.R:=.le (.k 0) (.v 5)
private def aN:FQ.R:=.le (.k 0) (.sub (.v 12) (.mul 2 (.v 18)))
private def bI:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 15))
private def aJ:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 0)) (.v 2)) (.v 5))
private def bB:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 16))
private def aL:FQ.R:=.le (.k 0) (.neg (.v 15))
private def bo:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 10))
private def b7:FQ.R:=.le (.k 0) (.sub (.v 15) (.k 1))
private def aR:FQ.R:=.le (.k 0) (.v 16)
private def eA:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 1))
private def bQ:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.k 1))
private def cF:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 2))
private def eh:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 1))
private def hK:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 1))
private def aA:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 4) (.v 6)) (.v 7)) (.mul 2 (.v 10)))
private def aO:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.k 2))
private def ef:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 13))
private def fW:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 14))
private def ei:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 12))
private def gD:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 11))
private def g6:FQ.R:=.le (.k 0) (.add (.neg (.v 16)) (.k 1))
private def eK:FQ.R:=.le (.k 0) (.sub (.v 16) (.k 2))
private def eB:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 12))
private def gK:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.k 5))
private def fi:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 6))
private def bu:FQ.R:=.le (.k 0) (.v 1)
private def ap:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 0)) (.v 2)) (.k 1))
private def bV:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 0)) (.v 4)) (.v 6)) (.k 1))
private def eC:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.k 1))
private def bK:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 13))
private def gN:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.k 38))
private def eD:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 2))
private def bW:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 7)) (.mul 2 (.v 14))) (.k 1))
private def bD:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 6)) (.v 7)) (.mul 2 (.v 10)))
private def gS:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 39))
private def gT:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.k 39))
private def gV:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 40))
private def bm:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 0) (.mul 4 (.v 2))) (.mul 2 (.v 4))) (.v 6))
private def bP:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 3))
private def cZ:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 10))
private def bE:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.mul 5 (.v 0)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 5 (.v 6))) (.mul 4 (.v 10))) (.k 2))
private def hO:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.k 4))
private def hP:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 5))
private def el:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 11))
private def fk:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 31))
private def eL:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 32))
private def cB:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.k 8))
private def g7:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 9))
private def bL:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 0)) (.v 5)) (.k 1))
private def aQ:FQ.R:=.lt (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 54475607 (.v 1))) (.mul 88502303 (.v 2))) (.mul 32246323 (.v 3))) (.mul 18460210 (.v 4))) (.mul 6443582 (.v 5))) (.mul 19576194 (.v 6))) (.mul 6786479 (.v 8))) (.mul 18236899 (.v 10))) (.mul 18306049 (.v 11))) (.mul 18306049 (.v 12))) (.mul 24351248 (.v 14))) (.k 0)
private def fo:FQ.R:=.le (.k 0) (.neg (.v 18))
private def be:FQ.R:=.le (.k 0) (.neg (.v 0))
private def bO:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 1))
private def eF:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 1))
private def cq:FQ.R:=.le (.k 0) (.sub (.neg (.v 13)) (.k 1))
private def eg:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.k 1))
private def cv:FQ.R:=.le (.k 0) (.v 13)
private def eH:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 2))
private def gW:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 1))
private def hx:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 2))
private def hB:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.k 13))
private def hQ:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.k 12))
private def hR:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 13))
private def gh:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 14))
private def fs:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.mul 32 (.v 20)))
private def ft:FQ.R:=.le (.k 0) (.add (.neg (.v 20)) (.k 2))
private def bZ:FQ.R:=.le (.k 0) (.sub (.v 10) (.mul 32 (.v 20)))
private def c9:FQ.R:=.le (.k 0) (.sub (.v 20) (.k 3))
private def fu:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.k 7))
private def fv:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 32))
private def eo:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 8))
private def ep:FQ.R:=.le (.k 0) (.add (.neg (.v 15)) (.k 1))
private def fz:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 33))
private def es:FQ.R:=.le (.k 0) (.sub (.v 15) (.k 2))
private def hS:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 6 (.v 0)) (.mul 4 (.v 3))) (.v 4)) (.mul 2 (.v 6)))
private def bt:FQ.R:=.le (.k 0) (.neg (.v 9))
private def aC:FQ.R:=.lt (.sub (.add (.add (.sub (.sub (.add (.sub (.sub (.add (.add (.add (.sub (.mul 100000000 (.v 0)) (.mul 56564734 (.v 1))) (.mul 100000000 (.v 2))) (.mul 44693814 (.v 3))) (.mul 26816288 (.v 4))) (.mul 24520084 (.v 5))) (.mul 34081441 (.v 6))) (.mul 7161387 (.v 8))) (.mul 1245188 (.v 9))) (.mul 10197310 (.v 10))) (.mul 10404842 (.v 11))) (.mul 10404842 (.v 12))) (.mul 20809684 (.v 14))) (.k 0)
private def gi:FQ.R:=.le (.k 0) (.add (.sub (.mul 2 (.v 0)) (.mul 2 (.v 6))) (.v 7))
private def hT:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.k 2))
private def hU:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 3))
private def aH:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 9))
private def cT:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.k 2))
private def cU:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 3))
private def fD:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.k 16))
private def i2:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.k 3))
private def i3:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 4))
private def hC:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 17))
private def i4:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 30))
private def i5:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 29))
private def i6:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 30))
private def i7:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 31))
private def ba:FQ.R:=.lt (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 48680213 (.v 1))) (.mul 51524029 (.v 2))) (.mul 28583737 (.v 3))) (.mul 16544327 (.v 4))) (.mul 5464633 (.v 5))) (.mul 20516770 (.v 6))) (.mul 6511679 (.v 8))) (.mul 10506138 (.v 10))) (.mul 10572848 (.v 11))) (.mul 10572848 (.v 12))) (.mul 11700076 (.v 14))) (.k 0)
private def hE:FQ.R:=.le (.k 0) (.add (.neg (.v 16)) (.k 2))
private def hI:FQ.R:=.le (.k 0) (.sub (.v 16) (.k 3))
private def hV:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 9))
private def hW:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 10))
private def aZ:FQ.R:=.lt (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 49922026 (.v 1))) (.mul 65455925 (.v 2))) (.mul 30137944 (.v 3))) (.mul 17252157 (.v 4))) (.mul 8740360 (.v 5))) (.mul 22102794 (.v 6))) (.mul 6493428 (.v 8))) (.mul 9592586 (.v 10))) (.mul 9649489 (.v 11))) (.mul 9649489 (.v 12))) (.mul 11859514 (.v 14))) (.k 0)
private def hJ:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 3)) (.v 6)) (.k 4))
private def aY:FQ.R:=.lt (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 51768206 (.v 1))) (.mul 64728014 (.v 2))) (.mul 29585629 (.v 3))) (.mul 17102110 (.v 4))) (.mul 7497531 (.v 5))) (.mul 21547848 (.v 6))) (.mul 6517487 (.v 8))) (.mul 10079672 (.v 10))) (.mul 10099577 (.v 11))) (.mul 10099577 (.v 12))) (.mul 10653042 (.v 14))) (.k 0)
private def i8:FQ.R:=.le (.k 0) (.sub (.neg (.v 14)) (.k 1))
private def fH:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 4) (.v 6)) (.v 7)) (.mul 2 (.v 19)))
private def gl:FQ.R:=.le (.k 0) (.neg (.v 19))
private def ci:FQ.R:=.le (.k 0) (.sub (.sub (.v 7) (.v 12)) (.mul 2 (.v 14)))
private def eJ:FQ.R:=.le (.k 0) (.v 14)
private def cj:FQ.R:=.lt (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 67076932 (.v 1))) (.mul 65015083 (.v 2))) (.mul 27532732 (.v 3))) (.mul 16636448 (.v 4))) (.mul 5830820 (.v 5))) (.mul 22467268 (.v 6))) (.mul 7146023 (.v 8))) (.mul 100000000 (.v 9))) (.mul 8536639 (.v 10))) (.mul 38338361 (.v 12))) (.mul 23323278 (.v 14))) (.k 0)
private def i9:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.mul 4 (.v 18)))
private def hY:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.mul 4 (.v 18)))
private def gm:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 4)) (.v 6)) (.v 7)) (.mul 2 (.v 19)))
private def hZ:FQ.R:=.le (.k 0) (.sub (.v 19) (.k 1))
private def ij:FQ.R:=.le (.k 0) (.sub (.neg (.v 19)) (.k 1))
private def i0:FQ.R:=.le (.k 0) (.v 19)
private def il:FQ.R:=.le (.k 0) (.v 6)
private def im:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.v 6)) (.k 1))
private theorem eM:FQ.YKv 21 [
 ⟨[bH,ak,aS,ew],[1,1,1,64]⟩,
 ⟨[aK,ai,cg,cQ,aj,bM,aG,ch,bN,cO,aW,bf,aU,bq],[7050093,28907464,4719658,9016886,12944959,10590105,6800069,10590105,10492696,9897803,21998649,435204416,13776892,1]⟩,
 ⟨[aK,ai,a8,aj,aM,aI,bH,a9,ab,aG,av,bf,b9,aw,bA,bq],[24075927,41009884,23222878,42694962,13658606,6829303,194818,28009513,24170772,13600138,21180210,870408832,28465242,386732352,19795606,2]⟩,
 ⟨[aK,ai,cg,aj,bH,a9,aG,av,cO,aW,bf,b9,bC,bq],[8623312,27334245,1573220,14518178,97409,10590105,6800069,10590105,18914689,15705773,435204416,7403318,9016886,1]⟩,
 ⟨[aK,ai,aj,aM,aI,a9,aP,aG,ch,bN,bG,cO,aW,bf,cw,bq],[4921653,34737563,7114860,3186787,6888446,6888446,16379856,6800069,10590105,10492696,22209955,9897803,45319045,435204416,262077696,1]⟩,
 ⟨[cH,aW],[1,1]⟩,
 ⟨[bH,ak,aS,ew],[1,1,1,64]⟩,
 ⟨[aK,ai,aj,aI,a9,aG,ch,bN,cW,cx,bA,fQ,cy,bf,bq],[44485897,53095270,30609576,10590105,13776892,13600138,21180210,20985392,25118666,3186787,19795606,37829378,15075948,870408832,2]⟩,
 ⟨[cQ,al,aF,aq,bj,bJ],[1,1,1,1,2,2]⟩,
 ⟨[ai,a8,al,aD,aj,aI,ak,a9,ab,aF,aT,av,ao,bj,aw,cm,bq],[20504942,11611439,33973730,19154274,21347481,15452615,6800069,6888446,12085386,24075927,6829303,10590105,6897478,48151854,193366176,13658606,1]⟩,
 ⟨[ai,al,aD,aj,aI,ak,a9,aP,aF,aq,av,am,bG,aW,bj,cw,bq],[37680462,16798210,1978754,4171961,5174573,6800069,6888446,22265654,6900407,3448739,3692627,6897478,44629082,57090641,13800814,356250464,1]⟩,
 ⟨[aK,ai,a8,al,aD,aj,ak,a9,ab,aF,aX,av,ao,aw,cP,a_,bq],[17246624,34180581,50540090,40283515,27891227,49524265,13600138,13776892,37829378,20487909,20487909,41668119,34282865,605270048,40975818,40975818,2]⟩]=true:=by decide +kernel
private theorem eN:FQ.YKv 21 [
 ⟨[aK,ai,a8,al,aD,aj,aM,ak,a9,ab,aB,av,ao,aw,bl,bq],[15452615,20504942,11611439,3068500,3701659,21347481,6829303,6800069,6888446,12085386,6829303,10590105,6897478,193366176,13658606,1]⟩,
 ⟨[aK,ai,a8,aD,aj,ak,a9,ab,aF,aX,av,ao,aw,bA,bx,a_,bq],[17246624,34180581,50540090,27891227,49524265,13600138,13776892,37829378,20487909,20487909,41668119,34282865,605270048,40283515,40975818,40975818,2]⟩,
 ⟨[aK,ai,a8,aV,aj,aM,ak,a9,ab,aB,aN,av,ao,aw,bI,bl,bq],[53761163,65216485,20027681,9302795,60340784,27891227,20400207,20665338,28852840,38996204,11104977,20665338,9587457,461645440,22209954,77992408,3]⟩,
 ⟨[ai,cg,aj,bM,ak,ab,aS,aN,aJ,aW,aw,bA,bB,aU,aL,bq],[37924350,41668119,3928073,10590105,10492696,18914689,3692627,10590105,1966793,56099400,302635024,11864596,21180210,13776892,236328128,1]⟩,
 ⟨[aK,ai,cg,aD,aj,bo,ab,aG,av,aW,aw,bA,aU,b7,bq],[8623312,27334245,20487909,10590105,14518178,97409,18914689,6897478,10590105,15705773,302635024,9897803,13776892,441438592,1]⟩,
 ⟨[aK,ai,a8,aj,aM,aI,ak,a9,ab,av,ao,aw,bA,b9,bq],[24075927,41009884,23222878,42694962,13658606,6829303,13600138,28009513,24170772,21180210,13794956,386732352,19795606,28465242,2]⟩,
 ⟨[aK,ai,cg,aM,ak,aB,aS,aN,aW,aR,bI,bC,aU,aL,cy,bq],[27538001,41852423,30609576,18914689,10492696,29504794,3692627,10590105,73778485,59009588,21180210,19606991,13776892,236328128,22842762,1]⟩,
 ⟨[aK,ai,a8,aj,ak,ab,aB,aS,aN,aR,aw,bI,bC,aU,aL,eA,bq],[17246624,34180581,50540090,49524265,20985392,37829378,21180210,7385254,21180210,42360420,605270048,42360420,1384604,27553784,472656256,41668119,2]⟩,
 ⟨[aK,ai,a8,al,aD,aj,aM,bo,ab,aB,aG,av,aR,aw,aU,b7,bq],[15452615,20504942,11611439,3068500,10590105,21347481,6829303,97409,12085386,6829303,6897478,10590105,13658606,193366176,13776892,441438592,1]⟩,
 ⟨[aK,ai,a8,al,aj,aM,ak,a9,ab,aX,av,ao,aw,b9,bx,bq],[63604469,95695407,85374407,49489015,113566708,20487909,34000345,73438434,74085536,20487909,73438434,54975299,1185368576,77992408,40975818,5]⟩,
 ⟨[aK,ai,a8,aj,aM,ak,a9,ab,aB,aN,av,aR,aw,bC,bB,bQ,bq],[60152801,68412304,7244405,57144965,34282865,20400207,11077881,22461202,54975299,20692434,11077881,109950598,359379232,25281890,41384868,19174914,3]⟩,
 ⟨[aK,ai,a8,al,aj,aM,aI,ak,a9,ab,av,ao,aw,cF,bq],[24075927,41009884,23222878,19795606,42694962,13658606,6829303,13600138,28009513,24170772,21180210,13794956,386732352,28465242,2]⟩]=true:=by decide +kernel
private theorem eQ:FQ.YKv 21 [
 ⟨[aK,ai,al,aj,aI,ak,a9,aP,aq,av,ao,am,bG,aW,cw,bq],[14764959,104212689,29693409,21344580,3701659,20400207,20665338,49139568,7403318,16963679,5885798,14806636,113286953,135957135,786233088,3]⟩,
 ⟨[aK,ai,al,aj,ak,a9,ab,av,ao,cH,eh,hK,aw,bq],[15452615,20504942,9897803,21347481,6800069,6888446,12085386,10590105,6897478,11611439,3701659,6829303,193366176,1]⟩,
 ⟨[aK,ai,al,aj,aI,ak,a9,aP,aq,av,am,bG,cW,cx,cw,bq],[6900407,75360924,19795606,8343922,3448739,13600138,13776892,44531308,6897478,7385254,13794956,89258164,114181282,2942899,712500928,2]⟩,
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,bj,ef,bq],[119188476,131150479,65216485,41852423,6800069,6888446,53095270,95695407,106285512,140517235,25557269,10590105,72104931,849524320,191390814,201980919,1]⟩,
 ⟨[ai,al,aj,bM,aI,ak,a9,ab,aF,aT,aJ,am,aA,aO,bj,fW,bq],[140517235,89480132,110597303,97719759,30252795,40800414,41330676,37537150,29811616,64873103,281698,63540630,11077881,600594400,59623232,193286836,6]⟩,
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,ei,a_,bq],[119188476,131150479,65216485,41852423,6800069,6888446,53095270,95695407,106285512,140517235,25557269,10590105,72104931,849524320,201980919,191390814,1]⟩,
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,gD,g6,bq],[119188476,131150479,65216485,41852423,6800069,6888446,53095270,95695407,106285512,140517235,25557269,10590105,72104931,849524320,201980919,191390814,1]⟩,
 ⟨[aK,ai,a8,al,aD,aj,ak,a9,ab,aB,aq,ao,am,aA,aO,eK,bq],[148389148,201980919,128388394,46027505,46222093,216543311,68000690,68884460,126990862,52950525,52950525,193286836,105901050,115106553,2031853792,105901050,10]⟩,
 ⟨[aX,am,eB,gK],[1,1,1,2]⟩,
 ⟨[aK,ai,a8,aV,aj,ak,a9,ab,aB,aT,aN,ao,aA,aO,bl,eB,fi,bq],[53761163,65216485,20027681,9302795,60340784,20400207,20665338,28852840,38996204,7225889,31770315,30252795,20665338,461645440,77992408,14451778,63540630,3]⟩,
 ⟨[bu,a8,ap,aD,aj,ab,ao,bV,aA,eC],[2,9,1,1,2,4,2,5,1,64]⟩,
 ⟨[aK,ai,aj,ak,aP,aB,aS,aT,aJ,am,aR,bK,aU,aL,gN,eD,bq],[61240308,30071464,11780959,10492696,7047658,36552452,3692627,25962347,26654649,10590105,73104904,62514799,13776892,236328128,18109461,112762528,1]⟩]=true:=by decide +kernel
private theorem eR:FQ.YKv 21 [
 ⟨[bu,a8,aj,ak,bW,ab,aB,aS,aT,aJ,bD,aO,aR,bK,aU,aL,gS],[1,7,1,10,5,2,3,10,3,3,5,32,6,6,10,640,8]⟩,
 ⟨[bu,a8,ap,aD,aj,bo,ab,aG,bV,aA,aO,b7],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[a8,aI,a9,aF,aJ,b9,bA,a_],[1,1,1,2,1,2,3,4]⟩,
 ⟨[aK,ai,a8,aV,aj,ak,a9,ab,aB,aT,ao,am,aA,aO,bK,bl,bq],[53761163,65216485,20027681,9302795,60340784,20400207,20665338,28852840,38996204,7225889,30252795,31770315,20665338,461645440,46222093,77992408,3]⟩,
 ⟨[bu,a8,ap,aj,a9,ab,ao,bV,aA,b9,eC],[2,9,1,2,1,4,2,5,1,2,64]⟩,
 ⟨[aK,ai,ak,aP,aB,aS,aT,am,aR,bK,bC,bQ,aW,aL,gT,eD,bq],[58147577,41852423,10492696,30609576,60114370,3692627,49524265,10590105,120228740,109638635,50216567,13776892,73778485,236328128,53452338,489753216,1]⟩,
 ⟨[a8,al,aj,ak,bW,ab,aB,aS,aJ,am,bD,aO,aR,bK,bQ,aL,gV,bq],[119188476,24864967,41852423,78853858,34180581,53095270,10590105,72053789,25557269,10590105,34180581,849524320,21180210,10590105,82138054,4611442496,106285512,1]⟩,
 ⟨[bu,a8,ap,aj,bo,a9,ab,aG,bV,aA,aO,b9,b7],[2,9,1,2,2,1,4,2,5,1,64,2,128]⟩,
 ⟨[a9,b9,cx],[1,2,1]⟩,
 ⟨[aK,ai,a8,al,aj,aI,ak,a9,ab,aq,ao,am,aA,aO,cF,bq],[243827771,403961838,256776788,197956060,433086622,52950525,136001380,283163631,253981724,105901050,386573672,211802100,230213106,4063707584,290789422,20]⟩,
 ⟨[ai,a8,ap,al,ak,a9,aP,aF,aq,ao,am,aA,bm,bP,cZ,a_,bq],[41852423,169777858,2193207,77353447,6800069,6888446,30609576,67455644,78045749,10084265,10590105,6888446,60340784,489753216,145501393,134911288,1]⟩,
 ⟨[ai,aV,ak,a9,aP,aS,aq,aX,aJ,am,aA,bm,bE,bP,aL,aW,hO,bq],[125557269,31182614,125058700,20665338,91828728,104658493,31770315,31770315,6579621,63540630,20665338,12383242,33727822,1469259648,6698143552,165222866,63540630,3]⟩]=true:=by decide +kernel
private theorem eT:FQ.YKv 21 [
 ⟨[ai,aV,ak,a9,aP,aB,aS,aq,aN,aJ,aA,bE,bP,aL,aW,cZ,bl,hP,bq],[209262115,84993002,224942156,34442230,153047880,24766484,190941811,28184041,52950525,10966035,34442230,60340784,2448766080,12220275904,357926390,56368082,49532968,105901050,5]⟩,
 ⟨[ai,aV,aI,ak,a9,aP,aS,aT,aJ,am,bD,bE,bP,aL,aW,el,bq],[41852423,2138710,24766484,74708212,6888446,30609576,67908143,38942863,2193207,10590105,17878038,7114860,489753216,4346121152,71585278,88475831,1]⟩,
 ⟨[aK,ai,al,aI,ak,a9,aP,aS,aq,am,bD,bm,bP,aL,cH,cx,bq],[232913987,502229076,118773636,31770315,542595220,82661352,367314912,460994392,63540630,127081260,208341434,433086622,5877038592,29503641088,847004668,259232471,12]⟩,
 ⟨[ai,a8,al,aj,bM,aI,ak,a9,aF,aG,aq,am,aA,bm,b7,bj,bq],[159285810,178625726,152412167,91828728,78669486,23063089,26421002,41330676,93025349,14379412,31770315,63540630,18267587,63495431,920282368,186050698,6]⟩,
 ⟨[aK,ai,al,aD,aj,ak,a9,aG,aq,am,aA,bm,bE,b7,fk,bq],[325868674,955714860,135334762,146148242,550972368,31444752,247984056,213357732,381243780,381243780,394132298,113033997,110493073,13654894848,381243780,36]⟩,
 ⟨[aK,ai,a8,aV,aj,aI,a9,ab,aB,aG,aT,am,aA,b7,aR,eL,cB,bq],[52119065,66858583,13459289,7660697,58698686,4926294,20665338,25568644,37354106,20400207,15436379,31770315,15739044,1305613248,74708212,62643073,409098304,3]⟩,
 ⟨[aK,ai,a8,aV,aj,ak,a9,aP,aB,aq,am,aA,bm,bE,aR,g7,bq],[48851471,109785393,7658912,1757528,57624299,27200276,27553784,7189706,21180210,21180210,42360420,27553784,18068914,10084265,42360420,115035296,4]⟩,
 ⟨[bH,ak,aS,ew],[1,1,1,64]⟩,
 ⟨[bM,aF,bL,bj],[1,1,1,2]⟩,
 ⟨[aK,ai,cQ,aV,aj,ab,aB,aG,ch,bN,aW,aw,bf,aU,aR,aQ],[32928145,111604304,48474565,74248893,51822517,6906065,54918147,20359437,54918147,54710697,58216841,110497040,1303003968,73053744,109836294,3]⟩,
 ⟨[ai,cg,bH,a9,aF,aG,aq,aX,av,cO,aW,bf,b9,fo,a_,bJ,be,aQ],[54475607,32246323,24972942,43209841,69229617,6786479,44325825,24903792,43209841,62786035,88502303,434334656,62068434,49807584,138459234,88651650,49507965,1]⟩,
 ⟨[a8,aj,bH,a9,ab,aF,aG,aq,aX,av,bL,aw,bf,b9,fo,a_,bJ,bO,aQ],[129400125,54475607,93367405,111604304,76704891,151542936,6786479,58244681,93298255,111604304,145099354,1227278256,434334656,198857360,186596510,303085872,116489362,81672533,1]⟩]=true:=by decide +kernel
private theorem eU:FQ.YKv 21 [
 ⟨[ai,ap,aV,aj,aI,a9,ab,aG,aT,ch,bN,aW,aw,bf,b9,cm,aQ],[111604304,18768211,19330746,51822517,51696356,51696356,6906065,20359437,48474565,54918147,54710697,39448630,110497040,1303003968,30338968,96949130,3]⟩,
 ⟨[aK,ai,aV,aj,aM,a9,ab,aB,aG,ch,av,bN,aW,aw,bf,bl,aQ],[8576897,99428680,61845338,63998141,24123317,36526872,31257313,42514592,20359437,18391275,36526872,18183825,9514345,500117008,1303003968,85029184,3]⟩,
 ⟨[ai,ap,cQ,aV,aj,aM,aI,a9,ab,aG,aN,bN,aW,aw,bf,eF,aQ],[111604304,3598727,30338968,19330746,51822517,18135597,36526872,36526872,6906065,20359437,54918147,54710697,54618114,110497040,1303003968,109836294,3]⟩,
 ⟨[ai,ap,aV,aj,aM,aI,ak,a9,aP,ch,bN,bG,aW,cw,aQ],[47314424,11312565,6443582,7161183,6045199,12175624,6786479,12175624,17923957,18306049,11450420,30338968,48545006,286783312,1]⟩,
 ⟨[cH,aW],[1,1]⟩,
 ⟨[bH,ak,aS,ew],[1,1,1,64]⟩,
 ⟨[aK,ai,aV,aj,aI,a9,aG,ch,bN,cW,cx,fQ,cy,bf,aQ],[8250091,76704891,12887164,32246323,18306049,24351248,13572958,36612098,36473798,48019314,6045199,36920420,6906065,868669312,2]⟩,
 ⟨[aD,aF,aq,aX,av,ao,bG,bx,a_,be,bJ,bA],[1,2,1,1,1,1,1,2,4,1,2,2]⟩,
 ⟨[al,bM,aF,be,bj],[1,1,1,1,2]⟩,
 ⟨[al,aD,aF,aq,aX,av,ao,bG,a_,be,bJ,cP],[2,1,2,1,1,1,1,1,4,1,2,2]⟩,
 ⟨[aK,ai,aj,aM,ak,ab,aB,aS,aN,aW,aw,bC,aR,bI,aU,aL,aQ],[32928145,111604304,51822517,48474565,54710697,6906065,103392712,34351260,54918147,58216841,110497040,122723458,206785424,109836294,73053744,2198480640,3]⟩,
 ⟨[al,aD,bo,aF,aG,aq,aX,av,bG,bx,a_,be,bJ,b7],[2,1,1,2,1,1,1,1,1,2,4,1,2,64]⟩]=true:=by decide +kernel
private theorem eV:FQ.YKv 21 [
 ⟨[al,a9,aF,aq,aX,av,ao,bG,bx,a_,be,bJ,b9],[2,1,2,1,1,1,1,1,2,4,1,2,2]⟩,
 ⟨[ai,a8,aD,aj,bM,ak,a9,ab,aF,aX,av,ao,aw,a_,be,cP,aQ],[58244681,25821526,24123317,50706533,1024697,13572958,24351248,36920420,12887164,11862467,48474565,25573725,590726720,25774328,11388977,23724934,2]⟩,
 ⟨[ai,a8,aV,aD,aj,ak,ab,aF,aX,av,ao,bx,a_,be,aU,cq,aQ],[58244681,25821526,1024697,48474565,50706533,13572958,36920420,11862467,11862467,48474565,25573725,23724934,23724934,10364280,48702496,590726720,2]⟩,
 ⟨[aK,ai,aV,aD,ak,aP,aT,aX,av,ao,aW,bx,cm,aU,eg,cv,aQ],[45524393,54475607,6443582,69012582,6786479,32246323,50706533,50706533,69012582,57562162,88502303,101413066,101413066,24351248,120835099,515941168,1]⟩,
 ⟨[ai,a8,aj,bM,ak,ab,aF,aS,aN,aw,a_,be,bI,aU,aL,eH,aQ],[58244681,25821526,50706533,49499262,36473798,36920420,12887164,22900840,36612098,590726720,25774328,59863542,73224196,48702496,1465653760,48474565,2]⟩,
 ⟨[ai,a8,aD,aj,bM,bo,ab,aF,aG,aX,av,aw,bx,a_,be,aU,b7,aQ],[58244681,25821526,48474565,50706533,1024697,12000767,36920420,12887164,25573725,11862467,48474565,590726720,23724934,25774328,11388977,48702496,1636718400,2]⟩,
 ⟨[ai,a8,aj,aI,ak,a9,ab,aF,aX,av,ao,aw,bx,a_,be,b9,aQ],[116489362,51643052,101413066,1024697,27145916,97973827,73840840,25774328,23724934,96949130,51147450,1181453440,47449868,51548656,21753257,98542662,4]⟩,
 ⟨[bu,a8,ap,al,aD,aj,ab,aF,aq,aX,av,ao,aw,bx,bj,gW],[1,7,3,5,3,1,2,5,2,3,3,3,32,6,10,4]⟩,
 ⟨[ai,a8,aD,aj,bM,ak,a9,ab,aT,av,ao,aJ,aw,bO,hx,aQ],[93298255,34338101,18391275,70128566,11862467,20359437,36526872,43518163,11862467,54918147,20566887,19330746,696290608,3784326,23724934,3]⟩,
 ⟨[bu,a8,ap,al,aD,aj,ab,aF,aq,aX,av,ao,aw,a_,cP,bJ],[1,7,3,5,3,1,2,5,2,3,3,3,32,10,6,4]⟩,
 ⟨[ai,a8,aD,aj,ak,a9,ab,aB,aT,av,ao,aJ,aw,bO,aR,cm,aQ],[93298255,46200568,18391275,70128566,20359437,36526872,43518163,11862467,11862467,54918147,20566887,31193213,696290608,27509260,23724934,23724934,3]⟩,
 ⟨[ai,a8,aj,aM,ak,a9,ab,aB,aN,av,ao,aJ,aw,bO,aR,bI,aQ],[99428680,52330993,63998141,24123317,20359437,36526872,31257313,42514592,18391275,36526872,2175612,61845338,500117008,70422235,85029184,36782550,3]⟩]=true:=by decide +kernel
private theorem eW:FQ.YKv 21 [
 ⟨[ai,a8,aV,aD,aj,ak,a9,ab,aF,aX,av,ao,aw,hB,g6,be,aQ],[58244681,25821526,1024697,24123317,50706533,13572958,24351248,36920420,11862467,11862467,48474565,25573725,590726720,23724934,23724934,10364280,2]⟩,
 ⟨[ai,a8,aD,aj,aM,ak,a9,ab,aB,av,ao,aJ,aw,bl,bO,aQ],[93298255,46200568,18391275,70128566,11862467,20359437,36526872,43518163,11862467,54918147,20566887,31193213,696290608,23724934,27509260,3]⟩,
 ⟨[ai,a8,aV,aD,aj,aM,ak,a9,ab,aX,av,ao,aJ,aw,hQ,aQ],[151542936,54877114,18169677,42514592,120835099,11862467,33932395,60878120,80438583,11862467,103392712,46140612,14048233,1287017328,23724934,5]⟩,
 ⟨[aK,ai,aV,aj,aM,ak,a9,ab,aB,aN,av,ao,aW,aw,eK,hR,aQ],[8576897,99428680,61845338,63998141,24123317,20359437,36526872,31257313,42514592,18391275,36526872,2175612,9514345,500117008,85029184,36782550,3]⟩,
 ⟨[ai,cg,aV,aD,aj,ak,ab,av,ao,aJ,aW,aU,cq,aQ],[35053574,11862467,1261442,18306049,19422033,6786479,18460210,18306049,6855629,5182140,5632031,24351248,295363360,1]⟩,
 ⟨[aK,ai,aV,aM,ak,aP,aB,aS,aN,aW,bl,gh,aU,aL,eg,cv,aQ],[45524393,54475607,75456164,50706533,18236899,32246323,69012582,11450420,18306049,88502303,138025164,36612098,24351248,732826880,51822517,515941168,1]⟩,
 ⟨[ai,a8,aV,aj,ak,ab,aB,aS,aN,aJ,aw,bl,gh,aU,aL,eH,aQ],[58244681,36185806,39134982,50706533,36473798,36920420,36612098,22900840,36612098,10364280,590726720,73224196,73224196,48702496,1465653760,48474565,2]⟩,
 ⟨[ai,a8,aV,aD,aj,aM,bo,ab,aG,aX,av,aJ,aw,bx,aU,b7,aQ],[151542936,54877114,18169677,103392712,120835099,11862467,12208217,80438583,46140612,11862467,103392712,14048233,1287017328,23724934,121756240,2952999168,5]⟩,
 ⟨[ai,a8,aV,aj,aM,ak,a9,ab,aB,av,ao,aJ,aw,bl,b9,aQ],[93298255,18691308,27509260,70128566,11862467,20359437,54918147,43518163,11862467,54918147,20566887,3683953,696290608,23724934,36782550,3]⟩,
 ⟨[ai,ap,cQ,aj,bM,ak,ab,aS,aN,aJ,aW,aw,bB,aU,aL,aQ],[111604304,2659256,48474565,51822517,54918147,54710697,6906065,34351260,54918147,19330746,36226839,110497040,109836294,73053744,2198480640,3]⟩,
 ⟨[aK,ai,a8,cQ,aD,aj,bo,ab,aG,av,aJ,aw,aU,b7,aQ],[15646793,93298255,34338101,11862467,54918147,70128566,207450,43518163,20566887,54918147,19330746,696290608,73053744,1316280768,3]⟩,
 ⟨[ai,a8,aj,aM,aI,ak,a9,ab,aF,av,ao,aw,b9,a_,be,aQ],[186596510,30014710,140257132,23724934,31193213,40718874,141029507,87036326,38661492,109836294,41133774,1392581216,135951526,77322984,38561119,6]⟩]=true:=by decide +kernel
private theorem fb:FQ.YKv 21 [
 ⟨[ai,a8,cQ,aj,ak,a9,ab,av,ao,aJ,aw,b9,bO,aQ],[93298255,34338101,11862467,70128566,20359437,54918147,43518163,54918147,20566887,19330746,696290608,36782550,15646793,3]⟩,
 ⟨[aK,ai,aV,aj,aM,ak,a9,ab,aB,aN,av,ao,aW,aw,bB,bl,aQ],[8576897,99428680,61845338,63998141,24123317,20359437,36526872,31257313,42514592,18391275,36526872,2175612,9514345,500117008,36782550,85029184,3]⟩,
 ⟨[ai,ap,aj,aI,ak,a9,aP,aS,aq,av,aJ,am,bG,aW,cw,aL,aQ],[47314424,4868983,7161183,2043475,8104750,12175624,17923957,1318271,4086950,10132149,6443582,8173900,40471117,48545006,286783312,84369344,1]⟩,
 ⟨[ai,ap,aD,aj,bM,ak,a9,aG,aq,av,aJ,am,bG,aW,b7,aQ],[230114673,5626834,23587064,96738969,6597743,12780586,73053744,27938288,6597743,96640808,38661492,13195486,117359003,99769616,1788050432,6]⟩,
 ⟨[aK,ai,aj,ak,a9,ab,av,ao,aJ,cH,eh,hK,aw,aQ],[15646793,93298255,70128566,20359437,36526872,43518163,54918147,20566887,19330746,34338101,18391275,11862467,696290608,3]⟩,
 ⟨[ap,al,aI,aF,cH,eh,bj],[1,2,1,2,1,1,4]⟩,
 ⟨[aK,ai,ak,a9,aP,aB,aS,aq,av,aJ,am,bG,cW,cx,cw,aL,aR,aQ],[1261442,54475607,12878872,12175624,32246323,6474011,6092393,6474011,5358027,12917593,12948022,57180544,75584710,6817597,515941168,389913152,12948022,1]⟩,
 ⟨[ai,ap,aj,aI,ak,a9,aG,aq,av,aJ,am,bG,cW,eh,b7,aQ],[460229346,4655925,193477938,6597743,25561172,146107488,55876576,13195486,193281616,77322984,26390972,234718006,206136975,53771871,3576100864,12]⟩,
 ⟨[bu,a8,al,aD,aj,ab,aF,aq,ao,aA,aO,be,ei,a_],[1,4,5,3,1,2,5,5,6,3,32,3,10,10]⟩,
 ⟨[ai,a8,aV,aD,aj,ak,a9,ab,aq,ao,am,aA,aO,be,gD,aQ],[151542936,40828881,32217910,42514592,120835099,33932395,60878120,80438583,91530245,149533324,91530245,103392712,1287017328,14048233,91530245,5]⟩,
 ⟨[aX,am,eB,gK],[1,1,1,2]⟩,
 ⟨[aK,ai,aV,aj,ak,a9,ab,aB,aq,aN,ao,aJ,aA,aO,ei,bl,fi,aQ],[18091242,99428680,52330993,63998141,20359437,36526872,31257313,42514592,12403555,54918147,38702484,9514345,36526872,500117008,24807110,85029184,109836294,3]⟩]=true:=by decide +kernel
private theorem fh:FQ.YKv 21 [
 ⟨[bu,a8,aD,aj,ab,ao,bV,aA,be,eC],[2,8,1,2,4,2,5,1,1,64]⟩,
 ⟨[aK,ai,aV,aD,ak,aP,aq,ao,am,aA,ef,aU,aW,gN,eD,aQ],[45524393,54475607,6443582,69012582,6786479,32246323,18306049,126574744,18306049,69012582,18306049,24351248,88502303,120835099,515941168,1]⟩,
 ⟨[bu,a8,aj,ak,bW,ab,aS,bD,aO,be,aU,aL,gS],[1,4,1,4,2,2,4,2,32,3,4,256,5]⟩,
 ⟨[bu,a8,aD,aj,bo,ab,aG,bV,aA,aO,be,b7],[2,8,1,2,2,4,2,5,1,64,1,128]⟩,
 ⟨[aK,ai,aj,ak,ab,aq,ao,aJ,am,aA,aO,ef,aU,cH,eh,aQ],[18169677,151542936,120835099,33932395,80438583,91530245,149533324,32217910,91530245,103392712,1287017328,91530245,121756240,73046791,103392712,5]⟩,
 ⟨[aI,a9,aF,be,b9,a_,bA],[1,1,2,1,2,4,2]⟩,
 ⟨[al,aI,a9,aF,be,b9,bj],[2,1,1,2,1,2,4]⟩,
 ⟨[aK,ai,aj,ak,a9,aB,aT,am,aA,bK,bC,aR,aW,bQ,gT,aQ],[26556140,76704891,32246323,13572958,11450420,62082098,25470000,36612098,11450420,87552098,74969262,124164196,48019314,25801656,18356485,2]⟩,
 ⟨[bu,a8,al,aj,ab,aF,aq,aO,ef,be,a_,gV],[1,4,2,1,2,2,2,32,4,3,4,3]⟩,
 ⟨[bu,a8,al,aj,bo,a9,ab,aF,aG,aq,aA,aO,ef,be,b9,a_,b7],[1,4,5,1,6,3,2,5,6,5,3,32,10,3,6,10,384]⟩,
 ⟨[al,aI,a9,aF,be,a_,cF],[2,1,1,2,1,4,2]⟩,
 ⟨[a9,b9,cx],[1,2,1]⟩]=true:=by decide +kernel
private theorem di:FQ.YKv 21 [
 ⟨[aK,ai,aV,aj,ak,a9,ab,aB,aq,ao,aJ,am,aA,aO,bK,bl,aQ],[18091242,99428680,52330993,63998141,20359437,36526872,31257313,42514592,12403555,38702484,9514345,54918147,36526872,500117008,30111037,85029184,3]⟩,
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,ef,bj,aQ],[192826946,208526175,99428680,54475607,6786479,12175624,76704891,151542936,169848985,211758188,63426821,18306049,111604304,1227278256,321391921,303085872,1]⟩,
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,ei,a_,aQ],[192826946,208526175,99428680,54475607,6786479,12175624,76704891,151542936,169848985,211758188,63426821,18306049,111604304,1227278256,321391921,303085872,1]⟩,
 ⟨[ai,a8,aD,aj,ak,a9,ab,aB,aq,ao,aJ,am,aA,aO,bO,bl,aQ],[321391921,164399631,30111037,223364149,67864790,121756240,124265068,91530245,91530245,189230354,155966065,183060490,151867277,1988241088,164481697,183060490,10]⟩,
 ⟨[ai,a8,aj,ak,a9,ab,aB,aT,aJ,am,aA,aO,bO,aR,bK,bQ,aQ],[105879094,58781407,57547727,20359437,17175630,18356485,74766662,19848515,94097408,54918147,17175630,293703760,115575133,149533324,94615177,38702484,3]⟩,
 ⟨[ai,a8,aj,ak,a9,ab,aq,ao,aJ,am,aA,aO,ef,bO,cF,aQ],[151542936,73046791,120835099,33932395,103392712,80438583,91530245,149533324,32217910,91530245,103392712,1287017328,91530245,18169677,85029184,5]⟩,
 ⟨[aK,ai,al,aj,bM,aI,ak,a9,aS,aT,aJ,am,bD,fW,aL,aQ],[25394184,76704891,35132150,32246323,17923957,31257313,50285928,24351248,36712970,43826485,48019314,36612098,6906065,124265068,2349630080,2]⟩,
 ⟨[bu,a8,ap,aD,aj,bo,ab,aG,bV,aA,aO,b7],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[ai,aV,ak,a9,aP,aS,aq,aJ,am,aA,bm,bE,bP,aL,aW,cZ,aQ],[163426821,35068826,123975601,36526872,96738969,103616164,54918147,55421244,54918147,36526872,14096113,35579662,1547823504,6631434496,153701213,54918147,3]⟩,
 ⟨[ai,aV,aI,ak,a9,aP,aS,aT,aJ,am,bD,bE,bP,aL,aW,el,aQ],[54475607,2292200,28192226,78914835,12175624,32246323,72128356,38078403,18473748,18306049,16016602,7161183,515941168,4616214784,70028555,94462855,1]⟩,
 ⟨[aK,ai,aI,ak,a9,aP,aS,aq,aJ,am,bD,bm,bP,aL,cH,cx,aQ],[121969255,653707284,54918147,569126600,146107488,386955876,487688852,109836294,77322984,219672588,175141906,446728298,6191294016,31212086528,802208540,266331247,12]⟩,
 ⟨[ai,aV,aj,bM,aI,a9,aG,fs,aq,aJ,am,aA,bm,bE,b7,ft,aQ],[920458692,21459494,386955876,186987448,16342570,292214976,162875496,106370864,219672588,243401524,439345176,275872406,83207561,55107525,10424031744,3403867648,24]⟩]=true:=by decide +kernel
private theorem dj:FQ.YKv 21 [
 ⟨[ai,a8,aV,aj,ak,a9,ab,bZ,aq,aX,am,aA,bm,cB,c9,be,bx,aQ],[36685776,25171613,6443582,17789831,6786479,12175624,3333339,12900828,18306049,18306049,36612098,12175624,10628648,53333424,412826496,683917,36612098,1]⟩,
 ⟨[ai,aj,bM,aI,ak,a9,ab,bZ,aN,aJ,aA,bm,cB,c9,be,bB,aQ],[271864819,163940037,106473168,19987612,54291832,97404992,69909490,63231400,146448392,51548656,77417380,177405,1118551840,2023404800,38774459,292896784,8]⟩,
 ⟨[ai,a8,al,aD,aj,bM,ak,a9,ab,bZ,aq,aJ,am,aA,c9,fu,aQ],[321391921,91448179,18578793,30111037,223364149,91530245,67864790,121756240,124265068,189230354,91530245,83014613,183060490,151867277,6055371328,1988241088,10]⟩,
 ⟨[a8,ap,al,aD,aF,bZ,aq,aA,bm,c9,bj,fv],[5,1,3,1,3,2,3,1,1,64,6,6]⟩,
 ⟨[ai,al,aI,ak,a9,aP,aF,aS,aT,aJ,am,bD,bO,bj,eo,ep,fz,aQ],[54475607,89219904,63998141,121881933,12175624,32246323,7161183,115095454,102529050,88502303,18306049,51822517,70028555,14322366,515941168,7366109056,223364149,1]⟩,
 ⟨[ai,a8,al,aD,aj,bM,bo,a9,ab,aG,aq,aJ,am,aA,cB,es,aQ],[321391921,91448179,18578793,30111037,223364149,91530245,121365564,121756240,124265068,189230354,91530245,83014613,183060490,151867277,1988241088,12110742656,10]⟩,
 ⟨[ai,a8,aj,ak,a9,ab,aB,bZ,aq,aJ,am,aA,bm,cB,c9,bO,aR,aQ],[275180159,179697364,160624697,54291832,97404992,63278810,73224196,103206624,73224196,124772852,146448392,97404992,30111037,1012460960,3302611968,137607565,146448392,8]⟩,
 ⟨[ai,aV,aj,bM,aI,ak,a9,aP,aq,aJ,am,aA,bm,bE,g7,aQ],[2511061144,137273546,975377704,376206492,104793538,434334656,779239936,113009264,585793568,583148660,1171587136,674446398,294871979,154016479,1808148224,64]⟩,
 ⟨[bH,ak,aS,ew],[1,1,1,64]⟩,
 ⟨[ai,a8,cg,hS,aj,bM,aG,ch,bN,bt,cO,be,bf,aU,aC],[51595785,119875796,25571100,2296204,4968949,10404842,7161387,10404842,10197310,1245188,24520084,40775882,458328768,20809684,1]⟩,
 ⟨[ai,a8,cg,al,aj,bH,a9,ab,aG,av,bt,be,bf,cq,aC],[38894739,170679980,36170112,24520084,17669995,207532,10404842,26816288,7161387,10404842,1245188,28074836,458328768,429060608,1]⟩,
 ⟨[aI,a9,aF,be,b9,bA,a_],[1,1,2,1,2,2,4]⟩]=true:=by decide +kernel
private theorem dk:FQ.YKv 21 [
 ⟨[ai,a8,aj,aM,bH,a9,ab,aB,aG,av,bt,aw,be,bf,bA,bl,aC],[26838035,218906796,29726699,12056704,207532,10404842,14759584,12056704,7161387,10404842,1245188,236153344,16018132,458328768,12463380,24113408,1]⟩,
 ⟨[ai,a8,aj,bH,a9,aP,aG,av,bt,cO,be,bf,cv,bC,aC],[38894739,170679980,17669995,207532,10404842,9353824,7161387,10404842,1245188,36170112,28074836,458328768,149661184,11650028,1]⟩,
 ⟨[bH,ak,aS,ew],[1,1,1,64]⟩,
 ⟨[bM,aF,bL,bj],[1,1,1,2]⟩,
 ⟨[ai,a8,ap,cg,ab,aB,aG,ch,bN,bt,bL,bf,aR,aU,cy,cq,aC],[56564734,113959594,13959594,71510102,26816288,10404842,7161387,10404842,10197310,1245188,14115242,458328768,20809684,20809684,7265153,429060608,1]⟩,
 ⟨[ai,a8,cQ,aP,aB,aG,ch,bN,bt,bL,bO,bf,aR,aU,cy,cv,aC],[56564734,100000000,71510102,44693814,10404842,7161387,10404842,10197310,1245188,14115242,57550508,458328768,20809684,20809684,78775255,715101024,1]⟩,
 ⟨[ai,a8,ap,aj,ab,aB,aG,ch,bN,bt,bL,aw,bf,aR,aU,eA,aC],[20809683,256979798,13959594,35755051,26816288,10404842,7161387,10404842,10197310,1245188,14115242,429060608,458328768,20809684,20809684,28489898,1]⟩,
 ⟨[a8,aj,bH,a9,ab,aF,aG,aq,aX,av,bt,bL,aw,bO,bf,b9,fo,a_,bJ,aC],[326258936,56564734,80721637,90918947,68435654,122133471,7161387,41619366,80514105,90918947,1245188,146653555,1094970464,76959353,458328768,161028210,161028210,244266942,83238732,1]⟩,
 ⟨[ai,a8,ap,aj,aI,a9,aB,aG,aT,ch,bN,bt,gi,bL,bf,aR,cm,aC],[34217827,198809647,9422019,22346907,16272109,10404842,4676912,7161387,26816288,10404842,10197310,1245188,5867267,19843172,458328768,9353824,53632576,1]⟩,
 ⟨[ai,a8,ap,aV,aj,aM,ab,aB,aG,ch,bN,bt,aw,bf,bl,hT,aC],[90918947,642345732,27244712,14634070,78775255,56979796,23469068,88194322,21484161,31214526,30591930,3735564,375505088,1374986304,176388644,62429052,3]⟩,
 ⟨[ai,a8,aj,aM,bH,a9,ab,aG,aX,av,bt,bL,aw,bO,bf,fo,hU,aC],[122133471,1142760796,160690199,36170112,37207772,88194322,97911328,35806935,36170112,88194322,6225940,122600420,1566581248,18396352,2291643840,72340224,72340224,5]⟩,
 ⟨[ai,a8,ap,cg,bH,a9,ab,aG,av,bt,bL,bf,cy,cq,aC],[56564734,103554752,3554752,71510102,207532,10404842,26816288,7161387,10404842,1245188,24520084,458328768,17669995,429060608,1]⟩]=true:=by decide +kernel
private theorem dp:FQ.YKv 21 [
 ⟨[ai,a8,cQ,aM,aI,a9,aP,aG,aN,bN,bt,bL,bO,bf,eF,cy,cv,aC],[56564734,100000000,61105260,10404842,10404842,10404842,44693814,7161387,10404842,10197310,1245188,24520084,57550508,458328768,20809684,78775255,715101024,1]⟩,
 ⟨[ai,a8,ap,aj,aI,a9,ab,aF,aG,aN,bN,bt,bL,aw,bf,eF,eA,a_,aC],[20809683,246574956,3554752,35755051,10404842,10404842,26816288,10404842,7161387,10404842,10197310,1245188,34924926,429060608,458328768,20809684,28489898,20809684,1]⟩,
 ⟨[ai,a8,ap,aj,aM,aI,a9,ab,aB,aG,aN,bN,bt,bL,aw,bf,eF,bl,aC],[90918947,625765276,10664256,78775255,56979796,31214526,31214526,23469068,25765270,21484161,31214526,30591930,3735564,47794982,375505088,1374986304,62429052,51530540,3]⟩,
 ⟨[bH,ak,aS,ew],[1,1,1,64]⟩,
 ⟨[ai,a8,ap,aj,aM,aI,a9,aP,aG,ch,bN,bt,bL,bG,cw,bf,aC],[38894739,174234732,3554752,17669995,10404842,10404842,10404842,9353824,7161387,10404842,10197310,1245188,24520084,25765270,149661184,458328768,1]⟩,
 ⟨[cQ,al,aF,aq,bj,bJ],[1,1,1,1,2,2]⟩,
 ⟨[bu,a8,ap,al,aD,aj,ab,aF,aq,aX,av,ao,aw,bj,bx,gW],[1,7,3,5,3,1,2,5,2,3,3,3,32,10,6,4]⟩,
 ⟨[ai,a8,ap,al,aD,aj,ak,a9,ab,aF,aX,av,ao,aH,aw,bj,cP,aC],[20809683,271095040,28074836,43850328,18085056,35755051,7161387,10404842,26816288,18085056,18085056,28489898,25453975,1245188,429060608,36170112,36170112,1]⟩,
 ⟨[ai,a8,ap,al,aD,aj,ak,a9,aT,aX,av,ao,aH,bx,hx,cT,aC],[34217827,190646176,1258548,25765272,26816288,22346907,7161387,10404842,26816288,26816288,37221130,34185207,1245188,53632576,53632576,48955664,1]⟩,
 ⟨[ai,a8,ap,al,aj,aI,ak,a9,ab,aF,aS,aN,aH,aw,bj,bI,aL,cU,aC],[20809683,281499882,38479678,36170114,35755051,10404842,10197310,10404842,26816288,10404842,3035923,10404842,1245188,429060608,20809684,20809684,194299072,28489898,1]⟩,
 ⟨[ai,a8,ap,al,aD,aj,bo,a9,ab,aF,aG,aX,av,aH,aw,bj,bx,b7,aC],[20809683,271095040,28074836,43850328,18085056,35755051,18292588,10404842,26816288,18085056,25453975,18085056,28489898,1245188,429060608,36170112,36170112,1629054400,1]⟩,
 ⟨[ai,a8,ap,cg,al,aj,aI,ak,a9,ab,aF,aS,aN,aH,bj,bB,aL,cq,aC],[49299581,167540290,38479678,56979796,36170114,7265153,10404842,10197310,10404842,26816288,10404842,3035923,10404842,1245188,20809684,20809684,194299072,429060608,1]⟩]=true:=by decide +kernel
private theorem dA:FQ.YKv 21 [
 ⟨[ai,a8,al,aD,aI,ak,a9,aP,aF,aS,aT,aN,aH,bj,cm,bB,aL,eg,cv,aC],[56564734,100000000,30720860,33030424,43435266,10197310,10404842,44693814,4955588,3035923,71510102,10404842,1245188,9911176,143020204,20809684,194299072,78775255,715101024,1]⟩,
 ⟨[bu,a8,ap,al,aj,ab,aF,aq,aw,bj,eH,gW],[1,7,3,2,1,2,2,2,32,4,3,4]⟩,
 ⟨[ai,a8,ap,al,aD,aj,aI,ak,a9,ab,aS,aT,aN,aH,aw,bB,aL,hx,aC],[90918947,686442893,71341873,77295816,12882635,78775255,44097161,30591930,31214526,23469068,9107769,56979796,31214526,3735564,375505088,62429052,582897216,113959592,3]⟩,
 ⟨[ai,a8,ap,al,aD,aj,aI,bo,a9,ab,aG,aT,av,aH,aw,cm,b7,aC],[26838035,240953280,22046484,25765272,6028352,29726699,6028352,207532,10404842,14759584,7368919,12056704,10404842,1245188,236153344,24113408,471610816,1]⟩,
 ⟨[bu,a8,ap,al,aD,aj,ab,aF,aq,aX,av,ao,aw,cP,a_,bJ],[1,7,3,5,3,1,2,5,2,3,3,3,32,6,10,4]⟩,
 ⟨[ai,a8,ap,al,aD,aj,ak,ab,aF,aX,av,ao,aH,aw,a_,aU,hB,aC],[20809683,271095040,28074836,43850328,28489898,35755051,7161387,26816288,18085056,18085056,28489898,25453975,1245188,429060608,36170112,20809684,36170112,1]⟩,
 ⟨[ai,a8,ap,al,aD,aj,ak,aT,aX,av,ao,aH,cP,cm,aU,cT,aC],[34217827,190646176,1258548,25765272,37221130,22346907,7161387,26816288,26816288,37221130,34185207,1245188,53632576,53632576,20809684,48955664,1]⟩,
 ⟨[ai,a8,ap,al,aj,ak,ab,aB,aS,aN,aH,aw,aR,aU,gh,aL,cU,aC],[20809683,271095040,28074836,15360430,35755051,10197310,26816288,10404842,3035923,10404842,1245188,429060608,20809684,20809684,20809684,194299072,28489898,1]⟩,
 ⟨[ai,a8,ap,al,aD,aj,bo,ab,aF,aG,aX,av,aH,aw,cP,a_,aU,b7,aC],[20809683,271095040,28074836,43850328,28489898,35755051,18292588,26816288,18085056,25453975,18085056,28489898,1245188,429060608,36170112,36170112,20809684,1629054400,1]⟩,
 ⟨[ai,a8,ap,al,aj,ak,a9,ab,aF,aX,av,ao,aH,aw,cP,a_,b9,aC],[20809683,271095040,28074836,43850328,35755051,7161387,28489898,26816288,18085056,18085056,28489898,25453975,1245188,429060608,36170112,36170112,36170112,1]⟩,
 ⟨[ai,a8,ap,al,aD,aj,aM,ak,a9,ab,aX,av,ao,aH,aw,hQ,aC],[122133471,1246964864,104204068,128826360,36170112,160690199,36170112,35806935,52024210,97911328,36170112,88194322,73014707,6225940,1566581248,72340224,5]⟩,
 ⟨[ai,a8,ap,aD,aj,aM,ak,aB,av,ao,aH,aJ,bl,aU,cT,aC],[34217827,190646176,207532,10404842,22346907,26816288,7161387,26816288,10404842,7368919,1245188,1051016,53632576,20809684,22139376,1]⟩]=true:=by decide +kernel
private theorem dB:FQ.YKv 21 [
 ⟨[ai,a8,ap,al,aj,ak,ab,aB,aS,aN,aH,aw,bl,hR,aU,aL,cU,aC],[20809683,271095040,28074836,15360430,35755051,10197310,26816288,10404842,3035923,10404842,1245188,429060608,20809684,20809684,20809684,194299072,28489898,1]⟩,
 ⟨[ai,a8,ap,al,aD,aj,aM,bo,ab,aG,aX,av,aH,aw,cP,aU,b7,aC],[122133471,1246964864,104204068,128826360,88194322,160690199,36170112,37207772,97911328,73014707,36170112,88194322,6225940,1566581248,72340224,104048420,4672941248,5]⟩,
 ⟨[ai,a8,ap,al,aj,aM,ak,a9,ab,aX,av,ao,aH,aw,b9,hB,aC],[122133471,1246964864,104204068,128826360,160690199,36170112,35806935,88194322,97911328,36170112,88194322,73014707,6225940,1566581248,72340224,72340224,5]⟩,
 ⟨[ai,a8,ap,al,aj,aM,ak,a9,aX,av,ao,aH,cP,b9,cT,aC],[34217827,190646176,1258548,25765272,22346907,26816288,7161387,37221130,26816288,37221130,34185207,1245188,53632576,53632576,48955664,1]⟩,
 ⟨[ai,a8,ap,al,aj,ak,ab,aB,aS,aN,aH,aw,bl,gh,bQ,aL,cU,aC],[20809683,271095040,28074836,15360430,35755051,10197310,26816288,10404842,3035923,10404842,1245188,429060608,20809684,20809684,20809684,194299072,28489898,1]⟩,
 ⟨[ai,a8,ap,al,aj,aM,bo,a9,ab,aG,aX,av,aH,aw,cP,b9,b7,aC],[122133471,1246964864,104204068,128826360,160690199,36170112,37207772,88194322,97911328,73014707,36170112,88194322,6225940,1566581248,72340224,72340224,4672941248,5]⟩,
 ⟨[ai,a8,ap,al,aj,aM,ak,a9,ab,aX,av,ao,aH,aw,cP,cF,aC],[122133471,1246964864,104204068,128826360,160690199,36170112,35806935,88194322,97911328,36170112,88194322,73014707,6225940,1566581248,72340224,72340224,5]⟩,
 ⟨[ai,a8,aD,aj,aM,ak,ab,aX,av,ao,aH,aw,aU,be,bA,bx,aC],[122133471,1142760796,88194322,160690199,36170112,35806935,97911328,36170112,88194322,73014707,6225940,1566581248,104048420,104204068,128826360,72340224,5]⟩,
 ⟨[ai,a8,cg,aj,bM,ak,ab,aS,aN,aH,aw,aU,aL,be,bA,bB,aC],[49299581,129060612,56979796,7265153,10404842,10197310,26816288,3035923,10404842,1245188,429060608,20809684,194299072,38479678,25765272,20809684,1]⟩,
 ⟨[ai,a8,cg,al,ak,ab,aB,aS,aN,aH,aR,bI,aU,aL,be,cy,cq,aC],[56564734,100000000,71510102,15360430,10197310,26816288,10404842,3035923,10404842,1245188,20809684,20809684,20809684,194299072,28074836,7265153,429060608,1]⟩,
 ⟨[aK,ai,a8,aM,ak,aP,aB,aS,aN,aH,aR,bI,aU,aL,bC,cy,cv,aC],[43435266,56564734,100000000,71510102,10197310,44693814,81914944,3035923,10404842,1245188,163829888,20809684,20809684,194299072,56149672,78775255,715101024,1]⟩,
 ⟨[ai,a8,al,aj,ak,ab,aS,aq,aN,aH,aw,bI,aU,aL,be,eA,bJ,aC],[15607262,263829888,25765272,40957472,10197310,37221130,3035923,10404842,10404842,1245188,595538080,20809684,20809684,194299072,38479678,44097161,20809684,1]⟩]=true:=by decide +kernel
private theorem dC:FQ.YKv 21 [
 ⟨[ai,a8,aj,ak,aB,aS,aT,aN,aH,aR,bI,aU,aL,eg,be,bC,cm,aC],[34217827,189387628,22346907,10197310,37221130,3035923,26816288,10404842,1245188,74442260,20809684,20809684,194299072,11734534,1258548,11455858,53632576,1]⟩,
 ⟨[ai,a8,ap,cg,al,aj,ak,ab,aB,aS,aN,aH,aR,bI,aU,aL,cq,aC],[49299581,157135448,28074836,56979796,15360430,7265153,10197310,26816288,10404842,3035923,10404842,1245188,20809684,20809684,20809684,194299072,429060608,1]⟩,
 ⟨[ai,a8,aM,ak,aP,aB,aS,aN,aH,aJ,aR,bI,aU,aL,eg,bO,cv,aC],[56564734,156149672,71510102,10197310,44693814,81914944,3035923,10404842,1245188,56149672,163829888,20809684,20809684,194299072,78775255,99584938,715101024,1]⟩,
 ⟨[ai,a8,ap,al,aj,ak,ab,aS,aq,aN,aH,aw,bI,aU,aL,eH,bJ,aC],[15607262,302309566,38479678,25765272,40957472,10197310,37221130,3035923,10404842,10404842,1245188,595538080,20809684,20809684,194299072,44097161,20809684,1]⟩,
 ⟨[ai,a8,ap,aj,ak,ab,aB,aS,aT,aN,aH,aJ,aw,aR,bI,aU,aL,cm,aC],[90918947,642345732,16346206,78775255,30591930,23469068,88194322,9107769,56979796,31214526,3735564,10898506,375505088,176388644,62429052,62429052,582897216,113959592,3]⟩,
 ⟨[ai,a8,ap,al,aD,aj,aM,bo,ab,aB,aG,av,aH,aw,aR,aU,b7,aC],[26838035,234924928,16018132,13708568,10404842,29726699,12056704,207532,14759584,12056704,7368919,10404842,1245188,236153344,24113408,20809684,471610816,1]⟩,
 ⟨[bu,a8,ap,al,aj,a9,ab,aF,aq,aX,av,ao,aw,b9,bx,a_,bJ],[1,7,3,5,1,3,2,5,2,3,3,3,32,6,6,10,4]⟩,
 ⟨[ai,a8,ap,al,aj,ak,a9,aT,aX,av,ao,aH,b9,bx,cm,cT,aC],[34217827,190646176,1258548,25765272,22346907,7161387,37221130,26816288,26816288,37221130,34185207,1245188,53632576,53632576,53632576,48955664,1]⟩,
 ⟨[ai,a8,ap,al,aj,ak,ab,aB,aS,aN,aH,aw,aR,bI,bQ,aL,cU,aC],[20809683,271095040,28074836,15360430,35755051,10197310,26816288,10404842,3035923,10404842,1245188,429060608,20809684,20809684,20809684,194299072,28489898,1]⟩,
 ⟨[ai,a8,ap,al,aj,bo,a9,ab,aF,aG,aX,av,aH,aw,b9,bx,a_,b7,aC],[20809683,271095040,28074836,43850328,35755051,18292588,28489898,26816288,18085056,25453975,18085056,28489898,1245188,429060608,36170112,36170112,36170112,1629054400,1]⟩,
 ⟨[ai,a8,ap,al,aj,ak,a9,ab,aF,aX,av,ao,aH,aw,bx,a_,cF,aC],[20809683,271095040,28074836,43850328,35755051,7161387,28489898,26816288,18085056,18085056,28489898,25453975,1245188,429060608,36170112,36170112,36170112,1]⟩,
 ⟨[ai,a8,ap,aj,aM,ak,a9,aB,av,ao,aH,aJ,bl,cT,aC],[34217827,190646176,207532,22346907,26816288,7161387,10404842,26816288,10404842,7368919,1245188,1051016,53632576,22139376,1]⟩]=true:=by decide +kernel
private theorem dD:FQ.YKv 21 [
 ⟨[ai,a8,ap,al,aj,ak,ab,aB,aS,aN,aH,aw,bI,bl,hT,aL,cU,aC],[20809683,271095040,28074836,15360430,35755051,10197310,26816288,10404842,3035923,10404842,1245188,429060608,20809684,20809684,20809684,194299072,28489898,1]⟩,
 ⟨[ai,a8,ap,al,aj,aM,bo,a9,ab,aG,aX,av,aH,aw,b9,bx,b7,aC],[122133471,1246964864,104204068,128826360,160690199,36170112,37207772,88194322,97911328,73014707,36170112,88194322,6225940,1566581248,72340224,72340224,4672941248,5]⟩,
 ⟨[ai,a8,ap,al,aj,aM,ak,a9,ab,aX,av,ao,aH,aw,bx,hU,aC],[122133471,1246964864,104204068,128826360,160690199,36170112,35806935,88194322,97911328,36170112,88194322,73014707,6225940,1566581248,72340224,72340224,5]⟩,
 ⟨[ai,a8,aj,aM,aI,ak,a9,ab,av,ao,aH,aw,b9,be,bA,aC],[26838035,218906796,29726699,12056704,6028352,7161387,16433194,14759584,10404842,7368919,1245188,236153344,12056704,22046484,25765272,1]⟩,
 ⟨[ai,a8,cg,al,ak,ab,aB,aS,aN,aH,aR,bB,bQ,aL,be,cy,cq,aC],[56564734,100000000,71510102,15360430,10197310,26816288,10404842,3035923,10404842,1245188,20809684,20809684,20809684,194299072,28074836,7265153,429060608,1]⟩,
 ⟨[aK,ai,a8,aM,ak,aP,aB,aS,aN,aH,aR,bB,bQ,aL,bC,cy,cv,aC],[43435266,56564734,100000000,71510102,10197310,44693814,81914944,3035923,10404842,1245188,163829888,20809684,20809684,194299072,56149672,78775255,715101024,1]⟩,
 ⟨[ai,a8,al,aj,ak,ab,aS,aq,aN,aH,aw,bB,bQ,aL,be,eA,bJ,aC],[15607262,263829888,25765272,40957472,10197310,37221130,3035923,10404842,10404842,1245188,595538080,20809684,20809684,194299072,38479678,44097161,20809684,1]⟩,
 ⟨[ai,a8,aj,ak,aB,aS,aT,aN,aH,aR,bB,bQ,aL,eg,be,bC,cm,aC],[34217827,189387628,22346907,10197310,37221130,3035923,26816288,10404842,1245188,74442260,20809684,20809684,194299072,11734534,1258548,11455858,53632576,1]⟩,
 ⟨[ai,a8,ap,cg,al,aj,ak,ab,aB,aS,aN,aH,aR,bB,bQ,aL,cq,aC],[49299581,157135448,28074836,56979796,15360430,7265153,10197310,26816288,10404842,3035923,10404842,1245188,20809684,20809684,20809684,194299072,429060608,1]⟩,
 ⟨[ai,a8,aM,ak,aP,aB,aS,aN,aH,aJ,aR,bB,bQ,aL,eg,bO,cv,aC],[56564734,156149672,71510102,10197310,44693814,81914944,3035923,10404842,1245188,56149672,163829888,20809684,20809684,194299072,78775255,99584938,715101024,1]⟩,
 ⟨[ai,a8,ap,al,aj,ak,ab,aS,aq,aN,aH,aw,bB,bQ,aL,eH,bJ,aC],[15607262,302309566,38479678,25765272,40957472,10197310,37221130,3035923,10404842,10404842,1245188,595538080,20809684,20809684,194299072,44097161,20809684,1]⟩,
 ⟨[ai,a8,ap,aj,ak,ab,aB,aS,aT,aN,aH,aJ,aw,aR,bB,bQ,aL,cm,aC],[90918947,642345732,16346206,78775255,30591930,23469068,88194322,9107769,56979796,31214526,3735564,10898506,375505088,176388644,62429052,62429052,582897216,113959592,3]⟩]=true:=by decide +kernel
private theorem dF:FQ.YKv 21 [
 ⟨[ai,a8,ap,al,aj,aM,bo,a9,ab,aB,aG,av,aH,aw,aR,b7,aC],[26838035,234924928,16018132,13708568,29726699,12056704,207532,10404842,14759584,12056704,7368919,10404842,1245188,236153344,24113408,471610816,1]⟩,
 ⟨[bu,a8,ap,al,aj,a9,ab,aF,aq,aX,av,ao,aw,cF,fD,a_,bJ],[1,7,3,5,1,3,2,5,2,3,3,3,32,6,6,10,4]⟩,
 ⟨[ai,a8,ap,aj,ak,a9,aB,aT,aX,av,ao,aH,aR,cF,fD,cm,cT,aC],[34217827,190646176,1258548,22346907,7161387,11455858,25765272,26816288,1051016,11455858,8419935,1245188,51530544,2102032,2102032,53632576,23190392,1]⟩,
 ⟨[ai,a8,ap,al,aj,aI,ak,a9,ab,aF,aS,aN,aH,aw,bB,a_,aL,cU,aC],[20809683,281499882,38479678,36170114,35755051,10404842,10197310,10404842,26816288,10404842,3035923,10404842,1245188,429060608,20809684,20809684,194299072,28489898,1]⟩,
 ⟨[ai,a8,ap,al,aj,bo,a9,ab,aF,aG,aX,av,aH,aw,cF,fD,a_,b7,aC],[20809683,271095040,28074836,43850328,35755051,18292588,28489898,26816288,18085056,25453975,18085056,28489898,1245188,429060608,36170112,36170112,36170112,1629054400,1]⟩,
 ⟨[ai,a8,ap,aj,aM,ak,a9,aB,av,ao,aH,aJ,bl,cT,aC],[34217827,190646176,207532,22346907,26816288,7161387,10404842,26816288,10404842,7368919,1245188,1051016,53632576,22139376,1]⟩,
 ⟨[ai,a8,ap,al,aj,ak,ab,aB,aS,aN,aH,aw,bB,bl,i2,aL,cU,aC],[20809683,271095040,28074836,15360430,35755051,10197310,26816288,10404842,3035923,10404842,1245188,429060608,20809684,20809684,20809684,194299072,28489898,1]⟩,
 ⟨[ai,a8,ap,al,aj,aM,bo,a9,ab,aG,aX,av,aH,aw,cF,fD,b7,aC],[122133471,1246964864,104204068,128826360,160690199,36170112,37207772,88194322,97911328,73014707,36170112,88194322,6225940,1566581248,72340224,72340224,4672941248,5]⟩,
 ⟨[ai,a8,ap,al,aj,aM,ak,a9,ab,aX,av,ao,aH,aw,fD,i3,aC],[122133471,1246964864,104204068,128826360,160690199,36170112,35806935,88194322,97911328,36170112,88194322,73014707,6225940,1566581248,72340224,72340224,5]⟩,
 ⟨[ai,a8,ap,cg,al,aj,ak,a9,ab,av,ao,aH,cq,aC],[38894739,198754816,28074836,36170112,25765272,17669995,7161387,10404842,26816288,10404842,7368919,1245188,429060608,1]⟩,
 ⟨[ai,a8,al,aj,aM,aI,ak,a9,aP,aS,aN,aH,cF,hC,aL,eg,cv,aC],[54086940,109911176,25765272,2477794,66554514,38479678,10197310,38479678,39738226,3035923,10404842,1245188,56149672,20809684,194299072,71341873,635811616,1]⟩,
 ⟨[bu,a8,ap,al,aj,ab,aF,aq,aw,eH,a_,bJ],[1,7,3,2,1,2,2,2,32,3,4,4]⟩]=true:=by decide +kernel
private theorem dH:FQ.YKv 21 [
 ⟨[ai,a8,ap,al,aj,aI,ak,a9,ab,aB,aS,aT,aN,aH,aw,aR,hC,aL,cm,aC],[90918947,673560258,58459238,51530546,78775255,31214526,30591930,31214526,23469068,25765270,9107769,56979796,31214526,3735564,375505088,51530540,62429052,582897216,113959592,3]⟩,
 ⟨[ai,a8,ap,aj,aM,ak,a9,aB,av,ao,aH,aJ,bl,cT,aC],[34217827,190646176,207532,22346907,26816288,7161387,10404842,26816288,10404842,7368919,1245188,1051016,53632576,22139376,1]⟩,
 ⟨[ai,a8,ap,al,aj,aM,aI,ak,a9,ab,aS,aN,aH,aw,hC,aL,cU,aC],[26012104,250285356,28074836,25765272,30552630,10404842,10404842,10197310,10404842,16411446,3035923,10404842,1245188,262583136,20809684,194299072,12882635,1]⟩,
 ⟨[ai,a8,ap,al,aj,aM,bo,a9,ab,aB,aG,av,aH,aw,aR,b7,aC],[26838035,234924928,16018132,13708568,29726699,12056704,207532,10404842,14759584,12056704,7368919,10404842,1245188,236153344,24113408,471610816,1]⟩,
 ⟨[ai,a8,ap,al,aj,ak,a9,aP,av,ao,aH,bG,cw,aC],[38894739,198754816,28074836,25765272,17669995,7161387,10404842,9353824,10404842,7368919,1245188,36170112,149661184,1]⟩,
 ⟨[a8,ap,al,aD,aj,ak,a9,ab,aF,aq,ao,aH,am,aA,aO,ef,bj,aC],[395953138,69694202,147898743,80514105,56564734,7161387,10404842,68435654,122133471,132538313,178801971,1245188,10404842,90918947,1094970464,254671784,244266942,1]⟩,
 ⟨[a8,ap,al,aD,aj,ak,a9,ab,aF,aq,ao,aH,am,aA,aO,ei,a_,aC],[395953138,69694202,147898743,80514105,56564734,7161387,10404842,68435654,122133471,132538313,178801971,1245188,10404842,90918947,1094970464,254671784,244266942,1]⟩,
 ⟨[ai,a8,ap,al,aD,aj,ak,a9,ab,aB,aq,ao,aH,am,aA,aO,bl,aC],[127335892,1215750338,93799226,102814255,20562849,155487778,35806935,52024210,87506486,26012105,26012105,129994503,6225940,52024210,72587059,1400103776,52024210,5]⟩,
 ⟨[ai,a8,ap,al,aj,ak,a9,ab,aB,aT,ao,aH,am,aA,aO,aR,bK,aC],[26838035,234924928,16018132,13708568,29726699,7161387,10404842,14759584,12056704,1651862,17773761,1245188,10404842,10404842,236153344,24113408,13708566,1]⟩,
 ⟨[ai,a8,ap,al,aj,bM,aI,ak,a9,ab,aT,aH,am,aA,aO,fW,aC],[59600657,470264916,56149672,51530544,53528811,18188821,17773761,14322774,20809684,17669994,32926659,2490376,20809684,3035923,282719904,86663002,2]⟩,
 ⟨[ai,a8,ap,aj,aI,ak,a9,aP,aS,aq,aH,aJ,am,aA,bE,bP,aL,aC],[222716759,593605855,148222629,3542177,10404842,246911400,41619368,171690902,218265852,20809684,4980752,31214518,41619368,31214526,67137803,2747054432,13969014528,4]⟩,
 ⟨[ai,a8,ap,al,aj,aI,a9,aG,fs,aq,aH,am,aA,bm,bE,b7,ft,aC],[410613924,2896808428,280775088,249738250,268162884,31214526,124858104,85936644,53970592,62429052,14942256,124858104,93643578,85845451,29722507,5499945216,1727058944,12]⟩]=true:=by decide +kernel
private theorem dI:FQ.YKv 21 [
 ⟨[ai,a8,ap,al,aD,aj,aI,ak,a9,ab,bZ,aq,aH,am,aA,c9,fu,aC],[254671784,2457512781,213610557,257652720,67137803,310975556,26012105,71613870,104048420,175012972,259989006,52024210,12451880,104048420,145174118,8319648192,2800207552,10]⟩,
 ⟨[a8,ap,al,aD,aF,bZ,aq,aA,bm,c9,bj,fv],[5,1,3,1,3,2,3,1,1,64,6,6]⟩,
 ⟨[ai,a8,ap,al,aI,ak,a9,aP,aF,aS,aT,aH,am,bD,bj,eo,ep,fz,aC],[56564734,145744831,45744831,43435267,89180097,167747820,10404842,44693814,17669995,160586433,150285357,1245188,10404842,78775255,35339990,715101024,10277531712,310975556,1]⟩,
 ⟨[ai,a8,ap,al,aD,aj,aI,bo,a9,ab,aG,aq,aH,am,aA,cB,es,aC],[254671784,2457512781,213610557,257652720,67137803,310975556,26012105,188375136,104048420,175012972,259989006,52024210,12451880,104048420,145174118,2800207552,16639296384,10]⟩,
 ⟨[a8,ap,al,aD,aF,bZ,aq,aA,bm,c9,fk,a_],[5,1,3,1,3,2,3,1,1,64,6,6]⟩,
 ⟨[a8,ap,al,aD,aF,bZ,aq,aA,bm,c9,i4,g6],[5,1,3,1,3,2,3,1,1,64,6,6]⟩,
 ⟨[ai,a8,ap,al,aj,ak,a9,ab,bZ,aq,aH,am,aA,bm,cB,c9,i5,aC],[29852211,262052512,19032308,25765272,26712523,7161387,10404842,8731232,17773761,10404842,1245188,10404842,10404842,9042528,139699712,568760352,10404842,1]⟩,
 ⟨[ai,a8,ap,al,aj,ak,a9,ab,aB,bZ,aT,aH,am,aA,cB,c9,eK,i6,aC],[26838035,234924928,16018132,13708568,29726699,7161387,10404842,14759584,12056704,17773761,1651862,1245188,10404842,10404842,236153344,568760352,24113408,13708566,1]⟩,
 ⟨[ai,a8,ap,aj,ak,ab,aB,aS,aT,aH,aJ,am,cB,bl,i7,bQ,ep,aC],[90918947,642345732,16346206,78775255,30591930,23469068,88194322,9107769,56979796,3735564,10898506,31214526,375505088,176388644,145174118,62429052,582897216,3]⟩,
 ⟨[ai,a8,ap,al,aD,aj,bo,a9,ab,aG,aq,aH,am,aA,cB,fk,es,aC],[122133471,1246964864,104204068,128826360,36170112,160690199,125402094,52024210,97911328,161209029,52024210,6225940,52024210,88194322,1566581248,52024210,10317377856,5]⟩,
 ⟨[ai,a8,ap,al,aj,ak,a9,ab,bZ,aq,aH,am,aA,cB,c9,fk,cF,aC],[122133471,1246964864,104204068,128826360,160690199,35806935,88194322,97911328,161209029,52024210,6225940,52024210,88194322,1566581248,5158688928,52024210,72340224,5]⟩,
 ⟨[aX,am,eL,bx],[1,1,1,2]⟩]=true:=by decide +kernel
private theorem dJ:FQ.YKv 21 [
 ⟨[ai,a8,ap,aj,ak,ab,aB,aS,aT,aN,aH,aJ,cB,aR,eL,bB,bQ,ep,aC],[90918947,642345732,16346206,78775255,30591930,23469068,88194322,9107769,56979796,31214526,3735564,10898506,375505088,176388644,113959592,62429052,62429052,582897216,3]⟩,
 ⟨[ai,a8,ap,al,aD,aj,bo,a9,ab,aB,aG,aq,aH,am,aA,cB,aR,es,aC],[127335892,1215750338,93799226,102814255,20562849,155487778,94187568,52024210,87506486,26012105,129994503,26012105,6225940,52024210,72587059,1400103776,52024210,8319648192,5]⟩,
 ⟨[ai,a8,ap,al,aj,ak,a9,ab,bZ,aq,aN,aH,aA,cB,c9,bB,cF,fv,aC],[122133471,1246964864,104204068,128826360,160690199,35806935,88194322,97911328,161209029,52024210,52024210,6225940,88194322,1566581248,5158688928,104048420,72340224,104048420,5]⟩,
 ⟨[ai,a8,ap,al,aj,aI,ak,a9,ab,aT,aN,aH,aA,cB,bB,cF,fz,aC],[119201314,922341011,94110523,103061088,107057622,53736343,28645548,59808189,35339988,65853318,41619368,4980752,6071846,565439808,83238736,36377642,131706636,4]⟩,
 ⟨[ai,a8,ap,aj,aI,ak,a9,aP,aS,aq,aH,aJ,am,aA,bE,g7,ep,aC],[222716759,593605855,148222629,3542177,10404842,246911400,41619368,171690902,218265852,20809684,4980752,31214518,41619368,31214526,67137803,2747054432,13969014528,4]⟩,
 ⟨[ai,a8,ap,al,aj,aI,ak,a9,aG,aq,aH,am,aA,bm,bE,es,aC],[410613924,2896808428,280775088,249738250,268162884,31214526,53970592,124858104,31966052,62429052,14942256,124858104,93643578,85845451,29722507,2045827328,12]⟩,
 ⟨[bH,ak,aS,ew],[1,1,1,64]⟩,
 ⟨[aK,ai,a8,cQ,aV,aj,bM,aG,ch,bN,cO,bf,aU,ba],[11876601,68776689,11286890,20638851,1520537,28583737,21145696,13023358,21145696,21012276,12449803,833494912,23400152,2]⟩,
 ⟨[aK,ai,a8,aj,aM,aI,bH,a9,ab,aG,av,cO,bf,b9,aw,ba],[15907729,61221278,41508534,36139148,7048566,3524283,133420,24669979,15110822,13023358,21145696,10929266,833494912,25939806,241773152,2]⟩,
 ⟨[aK,ai,ap,aj,aM,aI,a9,aP,aG,ch,bN,bG,cO,bf,cw,ba],[32594258,43580542,31125345,5099671,1127228,5850038,5850038,18384395,6511679,10572848,10506138,28336861,5464633,416747456,294150320,1]⟩,
 ⟨[cQ,al,aF,aq,bj,bJ],[1,1,1,1,2,2]⟩,
 ⟨[ai,a8,al,aD,aj,bM,ak,a9,ab,aF,aT,av,ao,aw,bj,cm,ba],[86367284,84121333,34969068,14168430,59673355,34612651,19535037,17550114,33595499,18575169,16037482,31718544,19735167,537527984,37150338,32074964,3]⟩]=true:=by decide +kernel
private theorem dK:FQ.YKv 21 [
 ⟨[aK,ai,a8,al,aD,aj,ak,a9,ab,aF,aX,av,ao,aw,cP,a_,ba],[6191723,26116181,38732099,13483374,12741551,22564032,6511679,5850038,16544327,8018741,8018741,18591589,14597130,264709232,16037482,16037482,1]⟩,
 ⟨[aK,ai,a8,al,aD,aj,aM,ak,a9,ab,aB,av,ao,aw,bl,ba],[34612651,86367284,84121333,356417,14168430,59673355,16037482,19535037,17550114,33595499,16037482,31718544,19735167,537527984,32074964,3]⟩,
 ⟨[a8,aD,aF,aq,aX,av,ao,aJ,bG,bA,bx,a_,bJ],[1,1,2,1,1,1,1,1,1,3,2,4,2]⟩,
 ⟨[aK,ai,a8,aV,aj,ak,a9,ab,aB,aT,aN,av,ao,aw,aR,bI,cm,ba],[44058271,91090094,65230093,23257633,54950545,19535037,17550114,24149879,39651532,25483102,14168430,17550114,5566737,386398064,79303064,28336860,50966204,3]⟩,
 ⟨[aK,ai,a8,aV,aj,aM,ak,a9,ab,aB,aN,av,ao,aw,bI,bl,ba],[44058271,91090094,65230093,23257633,54950545,25483102,19535037,17550114,24149879,39651532,14168430,17550114,5566737,386398064,28336860,79303064,3]⟩,
 ⟨[aK,ai,cg,aj,bM,ak,ab,aS,aN,aJ,aw,bA,bB,aU,aL,ba],[31253132,44707770,37183178,3972443,10572848,10506138,16544327,3994459,10572848,35634257,264709232,41098890,21145696,11700076,255645376,1]⟩,
 ⟨[aK,ai,a8,cg,aD,aj,bo,ab,aG,av,aw,bA,aU,b7,ba],[6191723,34134922,6657135,16037482,10572848,14545291,66710,16544327,6578389,10572848,264709232,5464633,11700076,421016896,1]⟩,
 ⟨[aK,ai,a8,aj,aM,aI,ak,a9,ab,av,ao,aw,bA,b9,ba],[26593910,86367284,84121333,59673355,16037482,8018741,19535037,39737285,33595499,31718544,19735167,537527984,16393899,44374342,3]⟩,
 ⟨[aK,ai,a8,aj,aM,ak,aB,aS,aN,aR,bI,bC,aU,aL,cy,ba],[45472100,68776689,11286890,28583737,33088654,21012276,54234350,7988918,21145696,108468700,42291392,43305084,23400152,511290752,12449803,2]⟩,
 ⟨[aK,ai,a8,aj,ak,ab,aB,aS,aN,aw,aR,bI,bC,aU,aL,eA,ba],[6191723,26116181,38732099,22564032,10506138,16544327,10572848,3994459,10572848,264709232,21145696,21145696,5108215,11700076,255645376,18591589,1]⟩,
 ⟨[aK,ai,a8,al,aD,aj,aM,bo,ab,aB,aG,av,aw,aR,aU,b7,ba],[34612651,86367284,84121333,356417,31718544,59673355,16037482,200130,33595499,16037482,19735167,31718544,537527984,32074964,35100228,1263050688,3]⟩,
 ⟨[aK,ai,a8,al,aj,aM,ak,a9,ab,aB,av,ao,aw,aR,b9,ba],[34612651,86367284,84121333,356417,59673355,16037482,19535037,31718544,33595499,16037482,31718544,19735167,537527984,32074964,28336860,3]⟩]=true:=by decide +kernel
private theorem dL:FQ.YKv 21 [
 ⟨[aK,ai,ap,al,aj,aI,ak,a9,aP,aq,av,ao,am,bG,cw,ba],[32594258,43580542,31125345,5464633,5099671,1574270,6511679,5850038,18384395,3148540,4275768,281309,6297080,38077262,294150320,1]⟩,
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,bj,ef,ba],[189237462,190104918,91090094,48680213,6511679,5850038,68776689,138599646,149172494,189885805,46040639,10572848,96940132,1100427024,277199292,287772140,1]⟩,
 ⟨[ai,a8,al,aj,bM,aI,ak,a9,aF,aS,aT,am,bD,bj,fW,aL,ba],[68776689,11286890,13867092,28583737,21322221,24149879,45911882,11700076,2937826,32888524,45538457,21145696,12449803,5875652,112222610,2104865536,2]⟩,
 ⟨[bu,a8,ap,aD,aj,bo,ab,aG,bV,aA,aO,b7],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,ei,a_,ba],[189237462,190104918,91090094,48680213,6511679,5850038,68776689,138599646,149172494,189885805,46040639,10572848,96940132,1100427024,287772140,277199292,1]⟩,
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,gD,g6,ba],[189237462,190104918,91090094,48680213,6511679,5850038,68776689,138599646,149172494,189885805,46040639,10572848,96940132,1100427024,287772140,277199292,1]⟩,
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,cZ,hE,ba],[189237462,190104918,91090094,48680213,6511679,5850038,68776689,138599646,149172494,189885805,46040639,10572848,96940132,1100427024,287772140,277199292,1]⟩,
 ⟨[aK,ai,a8,al,aD,aj,ak,a9,ab,aB,aq,ao,am,aA,aO,hI,ba],[11513789,28777214,28087967,178209,4758452,19902999,6511679,5850038,11222261,5286424,5286424,17222521,10572848,10608490,179556176,10572848,1]⟩,
 ⟨[aK,ai,a8,aV,aj,ak,ab,aB,aS,aT,am,aO,eK,el,aU,aL,ba],[55758347,96940132,41829941,52507823,49100507,31518414,12449803,68901722,11983377,37183178,31718544,199196848,137803444,106084900,35100228,766936128,3]⟩,
 ⟨[bu,a8,ap,aD,aj,bo,ab,aG,bV,aA,aO,b7],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[aK,ai,a8,aj,ak,a9,ab,aB,aq,ao,am,aA,aO,eK,el,b9,ba],[57925363,144064279,139726999,99336786,32558395,52507823,55754887,27323165,25541075,85043351,52864240,52507823,892078192,54646330,1782090,46515266,5]⟩,
 ⟨[aX,am,eB,gK],[1,1,1,2]⟩]=true:=by decide +kernel
private theorem dM:FQ.YKv 21 [
 ⟨[aK,ai,a8,aV,aj,ak,ab,aB,aS,aT,aN,aO,bl,eB,fi,aU,aL,ba],[55758347,96940132,41829941,52507823,49100507,31518414,12449803,68901722,11983377,37183178,31718544,199196848,137803444,74366356,63437088,35100228,766936128,3]⟩,
 ⟨[bu,a8,ap,aD,aj,bo,ab,aG,bV,aA,aO,b7],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[aK,ai,a8,aj,ak,a9,ab,aB,aq,aN,ao,aA,aO,ei,bl,fi,b9,ba],[57925363,144064279,139726999,99336786,32558395,52507823,55754887,27323165,25541075,52864240,85043351,52507823,892078192,51082150,54646330,105728480,46515266,5]⟩,
 ⟨[bu,a8,ap,aD,aj,ab,ao,bV,aA,eC],[2,9,1,1,2,4,2,5,1,64]⟩,
 ⟨[aK,ai,aj,ak,aP,aB,aS,aT,aJ,am,aR,bK,aU,aL,gN,eD,ba],[98980566,48036338,643875,10506138,27295987,54413162,3994459,43840314,48948529,10572848,108826324,98253476,11700076,255645376,47168882,436735792,1]⟩,
 ⟨[bu,a8,aj,ak,bW,ab,aB,aS,aT,aJ,bD,aO,aR,bK,aU,aL,gS],[1,7,1,10,5,2,3,10,3,3,5,32,6,6,10,640,8]⟩,
 ⟨[bu,a8,ap,aD,aj,bo,ab,aG,bV,aA,aO,b7],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[a8,aI,a9,aF,aJ,b9,bA,a_],[1,1,1,2,1,2,3,4]⟩,
 ⟨[aK,ai,a8,aV,aj,ak,a9,ab,aB,aT,ao,am,aA,aO,bK,bl,ba],[44058271,91090094,65230093,23257633,54950545,19535037,17550114,24149879,39651532,7932988,23116851,31718544,17550114,386398064,47584520,79303064,3]⟩,
 ⟨[bu,a8,ap,aj,a9,ab,ao,bV,aA,b9,eC],[2,9,1,2,1,4,2,5,1,2,64]⟩,
 ⟨[aK,ai,ak,aP,aB,aS,aT,am,aR,bK,bC,bQ,aL,gT,eD,aW,ba],[51319787,48680213,10506138,28583737,55700912,3994459,45128064,10572848,111401824,100828976,50236279,11700076,255645376,49100507,457339792,51524029,1]⟩,
 ⟨[a9,b9,cx],[1,2,1]⟩]=true:=by decide +kernel
private theorem dN:FQ.YKv 21 [
 ⟨[ai,a8,aj,ak,bW,ab,aB,aS,am,bD,aO,aR,bK,bC,bQ,aL,gV,ba],[46040639,102231090,51319787,45779168,12383446,45472100,21145696,32755810,21145696,12383446,727553600,42291392,21145696,10216430,48167044,2096371840,68141793,2]⟩,
 ⟨[bu,a8,ap,aj,bo,a9,ab,aG,bV,aA,aO,b9,b7],[2,9,1,2,2,1,4,2,5,1,64,2,128]⟩,
 ⟨[ai,a8,al,aj,aI,ak,a9,ab,aF,aq,ao,am,aA,aO,cF,a_,ba],[28777214,28087967,23205787,19902999,11513789,6511679,22122279,11222261,17741154,5286424,17222521,10572848,10608490,179556176,32544482,35482308,1]⟩,
 ⟨[aK,ai,a8,aj,ak,a9,ab,aB,aT,ao,am,aA,aO,bK,bC,bl,ba],[44058271,91090094,65230093,54950545,19535037,17550114,24149879,39651532,7932988,23116851,31718544,17550114,386398064,47584520,23257633,79303064,3]⟩,
 ⟨[ai,a8,ap,al,ak,a9,aP,aF,aq,ao,am,aA,bm,bP,cZ,a_,ba],[48680213,171908909,3630758,65514849,6511679,5850038,28583737,60050216,70623064,7705617,10572848,5850038,54950545,457339792,130673280,120100432,1]⟩,
 ⟨[ai,aV,ak,a9,aP,aS,aq,aJ,am,aA,bm,bE,bP,aL,aW,hV,ba],[146040639,32764043,116518618,17550114,85751211,96983581,31718544,10892274,31718544,17550114,14726095,30025108,1372019376,6206949184,84775433,31718544,3]⟩,
 ⟨[aX,am,hW,hO],[1,1,1,2]⟩,
 ⟨[ai,aV,ak,a9,aP,aB,aS,aq,aN,aJ,aA,bE,bP,aL,aW,cZ,bl,hP,ba],[48680213,18775265,42766498,5850038,28583737,5890438,36254819,4682410,10572848,3630758,5850038,10990109,457339792,2320308416,47893271,9364820,11780876,21145696,1]⟩,
 ⟨[ai,aV,aI,ak,a9,aP,aS,aT,aJ,am,bD,bE,bP,aL,aW,el,ba],[48680213,1103951,29452190,78109126,5850038,28583737,71597447,48331532,3630758,10572848,23602152,5099671,457339792,4582236608,47893271,107235912,1]⟩,
 ⟨[aK,ai,al,aI,ak,a9,aP,aS,aq,am,bD,bm,bP,aL,cH,cx,ba],[15504910,48680213,5464633,2643212,42363822,5850038,28583737,35852143,5286424,10572848,15928842,33171665,457339792,2294537152,81162631,19135668,1]⟩,
 ⟨[ai,a8,al,aj,bM,aI,ak,a9,aF,aG,aq,am,aA,bm,b7,bj,ba],[206330067,258305890,97712581,85751211,63966663,16338332,25513036,35100228,64924783,13557038,31718544,63437088,18761896,56111305,867650432,129849566,6]⟩,
 ⟨[aK,ai,a8,aV,aj,a9,aB,aG,fs,aq,am,aA,bm,bE,b7,aR,ft,ba],[63966663,206330067,160275898,15269078,85751211,35100228,31718544,39070074,25513036,31718544,63437088,35100228,31603807,8169166,2500484736,63437088,816417152,6]⟩]=true:=by decide +kernel
private theorem dP:FQ.YKv 21 [
 ⟨[aK,ai,a8,al,aD,aj,ak,a9,ab,bZ,aq,am,aA,cB,c9,fk,ba],[46996097,138599646,161585531,27323165,39651532,104801419,32558395,29250190,66684153,117831149,52864240,52864240,68901722,1066946448,3770596768,52864240,5]⟩,
 ⟨[aX,am,eL,bx],[1,1,1,2]⟩,
 ⟨[aK,ai,a8,aV,aD,aj,ak,a9,ab,aB,bZ,aN,aA,aR,cB,c9,bB,ba],[68141793,149172494,119294139,25541075,7932988,94228571,32558395,29250190,45538457,52864240,54394061,52864240,37183178,105728480,728615312,1740609952,105728480,5]⟩,
 ⟨[aK,ai,a8,aV,aj,ak,a9,aP,aB,aq,am,aA,bm,bE,aR,g7,ba],[78510365,281885275,177549096,29396796,107556429,52093432,46800304,13557038,42291392,42291392,84582784,46800304,39878903,15411234,84582784,216912608,8]⟩,
 ⟨[bH,ak,aS,ew],[1,1,1,64]⟩,
 ⟨[aK,ai,cg,cQ,aj,bM,aG,ch,bN,cO,aW,bf,aU,aZ],[1550181,36559592,3413076,8511797,13362434,9649489,6493428,9649489,9592586,8740360,12006189,415579392,11859514,1]⟩,
 ⟨[aK,ai,a8,aj,aM,aI,bH,a9,ab,aG,av,bf,b9,aw,bA,aZ],[34517087,175751702,102386266,123780454,36779698,18389849,341418,76286783,66733244,38960568,57896934,2493476352,81416482,1067731904,52442160,6]⟩,
 ⟨[aK,ai,cg,aj,bH,a9,aG,av,cO,aW,bf,b9,bC,aZ],[2687873,35421900,1137692,14500126,56903,9649489,6493428,9649489,17252157,7455421,415579392,7439464,8511797,1]⟩,
 ⟨[ai,aj,aM,aI,a9,aP,aG,ch,bN,bL,bG,cO,aW,bf,cw,aZ],[42861364,7060662,2210025,5929757,5929757,16016620,6493428,9649489,9592586,1031859,23350251,7708501,37213277,415579392,256265920,1]⟩,
 ⟨[cH,aW],[1,1]⟩,
 ⟨[bH,ak,aS,ew],[1,1,1,64]⟩,
 ⟨[aK,ai,bH,a9,aG,av,cW,eh,hJ,bA,fQ,cy,bf,aZ],[50077974,49922026,56903,5929757,6493428,9649489,65455925,3719732,15068972,8740360,17252157,16683311,415579392,1]⟩]=true:=by decide +kernel
private theorem dQ:FQ.YKv 21 [
 ⟨[cQ,al,aF,aq,bj,bJ],[1,1,1,1,2,2]⟩,
 ⟨[ai,a8,al,aD,aj,aI,ak,a9,ab,aF,aX,av,ao,bj,aw,bx,aZ],[52453951,58648554,46622061,31205059,47390101,5375746,12986856,11859514,34504314,29141341,18389849,37688827,31490511,58282682,552069024,36779698,2]⟩,
 ⟨[ai,a8,al,aD,aj,aI,ak,a9,ab,aF,aT,aN,av,bj,aw,cm,bB,aZ],[31475394,8330603,18062612,10354111,18446632,13184710,6493428,5929757,6755320,9322252,10496837,6550331,3099158,18644504,108085120,20993674,13100662,1]⟩,
 ⟨[ai,ap,al,aj,aI,ak,a9,aP,aF,aq,av,am,bG,aW,bj,cw,aZ],[90494793,6835783,22252785,9349259,5661198,12986856,11859514,41577370,4772065,6550331,6198316,13100662,82632015,86679031,9544130,665237920,2]⟩,
 ⟨[aK,ai,a8,al,aD,aj,ak,a9,ab,aF,aX,av,ao,aw,cP,a_,aZ],[5375746,52453951,58648554,35870569,25829313,47390101,12986856,11859514,34504314,18389849,18389849,37688827,31490511,552069024,36779698,36779698,2]⟩,
 ⟨[aK,ai,a8,al,aD,aj,aM,ak,a9,ab,aB,av,ao,aw,bl,aZ],[26453468,87875851,51193133,7831231,11159196,61890227,18389849,19480284,17789271,33366622,18389849,28948467,19650993,533865952,36779698,3]⟩,
 ⟨[aK,ai,a8,aD,aj,ak,a9,ab,aF,aX,av,ao,aw,bA,bx,a_,aZ],[5375746,52453951,58648554,25829313,47390101,12986856,11859514,34504314,18389849,18389849,37688827,31490511,552069024,35870569,36779698,36779698,2]⟩,
 ⟨[aK,ai,a8,aV,aj,aM,ak,a9,ab,aB,aN,av,ao,aw,bI,bl,aZ],[11297644,30531861,12104735,3589143,19390165,8609771,6493428,5929757,8642386,12329503,3719732,5929757,2830599,138278176,7439464,24659006,1]⟩,
 ⟨[ai,cg,aj,bM,ak,ab,aS,aN,aJ,aW,aw,bA,bB,aU,aL,aZ],[45071389,37688827,4850637,9649489,9592586,17252157,3099158,9649489,6961616,39091761,276034512,15701976,19298978,11859514,198346112,1]⟩,
 ⟨[aK,ai,cg,aD,aj,bo,ab,aG,av,aW,aw,bA,aU,b7,aZ],[2687873,35421900,18389849,9649489,14500126,56903,17252157,6550331,9649489,7455421,276034512,8740360,11859514,419221184,1]⟩,
 ⟨[aK,ai,a8,aj,aM,aI,ak,a9,ab,av,ao,aw,bA,b9,aZ],[34517087,175751702,102386266,123780454,36779698,18389849,38960568,76286783,66733244,57896934,39301986,1067731904,52442160,81416482,6]⟩,
 ⟨[aK,ai,cg,aM,ak,aB,aS,aN,aW,aR,bI,bC,aU,aL,cy,aZ],[19940030,49922026,30137944,17252157,9592586,26901646,3099158,9649489,65455925,53803292,19298978,18161286,11859514,198346112,22102794,1]⟩]=true:=by decide +kernel
private theorem dU:FQ.YKv 21 [
 ⟨[aK,ai,a8,aj,ak,ab,aB,aS,aN,aR,aw,bI,bC,aU,aL,eA,aZ],[5375746,52453951,58648554,47390101,19185172,34504314,19298978,6198316,19298978,38597956,552069024,38597956,1818258,23719028,396692224,37688827,2]⟩,
 ⟨[aK,ai,a8,al,aD,aj,aM,bo,ab,aB,aG,av,aR,aw,aU,b7,aZ],[26453468,87875851,51193133,7831231,28948467,61890227,18389849,170709,33366622,18389849,19650993,28948467,36779698,533865952,35578542,1257663552,3]⟩,
 ⟨[aK,ai,a8,al,aj,aM,ak,a9,ab,aX,av,ao,aw,b9,bx,aZ],[31829214,140329802,109841687,43701800,109280328,18389849,32467140,66637294,67870936,18389849,66637294,51141504,1085934976,73977018,36779698,5]⟩,
 ⟨[aK,ai,a8,aj,aM,ak,a9,ab,aB,aN,av,aR,aw,bC,bB,bQ,aZ],[13184710,31475394,8330603,18446632,10496837,6493428,3099158,6755320,17047168,6550331,3099158,34094336,108085120,8306808,13100662,5661198,1]⟩,
 ⟨[aK,ai,a8,al,aj,aM,aI,ak,a9,ab,av,ao,aw,cF,aZ],[34517087,175751702,102386266,52442160,123780454,36779698,18389849,38960568,76286783,66733244,57896934,39301986,1067731904,81416482,6]⟩,
 ⟨[ai,ap,al,aj,aI,ak,a9,aP,aq,av,ao,am,bG,aW,cw,aZ],[128584092,3095577,26221080,21181986,3719732,19480284,17789271,48049860,7439464,14069539,4772065,14878928,107245795,108544254,768797760,3]⟩,
 ⟨[aK,ai,al,aj,ak,a9,ab,av,ao,cH,eh,hK,aw,aZ],[26453468,87875851,26221080,61890227,19480284,17789271,33366622,28948467,19650993,51193133,11159196,18389849,533865952,3]⟩,
 ⟨[ai,ap,al,aj,aI,ak,a9,aP,aq,av,am,bG,cW,cx,cw,aZ],[180989586,8899501,34961440,18698518,6550331,25973712,23719028,83154740,13100662,12396632,26201324,165264030,178130127,4772065,1330475840,4]⟩,
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,bj,ef,aZ],[183998257,198836240,91595583,49922026,6493428,5929757,69706108,140329802,149979291,191951522,49766078,9649489,97525340,1115297728,280659604,290309093,1]⟩,
 ⟨[ai,al,aj,bM,aI,ak,a9,aF,aS,aT,aJ,am,bD,bj,fW,aL,aZ],[34853054,18068575,15068972,12156488,12963579,23660230,5929757,4148178,17166802,24285979,5180037,9649489,7033822,8296356,58221447,1098675328,1]⟩,
 ⟨[bu,a8,ap,aD,aj,bo,ab,aG,bV,aA,aO,b7],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,ei,a_,aZ],[183998257,198836240,91595583,49922026,6493428,5929757,69706108,140329802,149979291,191951522,49766078,9649489,97525340,1115297728,290309093,280659604,1]⟩]=true:=by decide +kernel
private theorem dV:FQ.YKv 21 [
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,gD,g6,aZ],[183998257,198836240,91595583,49922026,6493428,5929757,69706108,140329802,149979291,191951522,49766078,9649489,97525340,1115297728,290309093,280659604,1]⟩,
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,cZ,hE,aZ],[183998257,198836240,91595583,49922026,6493428,5929757,69706108,140329802,149979291,191951522,49766078,9649489,97525340,1115297728,290309093,280659604,1]⟩,
 ⟨[aK,ai,a8,al,aD,aj,ak,a9,ab,aB,aq,ao,am,aA,aO,hI,aZ],[82957406,290309093,181085418,39156155,45028551,208911167,64934280,59297570,116442894,48247445,48247445,177660662,96494890,104326121,1863086304,96494890,10]⟩,
 ⟨[aK,ai,a8,aV,aj,ak,a9,ab,aB,aT,ao,am,aA,aO,eK,el,aZ],[11297644,30531861,12104735,3589143,19390165,6493428,5929757,8642386,12329503,2680014,8760356,9649489,5929757,138278176,24659006,15009517,1]⟩,
 ⟨[aX,am,eB,gK],[1,1,1,2]⟩,
 ⟨[aK,ai,a8,aV,aj,ak,a9,ab,aB,aT,aN,ao,aA,aO,bl,eB,fi,aZ],[11297644,30531861,12104735,3589143,19390165,6493428,5929757,8642386,12329503,2680014,9649489,8760356,5929757,138278176,24659006,5360028,19298978,1]⟩,
 ⟨[bu,a8,ap,aD,aj,ab,ao,bV,aA,eC],[2,9,1,1,2,4,2,5,1,64]⟩,
 ⟨[aK,ai,aj,ak,aP,aB,aS,aT,aJ,am,aR,bK,aU,aL,gN,eD,aZ],[128127628,82687357,17156695,19185172,25962498,79765790,6198316,60466812,62285070,19298978,159531580,140232602,23719028,396692224,53011391,415399968,2]⟩,
 ⟨[bu,a8,aj,ak,bW,ab,aB,aS,aT,aJ,bD,aO,aR,bK,aU,aL,gS],[1,7,1,10,5,2,3,10,3,3,5,32,6,6,10,640,8]⟩,
 ⟨[bu,a8,ap,aD,aj,bo,ab,aG,bV,aA,aO,b7],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[a8,aI,a9,aF,aJ,b9,bA,a_],[1,1,1,2,1,2,3,4]⟩,
 ⟨[aK,ai,a8,aV,aj,ak,a9,ab,aB,aT,ao,am,aA,aO,bK,bl,aZ],[11297644,30531861,12104735,3589143,19390165,6493428,5929757,8642386,12329503,2680014,8760356,9649489,5929757,138278176,15009517,24659006,1]⟩]=true:=by decide +kernel
private theorem dW:FQ.YKv 21 [
 ⟨[bu,a8,ap,aj,a9,ab,ao,bV,aA,b9,eC],[2,9,1,2,1,4,2,5,1,2,64]⟩,
 ⟨[aK,ai,ak,aP,aB,aS,aT,am,aR,bK,bC,bQ,aL,gT,aW,eD,aZ],[50077974,49922026,9592586,30137944,57039590,3099158,47390101,9649489,114079180,104429691,48299230,11859514,198346112,52240738,65455925,482207104,1]⟩,
 ⟨[a9,b9,cx],[1,2,1]⟩,
 ⟨[ai,a8,aj,ak,bW,ab,aB,aS,am,bD,aO,aR,bK,bC,bQ,aL,gV,aZ],[24883039,34700023,25038987,14968332,2687873,19940030,9649489,8474904,9649489,2687873,319040480,19298978,9649489,909129,17235260,542393856,25564096,1]⟩,
 ⟨[bu,a8,ap,aj,bo,a9,ab,aG,bV,aA,aO,b9,b7],[2,9,1,2,2,1,4,2,5,1,64,2,128]⟩,
 ⟨[ai,a8,al,aj,aI,ak,a9,ab,aF,aq,ao,am,aA,aO,cF,a_,aZ],[290309093,181085418,205070967,208911167,82957406,64934280,187283527,116442894,117667367,48247445,177660662,96494890,104326121,1863086304,255971914,235334734,10]⟩,
 ⟨[aK,ai,a8,aj,ak,a9,ab,aB,aT,ao,am,aA,aO,bK,bC,bl,aZ],[11297644,30531861,12104735,19390165,6493428,5929757,8642386,12329503,2680014,8760356,9649489,5929757,138278176,15009517,3589143,24659006,1]⟩,
 ⟨[ai,a8,ap,al,ak,a9,aP,aF,aq,ao,am,aA,bm,bP,cZ,a_,aZ],[49922026,175318576,8092521,73971517,6493428,5929757,30137944,65231157,74880646,8760356,9649489,5929757,58170495,482207104,140111803,130462314,1]⟩,
 ⟨[ai,aV,ak,a9,aP,aB,aS,aq,aJ,am,aA,bE,bP,aL,aW,cZ,bl,aZ],[49922026,11008754,44269468,5929757,30137944,4573437,37776040,5076052,8092521,9649489,5929757,11634099,482207104,2417666560,57363404,502615,9146874,1]⟩,
 ⟨[ai,al,aI,ak,a9,aP,aS,aT,aJ,am,bD,bE,bP,aL,aW,el,aZ],[49922026,2711557,22867185,71710090,5929757,30137944,65216662,36084881,8092521,9649489,16937428,7060662,482207104,4173866368,57363404,81819251,1]⟩,
 ⟨[aK,ai,al,aI,ak,a9,aP,aS,aq,am,bD,bm,bP,aL,cH,cx,aZ],[154164887,599064312,104884320,28948467,533244076,71157084,361655328,455322940,57896934,115793868,209066522,417822334,5786485248,29140668160,885818236,251275139,12]⟩,
 ⟨[ai,a8,al,aj,bM,aI,a9,ab,aF,aG,aq,am,aA,bm,b7,bj,fu,aZ],[266065189,235049440,118031199,133311019,68570851,9067712,47438056,25518486,48108319,51947424,38597956,77195912,38370344,56363191,3324635136,96216638,408295776,8]⟩]=true:=by decide +kernel
private theorem dY:FQ.YKv 21 [
 ⟨[ai,a8,ap,al,aI,a9,aP,aF,aG,aq,am,aA,bm,b7,bj,eo,fv,aZ],[49922026,170784720,8092521,72838053,1133464,5929757,30137944,64097693,6493428,71480254,9649489,4796293,57037031,415579392,128195386,482207104,133311019,1]⟩,
 ⟨[ai,ap,al,bM,aI,ak,a9,aP,aF,aS,aT,am,bD,bj,eo,ep,fz,aZ],[49922026,65455925,73164426,57363404,58170495,114074062,5929757,30137944,64424066,107580634,99630839,9649489,52240738,128848132,482207104,6885160576,208911167,1]⟩,
 ⟨[ai,a8,al,aj,bM,aI,ak,a9,aF,aG,aq,am,aA,bm,bj,es,aZ],[69706108,67268522,34824151,30137944,13952902,6520009,8506162,11859514,17343431,4480694,9649489,19298978,5339505,19407149,34686862,286764416,2]⟩,
 ⟨[aK,ai,al,aD,aj,a9,aF,aG,aq,am,aA,bm,bE,b7,fk,a_,aZ],[13038134,418236648,39261998,70679278,180827664,71157084,18658524,77921136,134452392,115793868,141836362,15540111,42140423,4986952704,153110916,37317048,12]⟩,
 ⟨[aK,ai,a8,aD,aj,ak,a9,aB,aG,aq,am,aA,bm,bE,b7,bl,aZ],[25283360,139412216,40562272,2622444,60275888,17012324,23719028,19298978,8961388,19298978,38597956,26341472,15320605,7831231,573528832,38597956,4]⟩,
 ⟨[aK,ai,ap,al,aj,aI,a9,aP,aG,fs,aT,am,bD,bP,b7,eL,ft,aZ],[36181418,42861364,37213277,8740360,7060662,36988509,5929757,16016620,6493428,71710090,64327529,9649489,31058752,256265920,415579392,138304547,2294722880,1]⟩,
 ⟨[aX,am,eL,bx],[1,1,1,2]⟩,
 ⟨[aK,ai,a8,aV,aD,aj,ak,a9,ab,aB,bZ,aN,aA,aR,cB,c9,bB,aZ],[51128192,149979291,71243731,4545645,8040042,99630839,32467140,29648785,48571958,48247445,59881864,48247445,37688827,96494890,777151328,1916219648,96494890,5]⟩,
 ⟨[aK,ai,a8,aV,aj,ak,a9,aP,aB,aq,am,aA,bm,bE,aR,g7,aZ],[49090567,285545473,76748320,3716500,113830735,51947424,47438056,13442082,38597956,38597956,77195912,47438056,36268195,17520712,77195912,215073312,8]⟩,
 ⟨[bH,ak,aS,ew],[1,1,1,64]⟩,
 ⟨[aK,ai,cg,cQ,aj,bM,aG,ch,bN,cO,aW,bf,aU,aY],[1049057,37717889,1484995,9604579,14050317,10099577,6517487,10099577,10079672,7497531,8526746,417119168,10653042,1]⟩,
 ⟨[aK,ai,a8,aj,aM,aI,bH,a9,ab,aG,av,cO,bf,b9,aw,aY],[3227318,33856365,6919350,17911841,3366526,1683263,19905,11782840,6238053,6517487,10099577,7497531,417119168,12912638,99808848,1]⟩]=true:=by decide +kernel
private theorem dZ:FQ.YKv 21 [
 ⟨[ai,aj,aM,aI,a9,aP,aG,ch,bN,bL,bG,cO,aW,bf,cw,aY],[46769003,4999203,553465,5326521,5326521,19587223,6517487,10099577,10079672,3229001,31867338,4268530,44731202,417119168,313395568,1]⟩,
 ⟨[cH,aW],[1,1]⟩,
 ⟨[bH,ak,aS,ew],[1,1,1,64]⟩,
 ⟨[aK,ai,aj,aI,a9,aG,ch,bN,cW,cx,bA,fQ,cy,bf,aY],[27192753,73950783,29585629,10099577,10653042,13034974,20199154,20159344,11113512,553465,14995062,34204220,13510067,834238336,2]⟩,
 ⟨[cQ,al,aF,aq,bj,bJ],[1,1,1,1,2,2]⟩,
 ⟨[ai,a8,al,aD,aj,aI,ak,a9,ab,aF,aX,av,ao,bj,aw,bx,aY],[56848673,57294928,38768391,30231331,46687739,3088110,13034974,10653042,34204220,23773329,17597109,37796263,30671893,47546658,547267520,35194218,2]⟩,
 ⟨[ai,a8,al,aD,aj,aI,ak,a9,ab,aF,aT,aN,av,bj,aw,cm,bB,aY],[100608956,24598606,42816640,30011050,54695662,35304058,19552461,15979563,20634437,20324047,30671893,19612176,10686555,40648094,330150992,61343786,39224352,3]⟩,
 ⟨[ai,ap,al,aj,aI,ak,a9,aP,aF,aq,av,am,bG,aW,bj,cw,aY],[47028979,3488977,7757507,4739227,1764336,6517487,5326521,20107175,259976,3268696,3562185,6537392,40477981,42282129,519952,321714800,1]⟩,
 ⟨[aK,ai,a8,al,aD,aj,ak,a9,ab,aF,aX,av,ao,aw,cP,a_,aY],[3088110,56848673,57294928,32592171,27143221,46687739,13034974,10653042,34204220,17597109,17597109,37796263,30671893,547267520,35194218,35194218,2]⟩,
 ⟨[aK,ai,a8,al,aD,aj,aM,ak,a9,ab,aB,av,ao,aw,bl,aY],[7409758,31357188,16916058,1631828,4773056,20411018,5865703,6517487,5326521,11236407,5865703,10099577,6537392,179782512,11731406,1]⟩,
 ⟨[a8,aD,aF,aq,aX,av,ao,aJ,bG,bA,bx,a_,bJ],[1,1,2,1,1,1,1,1,1,3,2,4,2]⟩,
 ⟨[aK,ai,a8,aV,aj,ak,a9,ab,aB,aT,aN,av,ao,aR,aw,bI,cm,aY],[31775386,98844620,31655950,18969796,56459998,19552461,15979563,24163109,41462389,27143221,14319168,15979563,5293008,82924778,386609744,28638336,54286442,3]⟩]=true:=by decide +kernel
private theorem e5:FQ.YKv 21 [
 ⟨[aK,ai,a8,aV,aj,aM,ak,a9,ab,aB,aN,av,ao,aw,bI,bl,aY],[31775386,98844620,31655950,18969796,56459998,27143221,19552461,15979563,24163109,41462389,14319168,15979563,5293008,386609744,28638336,82924778,3]⟩,
 ⟨[ai,cg,aj,bM,ak,ab,aS,aN,aJ,aW,aw,bA,bB,aU,aL,aY],[47322468,37796263,4445738,10099577,10079672,17102110,3562185,10099577,8555522,38389540,273633760,16053053,20199154,10653042,227979840,1]⟩,
 ⟨[aK,ai,cg,aD,aj,bo,ab,aG,av,aW,aw,bA,aU,b7,aY],[1544055,37222891,17597109,10099577,14545315,19905,17102110,6537392,10099577,6546754,273633760,7497531,10653042,418393088,1]⟩,
 ⟨[aK,ai,a8,aj,aM,aI,ak,a9,ab,av,ao,aw,bA,b9,aY],[8953813,62714376,33832116,40822036,11731406,5865703,13034974,26064857,22472814,20199154,13074784,359565024,14995062,30823630,2]⟩,
 ⟨[aK,ai,cg,aM,ak,aB,aS,aN,aW,aR,bI,bC,aU,aL,cy,aY],[18646165,51768206,29585629,17102110,10079672,27201687,3562185,10099577,64728014,54403374,20199154,19704156,10653042,227979840,21547848,1]⟩,
 ⟨[aK,ai,a8,aj,ak,ab,aB,aS,aN,aR,aw,bI,bC,aU,aL,eA,aY],[3088110,56848673,57294928,46687739,20159344,34204220,20199154,7124370,20199154,40398308,547267520,40398308,5204092,21306084,455959680,37796263,2]⟩,
 ⟨[aK,ai,a8,al,aD,aj,aM,bo,ab,aB,aG,av,aR,aw,aU,b7,aY],[7409758,31357188,16916058,1631828,10099577,20411018,5865703,19905,11236407,5865703,6537392,10099577,11731406,179782512,10653042,418393088,1]⟩,
 ⟨[aK,ai,a8,al,aj,aM,ak,a9,ab,aX,av,ao,aw,b9,bx,aY],[25317384,150920237,108043102,37487655,107920793,17597109,32587435,68094994,67913441,17597109,68094994,50284069,1086615056,82924778,35194218,5]⟩,
 ⟨[aK,ai,a8,aj,aM,ak,a9,ab,aB,aN,av,ao,aR,aw,bC,bB,aY],[31775386,98844620,31655950,56459998,27143221,19552461,15979563,24163109,41462389,14319168,15979563,5293008,82924778,386609744,18969796,28638336,3]⟩,
 ⟨[ai,ap,al,aj,aI,ak,a9,aP,aq,av,ao,am,bG,aW,cw,aY],[140307009,9687003,22492593,14997609,4773056,19552461,15979563,58761669,9546112,11206507,519952,19092224,119614111,124506603,940186704,3]⟩,
 ⟨[aK,ai,al,aj,ak,a9,ab,av,ao,cH,eh,hK,aw,aY],[7409758,31357188,7497531,20411018,6517487,5326521,11236407,10099577,6537392,16916058,4773056,5865703,179782512,1]⟩,
 ⟨[ai,ap,al,aj,aI,ak,a9,aP,aq,av,am,bG,cW,cx,cw,aY],[47028979,3358989,7497531,4739227,1634348,6517487,5326521,20107175,3268696,3562185,6537392,40477981,42412117,129988,321714800,1]⟩]=true:=by decide +kernel
private theorem e6:FQ.YKv 21 [
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,bj,ef,aY],[197649428,213722386,98844620,51768206,6517487,5326521,73950783,150920237,161019814,204780097,55304618,10099577,104171141,1183212528,301840474,311940051,1]⟩,
 ⟨[ai,al,aj,bM,aI,ak,a9,aF,aS,aT,aJ,am,bD,bj,fW,aL,aY],[73950783,30764084,29585629,24242733,24163109,47179478,10653042,4655510,34144504,47714287,11113512,20199154,13510067,9311020,115627728,2185248256,2]⟩,
 ⟨[bu,a8,ap,aD,aj,bo,ab,aG,bV,aA,aO,b7],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,ei,a_,aY],[197649428,213722386,98844620,51768206,6517487,5326521,73950783,150920237,161019814,204780097,55304618,10099577,104171141,1183212528,311940051,301840474,1]⟩,
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,gD,g6,aY],[197649428,213722386,98844620,51768206,6517487,5326521,73950783,150920237,161019814,204780097,55304618,10099577,104171141,1183212528,311940051,301840474,1]⟩,
 ⟨[a8,al,aD,aj,ak,a9,ab,aF,aq,ao,aJ,am,aA,aO,cZ,hE,aY],[197649428,213722386,98844620,51768206,6517487,5326521,73950783,150920237,161019814,204780097,55304618,10099577,104171141,1183212528,311940051,301840474,1]⟩,
 ⟨[aK,ai,a8,al,aD,aj,ak,a9,ab,aB,aq,ao,am,aA,aO,hI,aY],[70833922,311940051,175687896,24477425,52626047,205742009,65174870,53265210,115627728,50497885,50497885,176160664,100995770,105891257,1850043648,100995770,10]⟩,
 ⟨[aK,ai,a8,aV,aD,aj,ak,ab,aB,aT,am,aA,aO,eK,el,aU,aY],[77732486,204780097,34948472,73393877,10686555,105829139,39104922,34144504,118379063,57781601,60597462,10686555,546312064,236758126,176160664,63918252,6]⟩,
 ⟨[aK,ai,a8,aj,ak,a9,ab,aB,aq,ao,am,aA,aO,eK,el,b9,aY],[40312446,158417768,78052978,100423262,32587435,45602401,52918379,37487655,13010230,73393877,50497885,45602401,846694064,74975310,24477425,37939592,5]⟩,
 ⟨[aX,am,eB,gK],[1,1,1,2]⟩,
 ⟨[aK,ai,a8,aV,aD,aj,ak,ab,aB,aT,aN,aA,aO,bl,eB,fi,aU,aY],[77732486,204780097,34948472,73393877,10686555,105829139,39104922,34144504,118379063,57781601,60597462,10686555,546312064,236758126,115563202,121194924,63918252,6]⟩,
 ⟨[aK,ai,a8,aj,ak,a9,ab,aB,aq,aN,ao,aA,aO,ei,bl,fi,b9,aY],[40312446,158417768,78052978,100423262,32587435,45602401,52918379,37487655,13010230,50497885,73393877,45602401,846694064,26020460,74975310,100995770,37939592,5]⟩]=true:=by decide +kernel
private theorem e7:FQ.YKv 21 [
 ⟨[bu,a8,ap,aD,aj,ab,ao,bV,aA,eC],[2,9,1,1,2,4,2,5,1,64]⟩,
 ⟨[aK,ai,aj,ak,aP,aB,aS,aT,aJ,am,aR,bK,aU,aL,gN,eD,aY],[133290242,88098183,15438229,20159344,28294800,82698174,7124370,62499020,67703112,20199154,165396348,145197194,21306084,455959680,55952267,452716800,2]⟩,
 ⟨[bu,a8,aj,ak,bW,ab,aB,aS,aT,aJ,bD,aO,aR,bK,aU,aL,gS],[1,7,1,10,5,2,3,10,3,3,5,32,6,6,10,640,8]⟩,
 ⟨[bu,a8,ap,aD,aj,bo,ab,aG,bV,aA,aO,b7],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[a8,aI,a9,aF,aJ,b9,bA,a_],[1,1,1,2,1,2,3,4]⟩,
 ⟨[aK,ai,a8,aV,aj,ak,a9,ab,aB,aT,ao,am,aA,aO,bK,bl,aY],[31775386,98844620,31655950,18969796,56459998,19552461,15979563,24163109,41462389,11163658,21272571,30298731,15979563,386609744,52626047,82924778,3]⟩,
 ⟨[bu,a8,ap,aj,a9,ab,ao,bV,aA,b9,eC],[2,9,1,2,1,4,2,5,1,2,64]⟩,
 ⟨[aK,ai,ak,aP,aB,aS,aT,am,aR,bK,bC,bQ,aL,gT,aW,eD,aY],[48231794,51768206,10079672,29585629,56787316,3562185,46687739,10099577,113574632,103475055,49289785,10653042,227979840,51133477,64728014,473370064,1]⟩,
 ⟨[a9,b9,cx],[1,2,1]⟩,
 ⟨[ai,a8,aj,ak,bW,ab,aB,aS,am,bD,aO,aR,bK,bC,bQ,aL,gV,aY],[27652309,31735574,24115897,13167782,1544055,18646165,10099577,6650295,10099577,1544055,298338640,20199154,10099577,2602046,13741152,425618880,22758269,1]⟩,
 ⟨[bu,a8,ap,aj,bo,a9,ab,aG,bV,aA,aO,b9,b7],[2,9,1,2,2,1,4,2,5,1,64,2,128]⟩,
 ⟨[ai,a8,al,aj,aI,ak,a9,ab,aF,aq,ao,am,aA,aO,cF,a_,aY],[311940051,175687896,166145269,205742009,70833922,65174870,176725179,115627728,91169959,50497885,176160664,100995770,105891257,1850043648,246919938,182339918,10]⟩]=true:=by decide +kernel
private theorem e8:FQ.YKv 21 [
 ⟨[aK,ai,a8,aj,ak,a9,ab,aB,aT,ao,am,aA,aO,bK,bC,bl,aY],[31775386,98844620,31655950,56459998,19552461,15979563,24163109,41462389,11163658,21272571,30298731,15979563,386609744,52626047,18969796,82924778,3]⟩,
 ⟨[ai,a8,ap,al,ak,a9,aP,aF,aq,ao,am,aA,bm,bP,cZ,a_,aY],[51768206,169340182,8228204,68956732,6517487,5326521,29585629,61459201,71558778,7090857,10099577,5326521,56459998,473370064,133017979,122918402,1]⟩,
 ⟨[ai,aV,ak,a9,aP,aS,aq,aJ,am,aA,bm,bE,bP,aL,aW,hV,aY],[310609236,28563992,242396584,31959126,177513774,203291662,60597462,49369224,60597462,31959126,31463983,61459201,2840220384,13010666368,213142928,60597462,6]⟩,
 ⟨[aX,am,hW,hO],[1,1,1,2]⟩,
 ⟨[ai,aV,ak,a9,aP,aB,aS,aq,aN,aJ,aA,bE,bP,aL,aW,cZ,bl,hP,aY],[258841030,65755304,222973142,26632605,147928145,31463983,190385707,19033902,50497885,41141020,26632605,56459998,2366850320,12184685248,282499050,38067804,62927966,100995770,5]⟩,
 ⟨[ai,al,aI,ak,a9,aP,aS,aT,aJ,am,bD,bE,bP,aL,aW,el,aY],[51768206,5727329,31463983,82351408,5326521,29585629,75833921,52828389,8228204,10099577,26137462,4999203,473370064,4853370944,56499810,115756355,1]⟩,
 ⟨[aK,ai,al,aI,ak,a9,aP,aS,aq,am,bD,bm,bP,aL,cH,cx,aY],[136998779,621218472,89970372,30298731,525191476,63918252,355027548,446981632,60597462,121194924,202117706,411484018,5680440768,28606824448,869199904,235737227,12]⟩,
 ⟨[ai,a8,al,aj,bM,aI,a9,ab,aF,aG,aq,am,aA,bm,b7,bj,fu,aY],[282847779,229338952,89641137,131297869,65472237,2293480,42612168,25910706,29660889,52139896,40398308,80796616,40318688,55492897,3336953344,59321778,414571296,8]⟩,
 ⟨[ai,a8,ap,al,aI,a9,aP,aF,aG,aq,am,aA,bm,b7,bj,eo,fv,aY],[51768206,168193442,8228204,68670047,286685,5326521,29585629,61172516,6517487,70698723,10099577,5039836,56173313,417119168,122345032,473370064,131297869,1]⟩,
 ⟨[ai,ap,al,bM,aI,ak,a9,aP,aF,aS,aT,am,bD,bj,eo,ep,fz,aY],[51768206,64728014,68996544,56499810,56459998,112346626,5326521,29585629,61499013,105829139,97821216,10099577,51133477,122998026,473370064,6773064896,205742009,1]⟩,
 ⟨[ai,a8,al,aj,bM,aI,ak,a9,aF,aG,aq,am,aA,bm,bj,es,aY],[73950783,65971640,27808348,29585629,13129221,4891821,8636902,10653042,12813286,4398072,10099577,20199154,5761221,19271288,25626572,281476608,2]⟩,
 ⟨[aK,ai,a8,aD,aj,a9,ab,aB,aG,aq,am,aA,bm,bE,b7,aR,fu,aY],[48183777,282847779,111847312,17288460,131297869,42612168,25910706,40398308,52139896,40398308,80796616,59900628,26119987,9790970,3336953344,80796616,414571296,8]⟩]=true:=by decide +kernel
private theorem e9:FQ.YKv 21 [
 ⟨[ai,a8,ap,al,a9,aP,aF,aG,aq,am,aA,bm,bE,b7,fk,a_,eo,aY],[103536412,332946664,16456408,135619984,10653042,59171258,121198292,13034974,141397446,20199154,10653042,111486571,286685,834238336,262595738,242396584,946740128,2]⟩,
 ⟨[aK,ai,a8,aD,aj,ak,a9,aB,aG,aq,am,aA,bm,bE,b7,bl,aY],[26251114,147901566,73197460,7328,59171258,17273804,21306084,20199154,8796144,20199154,40398308,21313412,23856121,4895485,562953216,40398308,4]⟩,
 ⟨[aK,ai,ap,al,aj,aI,a9,aP,aG,fs,aT,am,bD,bP,b7,eL,ft,aY],[41502201,46769003,44731202,7497531,4999203,41462389,5326521,19587223,6517487,82351408,72825201,10099577,36135868,313395568,417119168,155749979,2635245056,1]⟩,
 ⟨[aX,am,eL,bx],[1,1,1,2]⟩,
 ⟨[aK,ai,a8,aV,aD,aj,ak,a9,ab,aB,bZ,aN,aA,aR,cB,c9,bB,aY],[45516538,161019814,67644794,13010230,11163658,97821216,32587435,26632605,47714287,50497885,57781601,50497885,37796263,100995770,763428592,1849011232,100995770,5]⟩,
 ⟨[aK,ai,a8,aV,aj,ak,a9,aP,aB,aq,am,aA,bm,bE,aR,g7,aY],[22959888,151200120,55649140,4390744,55872704,26069948,21306084,6597108,20199154,20199154,40398308,21306084,22767595,7090857,40398308,105553728,4]⟩,
 ⟨[bH,ak,aS,ew],[1,1,1,64]⟩,
 ⟨[aD,bW,i8],[1,1,2]⟩,
 ⟨[cg,al,aD,ab,aF,aq,fH,bL,gl,a_,bJ,cq],[1,1,1,1,2,2,1,1,2,4,4,16]⟩,
 ⟨[ai,hS,bH,aP,aF,aG,aq,fH,ci,bt,cO,aW,bf,eJ,gl,a_,bJ,be,cv,cj],[335384660,11661639,42683195,91017104,400876071,35730115,400876071,191691805,191691805,500000000,371721971,325075415,2286727360,500000000,383383610,801752142,801752142,277076465,1456273664,5]⟩,
 ⟨[ai,cg,bH,aF,aG,aq,fH,ci,bt,bL,aW,bf,eJ,gl,a_,bJ,bO,cy,cj],[67076932,27532732,8536639,21701913,7146023,21701913,38338361,38338361,100000000,15871093,65015083,457345472,100000000,76676722,43403826,43403826,21261429,60805629,1]⟩,
 ⟨[a8,aj,bH,ab,aF,aG,aq,fH,ci,bt,bL,aw,bf,eJ,gl,a_,bJ,bO,eA,cj],[203292645,67076932,8536639,106621132,128323045,7146023,128323045,38338361,38338361,100000000,122492225,1705938112,457345472,100000000,76676722,256646090,256646090,21261429,112892435,1]⟩]=true:=by decide +kernel
private theorem ee:FQ.YKv 21 [
 ⟨[ai,ap,cg,aV,aj,bH,bW,ab,aG,ci,bt,aW,bf,eJ,cq,cj],[61246112,11246112,32507540,5830820,5830820,8536639,38338361,16636448,7146023,38338361,100000000,30445691,457345472,23323278,266183168,1]⟩,
 ⟨[bM,aF,bL,bj],[1,1,1,2]⟩,
 ⟨[aT,i9,cm,fo],[1,1,2,4]⟩,
 ⟨[ai,ap,aV,aI,bH,bW,aP,aB,aG,hY,ci,bt,gi,aW,bf,cv,aR,eF,cj],[67076932,30415293,23323278,13338361,8536639,50000000,27532732,17492458,7146023,44169180,38338361,100000000,25000000,34599790,457345472,440523712,34984916,176676720,1]⟩,
 ⟨[ai,ap,cg,aV,aj,bH,bW,ab,aG,ci,bt,aW,bf,eJ,cq,cj],[61246112,11246112,32507540,5830820,5830820,8536639,38338361,16636448,7146023,38338361,100000000,30445691,457345472,23323278,266183168,1]⟩,
 ⟨[ai,ap,aV,aM,bH,bW,aP,aB,aG,ci,bt,gi,aW,bf,bl,cv,aU,cj],[67076932,17076932,50000000,44169180,8536639,63338361,27532732,44169180,7146023,38338361,100000000,25000000,47938151,457345472,88338360,440523712,26676722,1]⟩,
 ⟨[ai,a8,ap,aV,aj,aM,bH,bW,ab,aB,aG,ci,bt,aw,bf,bl,b9,cj],[151230796,6185547,1230796,50000000,50000000,32507540,25609917,115015083,17401804,32507540,21438069,115015083,300000000,278428864,1372036416,65015080,69969834,3]⟩,
 ⟨[ai,ap,cg,aV,bH,bW,ab,aG,gm,ci,bt,aW,bf,eJ,hZ,cq,cj],[67076932,14161522,47084590,5830820,8536639,41253771,19551858,7146023,2915410,38338361,100000000,50853561,457345472,17492458,5830820,312829728,1]⟩,
 ⟨[ai,ap,cQ,aV,aM,aI,bH,bW,aP,aG,gm,ci,bt,aW,bf,hZ,cv,cj],[67076932,5415293,17492458,5830820,76676722,38338361,8536639,50000000,27532732,7146023,50000000,38338361,100000000,59599790,457345472,100000000,440523712,1]⟩,
 ⟨[ai,ap,cQ,aV,bH,ak,bW,aP,ci,bt,gi,bG,aW,cw,cj],[67076932,17076932,17492458,5830820,15682662,7146023,50000000,27532732,38338361,100000000,11661639,26676722,47938151,440523712,1]⟩,
 ⟨[cH,aW],[1,1]⟩,
 ⟨[bH,ak,aS,ew],[1,1,1,64]⟩]=true:=by decide +kernel
private theorem fM:FQ.YKv 21 [
 ⟨[aK,ai,aV,bH,bW,aG,fH,ci,bt,cW,eh,hJ,cy,bf,ij,cj],[32923068,67076932,5830820,8536639,50000000,7146023,16636448,38338361,100000000,65015083,28298087,13766366,25337350,457345472,33272896,1]⟩,
 ⟨[cH,aW],[1,1]⟩,
 ⟨[gm,cx,fQ,i0,il],[1,1,1,2,1]⟩,
 ⟨[aK,ai,aV,bH,bW,aG,gm,ci,bt,cW,cx,fQ,bf,i0,im,cj],[32923068,67076932,5830820,8536639,50000000,7146023,50000000,38338361,100000000,65015083,38338361,66636448,457345472,100000000,27532732,1]⟩,
 ⟨[aK,ai,aV,aI,bH,bW,aG,hY,ci,bt,cW,eh,hJ,cy,bf,eF,cj],[24604844,67076932,5830820,8318224,8536639,50000000,7146023,16636448,38338361,100000000,65015083,19979863,13766366,8700902,457345472,66545792,1]⟩,
 ⟨[aK,ai,ap,cQ,al,aD,aj,ak,bW,ci,ao,aH,bG,cj],[6639053,53310566,9949619,7935546,94169180,11661639,13766366,7146023,50000000,38338361,15682662,100000000,8700902,1]⟩,
 ⟨[ai,a8,ap,al,aD,aj,ak,bW,ci,ao,aH,bD,bm,cj],[159931698,80666885,9166342,282507540,34219561,41299098,21438069,150000000,115015083,45517274,300000000,765356,25337350,3]⟩]=true:=by decide +kernel
private theorem iz {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0<=100000000*i-41852423*b-73778485*v+30609576*k+18914689*r-9897803*e-22842762*w+6800069*c-10492696*G+10590105*f+10590105*t-13776892*aa:=by
 by_contra! bad
 rcases p.br with zz|ll|hh
 ·exact Or.elim p.vt
   (fun a42 => Or.elim (uit gg)
    (fun a43 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eM 0 p.h15 p.h17 p.h25 a43)
    (fun a43 => Or.elim (udm aa)
     (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eM 1 p.h0 p.h2 p.h5 p.h6 p.h11 p.h12 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a44 bad)
     (fun a44 => Or.elim (udm q)
      (fun a45 => Or.elim (udm e)
       (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eM 2 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h15 p.h18 p.h21 p.h24 p.h33 a43 a44 a45 a46 bad)
       (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eM 3 p.h0 p.h2 p.h5 p.h11 p.h15 p.h18 p.h24 p.h33 zz.1.2.2.2.2.2.2.2 a42 a43 a44 a46 bad))
      (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eM 4 p.h0 p.h2 p.h11 p.h13 p.h14 p.h18 p.h20 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a45 bad))))
   (fun a42 => Or.elim zz.2.2.1
    (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eM 5 a42.1 a48)
    (fun a48 => Or.elim (uit gg)
     (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eM 6 p.h15 p.h17 p.h25 a51)
     (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eM 7 p.h0 p.h2 p.h11 p.h14 p.h18 p.h24 p.h30 zz.1.2.1 a42.2.1 a42.2.2.2.1 a48.1 a48.2.1 a48.2.2 a51 bad)))
 ·exact Or.elim p.vt
   (fun a40 => Or.elim (uit ff)
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (udm d)
      (fun a43 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eM 8 p.h6 p.h8 p.h23 p.h29 a41 a43)
      (fun a43 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eM 9 p.h2 p.h3 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h28 p.h33 ll.1 a41 a42 a43 bad))
     (fun a42 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eM 10 p.h2 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h20 p.h23 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a41 a42 bad))
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (gb tt)
      (fun a43 => Or.elim (udm ff)
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eM 11 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a43 a44 bad)
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eN 0 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 a42 a44 bad))
      (fun a43 => Or.elim (udm e)
       (fun a44 => Or.elim (ure tt)
        (fun a45 => Or.elim (udm ff)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eN 1 p.h0 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a44 a45 a46 bad)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eN 2 p.h0 p.h2 p.h3 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a42 a43 a46 bad))
        (fun a45 => Or.elim (udm aa)
         (fun a46 => Or.elim (udm gg)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eN 3 p.h2 p.h5 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.2.1 a40 a42 a44 a45 a46 a47 bad)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eN 4 p.h0 p.h2 p.h5 p.h9 p.h11 p.h16 p.h21 p.h24 p.h33 a40 a42 a44 a46 a47 bad))
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eN 5 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a42 a44 a46 bad)))
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (udm w)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eN 6 p.h0 p.h2 p.h5 p.h13 p.h17 p.h22 p.h25 p.h31 a40 a41 a43 a44 a45 a46 a47 bad)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eN 7 p.h0 p.h2 p.h3 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 a41 a42 a43 a44 a45 a46 a47 bad))
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eN 8 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h22 p.h24 p.h33 a41 a42 a45 a46 bad))
        (fun a45 => Or.elim (ure tt)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eN 9 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 a42 a45 a46 bad)
         (fun a46 => Or.elim (bF aa)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eN 10 p.h0 p.h2 p.h3 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 a41 a42 a44 a46 a47 bad)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eN 11 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a42 a47 bad))))))
     (fun a42 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eQ 0 p.h0 p.h2 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a42 bad)))
   (fun a40 => Or.elim (udm q)
    (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eQ 1 p.h0 p.h2 p.h8 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 a40.1 a40.2.2.1 a40.2.2.2.2.2 a46 bad)
    (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eQ 2 p.h0 p.h2 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40.2.1 a40.2.2.2.1 a46 bad))
 ·exact Or.elim (cN q)
   (fun a44 => Or.elim (uit ff)
    (fun a45 => Or.elim (g9 d)
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eQ 3 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad)
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eQ 4 p.h2 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h21 p.h23 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad))
    (fun a45 => Or.elim (g8 d)
     (fun a46 => Or.elim (udm ff)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eQ 5 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 bad)
      (fun a47 => Or.elim (gr d)
       (fun a48 => Or.elim (bF ff)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eQ 6 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 a49 bad)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eQ 7 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 bad))
       (fun a48 => Or.elim (go tt)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eQ 8 p.h32 hh.2.2.2.2.1 a48 a49)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eQ 9 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 p.h31 hh.1 hh.2.2.2.2.2.2.1 a44 a47 a48 a49 bad))))
     (fun a46 => Or.elim (udm aa)
      (fun a47 => Or.elim (udm gg)
       (fun a48 => Or.elim (gz w)
        (fun a49 => Or.elim (bF q)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eQ 10 p.h1 p.h3 p.h4 p.h9 p.h11 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a50)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eQ 11 p.h0 p.h2 p.h11 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 a45 a46 a47 a48 a49 a50 bad))
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eR 0 p.h1 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a47 a48 a49))
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eR 1 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48))
      (fun a47 => Or.elim (udm e)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eR 2 p.h3 p.h14 p.h18 p.h23 hh.2.2.2.1 a47 a48 a49)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eR 3 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad))
       (fun a48 => Or.elim (bF aa)
        (fun a49 => Or.elim p.vt
         (fun a50 => Or.elim (udm gg)
          (fun a51 => Or.elim (gB w)
           (fun a52 => Or.elim (bF q)
            (fun a53 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eR 4 p.h1 p.h3 p.h4 p.h11 p.h18 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a53)
            (fun a53 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eR 5 p.h0 p.h2 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.2.1 a45 a46 a48 a49 a50 a51 a52 a53 bad))
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eR 6 p.h3 p.h8 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a49 a51 a52 bad))
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eR 7 p.h1 p.h3 p.h4 p.h11 p.h16 p.h18 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a51))
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eR 8 p.h18 a47 a50.2.2.2.1))
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eR 9 p.h0 p.h2 p.h3 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 bad))))))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => Or.elim p.vt
     (fun a46 => Or.elim (gq d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eR 10 p.h2 p.h3 p.h4 p.h8 p.h17 p.h18 p.h20 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a47 a48 bad)
       (fun a48 => Or.elim (hN tt)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eR 11 p.h2 p.h7 p.h17 p.h18 p.h20 p.h25 p.h29 p.h32 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a49 bad)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eT 0 p.h2 p.h7 p.h17 p.h18 p.h20 p.h22 p.h25 p.h29 p.h31 hh.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 a48 a49 bad)))
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eT 1 p.h2 p.h7 p.h14 p.h17 p.h18 p.h20 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad))
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eT 2 p.h0 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a45 a46.1 a46.2.2.2.1 bad))
    (fun a45 => Or.elim (uit ff)
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eT 3 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 bad)
     (fun a46 => Or.elim (gx d)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eT 4 p.h0 p.h2 p.h8 p.h9 p.h11 p.h17 p.h18 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a47 bad)
      (fun a47 => Or.elim (fN q)
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eT 5 p.h0 p.h2 p.h3 p.h7 p.h11 p.h14 p.h18 p.h21 p.h22 p.h24 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a45 a46 a47 a48 bad)
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eT 6 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h20 p.h22 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 a48 bad)))))
theorem PointEven74.cut0 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r-f)/2-(r-f)/2%2<=t)):
 0<=100000000*i-41852423*b-73778485*v+30609576*k+18914689*r-9897803*e-22842762*w+6800069*c-10492696*G+10590105*f+10590105*t-13776892*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply iz
private theorem iI {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0<=100000000*i-54475607*b-88502303*v+32246323*k+18460210*r+6443582*e-19576194*w+6786479*c-18236899*G+18306049*f+18306049*t-24351248*aa:=by
 by_contra! bad
 rcases p.br with zz|ll|hh
 ·exact Or.elim p.vt
   (fun a42 => Or.elim (udm q)
    (fun a43 => Or.elim (uit gg)
     (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eT 7 p.h15 p.h17 p.h25 a44)
     (fun a44 => Or.elim (udm aa)
      (fun a45 => Or.elim (uit ff)
       (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eT 8 p.h12 p.h23 zz.1.2.2.2.2.2.1 a46)
       (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eT 9 p.h0 p.h2 p.h6 p.h7 p.h11 p.h21 p.h22 p.h24 p.h30 zz.1.2.1 a42 a43 a44 a45 a46 bad))
      (fun a45 => Or.elim (udm tt)
       (fun a46 => Or.elim (udm ff)
        (fun a47 => Or.elim (udm d)
         (fun a48 => Or.elim (udm i)
          (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eT 10 p.h2 p.h5 p.h15 p.h18 p.h23 p.h24 p.h29 p.h32 p.h33 zz.1.2.2.2.2.2.2.2 a42 a44 a45 a46 a47 a48 a49 bad)
          (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eT 11 p.h3 p.h11 p.h15 p.h18 p.h21 p.h23 p.h24 p.h29 p.h32 p.h33 zz.1.2.2.2.2.2.1 a43 a44 a45 a46 a47 a48 a49 bad))
         (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eU 0 p.h2 p.h4 p.h7 p.h11 p.h14 p.h18 p.h21 p.h24 p.h28 p.h30 zz.1.2.1 a42 a43 a44 a45 a48 bad))
        (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eU 1 p.h0 p.h2 p.h7 p.h11 p.h13 p.h18 p.h21 p.h22 p.h24 p.h30 p.h33 zz.1.2.1 a42 a43 a44 a47 bad))
       (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eU 2 p.h2 p.h4 p.h6 p.h7 p.h11 p.h13 p.h14 p.h18 p.h21 p.h24 p.h31 zz.1.2.1 a42 a43 a44 a46 bad))))
    (fun a43 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eU 3 p.h2 p.h4 p.h7 p.h11 p.h13 p.h14 p.h17 p.h18 p.h20 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.1 a42 a43 bad))
   (fun a42 => Or.elim zz.2.2.1
    (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eU 4 a42.1 a48)
    (fun a48 => Or.elim (uit gg)
     (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eU 5 p.h15 p.h17 p.h25 a51)
     (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eU 6 p.h0 p.h2 p.h7 p.h11 p.h14 p.h18 p.h24 p.h30 zz.1.2.1 a42.2.1 a42.2.2.2.1 a48.2.1 a48.2.2 a51 bad)))
 ·exact Or.elim p.vt
   (fun a40 => Or.elim (udm q)
    (fun a41 => Or.elim (ure tt)
     (fun a42 => Or.elim (udm ff)
      (fun a43 => Or.elim (udm i)
       (fun a44 => Or.elim (udm d)
        (fun a45 => Or.elim (udm e)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eU 7 p.h9 p.h23 p.h29 p.h32 p.h33 ll.1 ll.2.2.2.2.2 a42 a43 a44 a45 a46)
         (fun a46 => Or.elim (uit ff)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eU 8 p.h8 p.h12 p.h23 a44 a47)
          (fun a47 => Or.elim (gb tt)
           (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eU 9 p.h8 p.h9 p.h23 p.h29 p.h32 p.h33 ll.1 ll.2.2.2.2.2 a43 a44 a45 a48)
           (fun a48 => Or.elim (udm aa)
            (fun a49 => Or.elim (udm gg)
             (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eU 10 p.h0 p.h2 p.h11 p.h13 p.h17 p.h21 p.h22 p.h25 p.h31 a40 a41 a46 a47 a48 a49 a50 bad)
             (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eU 11 p.h8 p.h9 p.h16 p.h23 p.h24 p.h29 p.h32 p.h33 ll.2.2.2.2.2 a42 a43 a44 a45 a50))
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eV 0 p.h8 p.h18 p.h23 p.h29 p.h32 p.h33 ll.1 ll.2.2.2.2.2 a42 a43 a44 a45 a49)))))
        (fun a45 => Or.elim (gb tt)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eV 1 p.h2 p.h3 p.h9 p.h11 p.h12 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a41 a43 a44 a46 bad)
         (fun a46 => Or.elim (udm aa)
          (fun a47 => Or.elim (udm gg)
           (fun a48 => Or.elim (bF w)
            (fun a49 => Or.elim (uit q)
             (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eV 2 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a43 a44 a47 a50 bad)
             (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eV 3 p.h0 p.h2 p.h7 p.h9 p.h17 p.h20 p.h28 p.h32 p.h33 ll.1 a40 a42 a45 a47 a49 a50 bad))
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eV 4 p.h2 p.h3 p.h11 p.h12 p.h17 p.h21 p.h23 p.h25 p.h31 a41 a43 a44 a46 a47 a48 a49 bad))
           (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eV 5 p.h2 p.h3 p.h9 p.h11 p.h12 p.h16 p.h21 p.h23 p.h24 p.h32 p.h33 a41 a42 a43 a44 a47 a48 bad))
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eV 6 p.h2 p.h3 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a41 a42 a43 a44 a47 bad))))
       (fun a44 => Or.elim (uit ff)
        (fun a45 => Or.elim (bF d)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eV 7 p.h1 p.h3 p.h4 p.h8 p.h9 p.h11 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a41 a42 a45 a46)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eV 8 p.h2 p.h3 p.h9 p.h11 p.h12 p.h17 p.h18 p.h21 p.h28 p.h33 ll.1 ll.2.2.2.1 a41 a44 a46 bad))
        (fun a45 => Or.elim (gb tt)
         (fun a46 => Or.elim (udm d)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eV 9 p.h1 p.h3 p.h4 p.h8 p.h9 p.h11 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a41 a43 a46 a47)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eV 10 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 p.h33 ll.1 ll.2.2.2.1 a41 a44 a45 a47 bad))
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eV 11 p.h2 p.h3 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 ll.2.2.2.1 a41 a44 a45 a46 bad))))
      (fun a43 => Or.elim (g9 tt)
       (fun a44 => Or.elim (bF ff)
        (fun a45 => Or.elim (udm i)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eW 0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a41 a44 a45 a46 bad)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eW 1 p.h2 p.h3 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 ll.2.2.2.1 a41 a43 a46 bad))
        (fun a45 => Or.elim (g8 tt)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eW 2 p.h2 p.h3 p.h7 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.2.1 a41 a46 bad)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eW 3 p.h0 p.h2 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a40 a41 a45 a46 bad)))
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (bF w)
          (fun a47 => Or.elim (uit q)
           (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eW 4 p.h2 p.h5 p.h7 p.h9 p.h11 p.h17 p.h21 p.h33 ll.1 ll.2.2.2.1 a40 a45 a48 bad)
           (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eW 5 p.h0 p.h2 p.h7 p.h13 p.h17 p.h20 p.h22 p.h25 p.h31 a40 a43 a44 a45 a46 a47 a48 bad))
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eW 6 p.h2 p.h3 p.h7 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.2.1 a41 a43 a44 a45 a46 a47 bad))
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eW 7 p.h2 p.h3 p.h7 p.h9 p.h11 p.h13 p.h16 p.h21 p.h24 p.h32 p.h33 ll.2.2.2.1 a41 a42 a45 a46 bad))
        (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eW 8 p.h2 p.h3 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 ll.2.2.2.1 a41 a43 a45 bad))))
     (fun a42 => Or.elim (udm aa)
      (fun a43 => Or.elim (udm gg)
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eW 9 p.h2 p.h4 p.h6 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.2.1 a40 a41 a42 a43 a44 bad)
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eW 10 p.h0 p.h2 p.h3 p.h6 p.h9 p.h11 p.h16 p.h21 p.h24 p.h33 ll.2.2.2.1 a41 a43 a44 bad))
      (fun a43 => Or.elim (udm ff)
       (fun a44 => Or.elim (udm i)
        (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z eW 11 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h23 p.h33 ll.1 a41 a43 a44 a45 bad)
        (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fb 0 p.h2 p.h3 p.h6 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 ll.2.2.2.1 a41 a43 a45 bad))
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fb 1 p.h0 p.h2 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a40 a41 a42 a44 bad))))
    (fun a41 => Or.elim (udm gg)
     (fun a42 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fb 2 p.h2 p.h4 p.h11 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 p.h33 ll.2.2.2.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a41 a42 bad)
     (fun a42 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fb 3 p.h2 p.h4 p.h9 p.h11 p.h12 p.h17 p.h18 p.h24 p.h29 p.h33 ll.2.2.2.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a42 bad)))
   (fun a40 => Or.elim (udm q)
    (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fb 4 p.h0 p.h2 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 ll.2.2.2.1 a40.1 a40.2.2.1 a40.2.2.2.2.2 a46 bad)
    (fun a46 => Or.elim (udm gg)
     (fun a47 => Or.elim (uit ff)
      (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fb 5 p.h4 p.h8 p.h14 p.h23 a40.1 a40.2.2.1 a48)
      (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fb 6 p.h0 p.h2 p.h17 p.h18 p.h20 p.h22 p.h25 p.h29 p.h33 ll.2.2.2.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40.2.1 a40.2.2.2.1 a46 a47 a48 bad))
     (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fb 7 p.h2 p.h4 p.h11 p.h14 p.h17 p.h18 p.h24 p.h29 p.h33 ll.2.2.2.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40.2.1 a40.2.2.1 a47 bad)))
 ·exact Or.elim (cN q)
   (fun a44 => Or.elim (g9 d)
    (fun a45 => Or.elim (udm i)
     (fun a46 => Or.elim (g8 d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fb 8 p.h1 p.h3 p.h8 p.h9 p.h11 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.2.2.2.1 a44 a46 a47 a48)
       (fun a48 => Or.elim (gr d)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fb 9 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h18 p.h21 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad)
        (fun a49 => Or.elim (go tt)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fb 10 p.h32 hh.2.2.2.2.1 a49 a50)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fb 11 p.h0 p.h2 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 p.h31 hh.1 hh.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a48 a50 bad))))
      (fun a47 => Or.elim (udm aa)
       (fun a48 => Or.elim p.vt
        (fun a49 => Or.elim (udm gg)
         (fun a50 => Or.elim (gz w)
          (fun a51 => Or.elim (bF q)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fh 0 p.h1 p.h3 p.h9 p.h11 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a52)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fh 1 p.h0 p.h2 p.h7 p.h9 p.h17 p.h20 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a45 a48 a49 a51 a52 bad))
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fh 2 p.h1 p.h3 p.h11 p.h17 p.h19 p.h21 p.h25 hh.2.2.2.2.2.2.2.1 a44 a46 a48 a50 a51))
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fh 3 p.h1 p.h3 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a50))
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fh 4 p.h0 p.h2 p.h11 p.h17 p.h21 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a48 a49.1 a49.2.2.1 bad))
       (fun a48 => Or.elim (udm ff)
        (fun a49 => Or.elim (udm e)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fh 5 p.h14 p.h18 p.h23 a46 a48 a49 a50)
         (fun a50 => Or.elim (uit ff)
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fh 6 p.h8 p.h14 p.h18 p.h23 a46 a48 a51)
          (fun a51 => Or.elim p.vt
           (fun a52 => Or.elim (bF aa)
            (fun a53 => Or.elim (udm gg)
             (fun a54 => Or.elim (gB w)
              (fun a55 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fh 7 p.h0 p.h2 p.h11 p.h17 p.h18 p.h22 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a50 a51 a52 a53 a55 bad)
              (fun a55 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fh 8 p.h1 p.h3 p.h8 p.h11 p.h21 p.h23 p.h29 a44 a45 a46 a49 a55))
             (fun a54 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fh 9 p.h1 p.h3 p.h8 p.h11 p.h16 p.h18 p.h21 p.h23 p.h24 p.h29 hh.2.2.2.2.2.2.1 a44 a45 a46 a48 a49 a54))
            (fun a53 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fh 10 p.h8 p.h14 p.h18 p.h23 a46 a49 a53))
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fh 11 p.h18 a48 a52.2.2.2.1))))
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z di 0 p.h0 p.h2 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a49 bad))))
     (fun a46 => Or.elim (uit ff)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z di 1 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a47 bad)
      (fun a47 => Or.elim (g8 d)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z di 2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 a49 bad)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z di 3 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad))
       (fun a48 => Or.elim (bF aa)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z di 4 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 a48 a49 bad)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z di 5 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 a49 bad)))))
    (fun a45 => Or.elim (udm gg)
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z di 6 p.h0 p.h2 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a45 a46 bad)
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z di 7 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46)))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => Or.elim p.vt
     (fun a46 => Or.elim (gq d)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z di 8 p.h2 p.h7 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z di 9 p.h2 p.h7 p.h14 p.h17 p.h18 p.h20 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad))
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z di 10 p.h0 p.h2 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a45 a46.1 a46.2.2.2.1 bad))
    (fun a45 => Or.elim (fN q)
     (fun a46 => Or.elim (cN z)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z di 11 p.h2 p.h7 p.h11 p.h12 p.h14 p.h18 p.h24 p.h27 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a47 bad)
      (fun a47 => Or.elim (udm i)
       (fun a48 => Or.elim (ure tt)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dj 0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h26 p.h29 p.h32 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a47 a48 a49 bad)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dj 1 p.h2 p.h11 p.h12 p.h14 p.h17 p.h18 p.h21 p.h26 p.h31 hh.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a47 a48 a49 bad))
       (fun a48 => Or.elim (uit ff)
        (fun a49 => Or.elim (gp q)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dj 2 p.h2 p.h3 p.h8 p.h9 p.h11 p.h12 p.h17 p.h18 p.h21 p.h26 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a50 bad)
         (fun a50 => Or.elim (bF gg)
          (fun a51 => Or.elim (gy d)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dj 3 p.h3 p.h4 p.h8 p.h9 p.h23 p.h26 p.h29 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a47 a49 a52)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dj 4 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h23 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a48 a49 a50 a51 a52 bad))
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dj 5 p.h2 p.h3 p.h8 p.h9 p.h11 p.h12 p.h16 p.h18 p.h21 p.h24 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a51 bad)))
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dj 6 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h26 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a47 a48 a49 bad))))
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dj 7 p.h2 p.h7 p.h11 p.h12 p.h14 p.h17 p.h18 p.h20 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 bad)))
theorem PointEven74.cut1 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r-f)/2-(r-f)/2%2<=t)):
 0<=100000000*i-54475607*b-88502303*v+32246323*k+18460210*r+6443582*e-19576194*w+6786479*c-18236899*G+18306049*f+18306049*t-24351248*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply iI
private theorem iJ {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0<=100000000*i-56564734*b+100000000*v+44693814*k+26816288*r-24520084*e-34081441*w+7161387*c-1245188*j-10197310*G+10404842*f+10404842*t-20809684*aa:=by
 by_contra! bad
 rcases p.br with zz|ll|hh
 ·exact Or.elim (udm q)
   (fun a42 => Or.elim (udm i)
    (fun a43 => Or.elim (uit gg)
     (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dj 8 p.h15 p.h17 p.h25 a44)
     (fun a44 => Or.elim (udm aa)
      (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dj 9 p.h2 p.h3 p.h5 p.h10 p.h11 p.h12 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.2.2 a43 a44 a45 bad)
      (fun a45 => Or.elim (uit q)
       (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dj 10 p.h2 p.h3 p.h5 p.h8 p.h11 p.h15 p.h18 p.h21 p.h24 p.h33 zz.1.2.2.2.1 a43 a44 a46 bad)
       (fun a46 => Or.elim (udm e)
        (fun a47 => Or.elim (udm ff)
         (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dj 11 p.h14 p.h18 p.h23 a43 a45 a47 a48)
         (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dk 0 p.h2 p.h3 p.h11 p.h13 p.h15 p.h18 p.h21 p.h22 p.h24 p.h33 zz.1.2.2.2.1 a42 a43 a44 a47 a48 bad))
        (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dk 1 p.h2 p.h3 p.h11 p.h15 p.h18 p.h20 p.h24 p.h33 zz.1.2.2.2.1 zz.1.2.2.2.2.2.2.2 a43 a44 a46 a47 bad)))))
    (fun a43 => Or.elim (uit gg)
     (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dk 2 p.h15 p.h17 p.h25 a44)
     (fun a44 => Or.elim (uit ff)
      (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dk 3 p.h12 p.h23 zz.1.2.2.2.2.2.1 a45)
      (fun a45 => Or.elim (udm aa)
       (fun a46 => Or.elim (udm w)
        (fun a47 => Or.elim (uit q)
         (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dk 4 p.h2 p.h3 p.h4 p.h5 p.h21 p.h22 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a44 a45 a46 a47 a48 bad)
         (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dk 5 p.h2 p.h3 p.h6 p.h20 p.h22 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a43 a44 a45 a46 a47 a48 bad))
        (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dk 6 p.h2 p.h3 p.h4 p.h11 p.h21 p.h22 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a42 a44 a45 a46 a47 bad))
       (fun a46 => Or.elim (udm tt)
        (fun a47 => Or.elim (udm ff)
         (fun a48 => Or.elim (udm d)
          (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dk 7 p.h3 p.h11 p.h15 p.h18 p.h21 p.h23 p.h24 p.h29 p.h32 p.h33 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a42 a43 a44 a46 a47 a48 a49 bad)
          (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dk 8 p.h2 p.h3 p.h4 p.h11 p.h14 p.h18 p.h22 p.h24 p.h28 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.1 zz.1.2.2.2.2.2.1 a44 a45 a49 bad))
         (fun a48 => Or.elim (cN aa)
          (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dk 9 p.h2 p.h3 p.h4 p.h7 p.h11 p.h13 p.h21 p.h22 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 a42 a44 a48 a49 bad)
          (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dk 10 p.h2 p.h3 p.h11 p.h13 p.h15 p.h18 p.h21 p.h24 p.h32 p.h33 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a42 a43 a44 a47 a49 bad)))
        (fun a47 => Or.elim (udm w)
         (fun a48 => Or.elim (uit q)
          (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dk 11 p.h2 p.h3 p.h4 p.h5 p.h15 p.h18 p.h21 p.h24 p.h33 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a44 a48 a49 bad)
          (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dp 0 p.h2 p.h3 p.h6 p.h13 p.h14 p.h18 p.h20 p.h24 p.h31 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a43 a44 a47 a48 a49 bad))
         (fun a48 => Or.elim (udm ff)
          (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dp 1 p.h2 p.h3 p.h4 p.h11 p.h14 p.h18 p.h21 p.h23 p.h24 p.h31 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a42 a44 a47 a48 a49 bad)
          (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dp 2 p.h2 p.h3 p.h4 p.h11 p.h13 p.h14 p.h18 p.h21 p.h22 p.h24 p.h31 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a42 a44 a47 a49 bad))))))))
   (fun a42 => Or.elim (uit gg)
    (fun a43 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dp 3 p.h15 p.h17 p.h25 a43)
    (fun a43 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dp 4 p.h2 p.h3 p.h4 p.h11 p.h13 p.h14 p.h18 p.h20 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.1 a42 a43 bad))
 ·exact Or.elim (udm q)
   (fun a40 => Or.elim (uit ff)
    (fun a41 => Or.elim (udm d)
     (fun a42 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dp 5 p.h6 p.h8 p.h23 p.h29 a41 a42)
     (fun a42 => Or.elim (ure tt)
      (fun a43 => Or.elim (bF d)
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dp 6 p.h1 p.h3 p.h4 p.h8 p.h9 p.h11 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a40 a41 a43 a44)
       (fun a44 => Or.elim (gb tt)
        (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dp 7 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 ll.2.2.1 a40 a41 a45 bad)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (cN w)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dp 8 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h18 p.h28 p.h32 p.h33 ll.1 ll.2.2.1 a43 a44 a47 bad)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dp 9 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h25 p.h31 ll.2.2.1 a40 a41 a45 a46 a47 bad))
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dp 10 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h16 p.h18 p.h21 p.h23 p.h24 p.h32 p.h33 ll.2.2.1 a40 a41 a43 a46 bad))))
      (fun a43 => Or.elim (udm gg)
       (fun a44 => Or.elim (bF w)
        (fun a45 => Or.elim (uit q)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dp 11 p.h2 p.h3 p.h4 p.h5 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h25 p.h31 ll.2.2.1 a41 a43 a44 a46 bad)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dA 0 p.h2 p.h3 p.h8 p.h9 p.h14 p.h17 p.h18 p.h20 p.h23 p.h25 p.h28 p.h31 ll.2.2.1 a41 a42 a43 a44 a45 a46 bad))
        (fun a45 => Or.elim (bF d)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dA 1 p.h1 p.h3 p.h4 p.h8 p.h11 p.h21 p.h23 p.h29 a40 a41 a45 a46)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dA 2 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h25 p.h28 p.h31 ll.2.2.1 a40 a43 a44 a46 bad)))
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dA 3 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h14 p.h16 p.h18 p.h21 p.h24 p.h28 p.h33 ll.2.2.1 a40 a42 a44 bad))))
    (fun a41 => Or.elim (gb tt)
     (fun a42 => Or.elim (udm ff)
      (fun a43 => Or.elim (udm d)
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dA 4 p.h1 p.h3 p.h4 p.h8 p.h9 p.h11 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a40 a42 a43 a44)
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (g9 tt)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dA 5 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h21 p.h23 p.h32 p.h33 ll.1 ll.2.2.1 a40 a43 a45 a46 bad)
         (fun a46 => Or.elim (udm gg)
          (fun a47 => Or.elim (cN w)
           (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dA 6 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h28 p.h32 p.h33 ll.1 ll.2.2.1 a42 a44 a45 a48 bad)
           (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dA 7 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a41 a45 a46 a47 a48 bad))
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dA 8 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h16 p.h21 p.h23 p.h24 p.h32 p.h33 ll.2.2.1 a40 a42 a43 a45 a47 bad)))
        (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dA 9 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 ll.2.2.1 a40 a42 a43 a45 bad)))
      (fun a43 => Or.elim (g8 tt)
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dA 10 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a44 bad)
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (cN w)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dA 11 p.h2 p.h3 p.h4 p.h9 p.h11 p.h13 p.h17 p.h22 p.h33 ll.1 ll.2.2.1 ll.2.2.2.1 a43 a45 a47 bad)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dB 0 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a43 a44 a45 a46 a47 bad))
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dB 1 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h24 p.h32 p.h33 ll.2.2.1 a40 a42 a45 a46 bad))
        (fun a45 => Or.elim (g9 tt)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dB 2 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a45 a46 bad)
         (fun a46 => Or.elim (bF aa)
          (fun a47 => Or.elim (udm gg)
           (fun a48 => Or.elim (cN w)
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dB 3 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h17 p.h18 p.h32 p.h33 ll.1 ll.2.2.1 a42 a45 a49 bad)
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dB 4 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a43 a46 a47 a48 a49 bad))
           (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dB 5 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h16 p.h18 p.h21 p.h24 p.h32 p.h33 ll.2.2.1 a40 a42 a45 a48 bad))
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dB 6 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a42 a47 bad))))))
     (fun a42 => Or.elim (udm aa)
      (fun a43 => Or.elim (udm gg)
       (fun a44 => Or.elim (bF w)
        (fun a45 => Or.elim (udm i)
         (fun a46 => Or.elim (udm e)
          (fun a47 => Or.elim (ure tt)
           (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dB 7 p.h2 p.h3 p.h9 p.h11 p.h13 p.h17 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a43 a46 a47 a48 bad)
           (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dB 8 p.h2 p.h3 p.h5 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.1 a40 a43 a44 a46 a47 a48 bad))
          (fun a47 => Or.elim (udm w)
           (fun a48 => Or.elim (uit q)
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dB 9 p.h2 p.h3 p.h5 p.h8 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a41 a42 a43 a44 a46 a48 a49 bad)
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dB 10 p.h0 p.h2 p.h3 p.h13 p.h17 p.h20 p.h22 p.h25 p.h31 ll.2.2.1 a41 a42 a43 a44 a47 a48 a49 bad))
           (fun a48 => Or.elim (udm d)
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dB 11 p.h2 p.h3 p.h8 p.h11 p.h17 p.h21 p.h25 p.h29 p.h31 ll.2.2.1 a40 a42 a43 a44 a46 a48 a49 bad)
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dC 0 p.h2 p.h3 p.h11 p.h17 p.h22 p.h25 p.h28 p.h31 ll.2.2.1 a41 a42 a43 a44 a45 a46 a47 a49 bad))))
         (fun a46 => Or.elim (uit q)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dC 1 p.h2 p.h3 p.h4 p.h5 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a41 a42 a43 a44 a47 bad)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dC 2 p.h2 p.h3 p.h13 p.h17 p.h20 p.h22 p.h25 p.h31 ll.2.2.1 ll.2.2.2.1 a41 a42 a43 a44 a45 a46 a47 bad)))
        (fun a45 => Or.elim (udm d)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dC 3 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h25 p.h29 p.h31 ll.2.2.1 a40 a42 a43 a44 a45 a46 bad)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dC 4 p.h2 p.h3 p.h4 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 p.h31 ll.2.2.1 ll.2.2.2.1 a40 a41 a42 a43 a44 a46 bad)))
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dC 5 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h22 p.h24 p.h33 ll.2.2.1 a40 a41 a43 a44 bad))
      (fun a43 => Or.elim (ure tt)
       (fun a44 => Or.elim (udm ff)
        (fun a45 => Or.elim (udm d)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dC 6 p.h1 p.h3 p.h4 p.h8 p.h11 p.h18 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a40 a43 a44 a45 a46)
         (fun a46 => Or.elim (bF aa)
          (fun a47 => Or.elim (udm gg)
           (fun a48 => Or.elim (cN w)
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dC 7 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h28 p.h32 p.h33 ll.1 ll.2.2.1 a43 a44 a46 a49 bad)
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dC 8 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a41 a42 a47 a48 a49 bad))
           (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dC 9 p.h2 p.h3 p.h4 p.h8 p.h11 p.h16 p.h18 p.h21 p.h23 p.h24 p.h32 p.h33 ll.2.2.1 a40 a43 a44 a45 a48 bad))
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dC 10 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 ll.2.2.1 a40 a44 a45 a47 bad)))
        (fun a45 => Or.elim (cN aa)
         (fun a46 => Or.elim (udm gg)
          (fun a47 => Or.elim (cN w)
           (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dC 11 p.h2 p.h3 p.h4 p.h11 p.h13 p.h17 p.h18 p.h22 p.h33 ll.1 ll.2.2.1 ll.2.2.2.1 a45 a48 bad)
           (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dD 0 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a42 a45 a46 a47 a48 bad))
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dD 1 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h16 p.h18 p.h21 p.h24 p.h32 p.h33 ll.2.2.1 a40 a43 a44 a47 bad))
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dD 2 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a44 a46 bad)))
       (fun a44 => Or.elim (bF aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (bF w)
          (fun a47 => Or.elim (udm i)
           (fun a48 => Or.elim (udm e)
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dD 3 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 ll.2.2.1 a40 a43 a48 a49 bad)
            (fun a49 => Or.elim (udm w)
             (fun a50 => Or.elim (uit q)
              (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dD 4 p.h2 p.h3 p.h5 p.h8 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a41 a44 a45 a46 a48 a50 a51 bad)
              (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dD 5 p.h0 p.h2 p.h3 p.h13 p.h17 p.h20 p.h22 p.h25 p.h31 ll.2.2.1 a41 a44 a45 a46 a49 a50 a51 bad))
             (fun a50 => Or.elim (udm d)
              (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dD 6 p.h2 p.h3 p.h8 p.h11 p.h17 p.h21 p.h25 p.h29 p.h31 ll.2.2.1 a40 a44 a45 a46 a48 a50 a51 bad)
              (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dD 7 p.h2 p.h3 p.h11 p.h17 p.h22 p.h25 p.h28 p.h31 ll.2.2.1 a41 a44 a45 a46 a47 a48 a49 a51 bad))))
           (fun a48 => Or.elim (uit q)
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dD 8 p.h2 p.h3 p.h4 p.h5 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a41 a44 a45 a46 a49 bad)
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dD 9 p.h2 p.h3 p.h13 p.h17 p.h20 p.h22 p.h25 p.h31 ll.2.2.1 ll.2.2.2.1 a41 a44 a45 a46 a47 a48 a49 bad)))
          (fun a47 => Or.elim (udm d)
           (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dD 10 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h25 p.h29 p.h31 ll.2.2.1 a40 a44 a45 a46 a47 a48 bad)
           (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dD 11 p.h2 p.h3 p.h4 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 p.h31 ll.2.2.1 ll.2.2.2.1 a40 a41 a44 a45 a46 a48 bad)))
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dF 0 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h16 p.h18 p.h21 p.h22 p.h24 p.h33 ll.2.2.1 a40 a41 a46 bad))
        (fun a45 => Or.elim (ip tt)
         (fun a46 => Or.elim (udm ff)
          (fun a47 => Or.elim (udm d)
           (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dF 1 p.h1 p.h3 p.h4 p.h8 p.h11 p.h18 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a40 a45 a46 a47 a48)
           (fun a48 => Or.elim (udm gg)
            (fun a49 => Or.elim (cN w)
             (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dF 2 p.h2 p.h3 p.h4 p.h11 p.h17 p.h18 p.h22 p.h28 p.h32 p.h33 ll.1 ll.2.2.1 a41 a45 a46 a48 a50 bad)
             (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dF 3 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h25 p.h31 ll.2.2.1 a40 a44 a47 a49 a50 bad))
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dF 4 p.h2 p.h3 p.h4 p.h8 p.h11 p.h16 p.h18 p.h21 p.h23 p.h24 p.h32 p.h33 ll.2.2.1 a40 a45 a46 a47 a49 bad)))
          (fun a47 => Or.elim (io aa)
           (fun a48 => Or.elim (udm gg)
            (fun a49 => Or.elim (cN w)
             (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dF 5 p.h2 p.h3 p.h4 p.h11 p.h13 p.h17 p.h18 p.h22 p.h33 ll.1 ll.2.2.1 ll.2.2.2.1 a47 a50 bad)
             (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dF 6 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a44 a47 a48 a49 a50 bad))
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dF 7 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h16 p.h18 p.h21 p.h24 p.h32 p.h33 ll.2.2.1 a40 a45 a46 a49 bad))
           (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dF 8 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a46 a48 bad)))
         (fun a46 => Or.elim (udm gg)
          (fun a47 => Or.elim (bF w)
           (fun a48 => Or.elim (uit q)
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dF 9 p.h2 p.h3 p.h4 p.h5 p.h8 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 ll.2.2.1 a49 bad)
            (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dF 10 p.h2 p.h3 p.h8 p.h11 p.h13 p.h14 p.h17 p.h18 p.h20 p.h25 p.h31 ll.2.2.1 a45 a46 a47 a48 a49 bad))
           (fun a48 => Or.elim (udm ff)
            (fun a49 => Or.elim (udm d)
             (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dF 11 p.h1 p.h3 p.h4 p.h8 p.h11 p.h21 p.h23 p.h29 a40 a48 a49 a50)
             (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dH 0 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h22 p.h25 p.h28 p.h31 ll.2.2.1 a40 a41 a46 a47 a50 bad))
            (fun a49 => Or.elim (cN w)
             (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dH 1 p.h2 p.h3 p.h4 p.h11 p.h13 p.h17 p.h18 p.h22 p.h33 ll.1 ll.2.2.1 ll.2.2.2.1 a49 a50 bad)
             (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dH 2 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h25 p.h31 ll.2.2.1 a40 a46 a47 a50 bad))))
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dH 3 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h16 p.h18 p.h21 p.h22 p.h24 p.h33 ll.2.2.1 a40 a41 a47 bad))))))))
   (fun a40 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dH 4 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h20 p.h33 ll.1 ll.2.2.1 ll.2.2.2.2.2 a40 bad)
 ·exact Or.elim (cN q)
   (fun a44 => Or.elim (g9 d)
    (fun a45 => Or.elim (uit ff)
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dH 5 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad)
     (fun a46 => Or.elim (g8 d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dH 6 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a48 bad)
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dH 7 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 bad))
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dH 8 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 bad)))
    (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dH 9 p.h2 p.h3 p.h4 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h21 p.h28 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 bad))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dH 10 p.h2 p.h3 p.h4 p.h11 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 bad)
    (fun a45 => Or.elim (fN q)
     (fun a46 => Or.elim (cN z)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dH 11 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h18 p.h24 p.h27 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a47 bad)
      (fun a47 => Or.elim (uit ff)
       (fun a48 => Or.elim (gp q)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dI 0 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h26 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a49 bad)
        (fun a49 => Or.elim (bF gg)
         (fun a50 => Or.elim (gy d)
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dI 1 p.h3 p.h4 p.h8 p.h9 p.h23 p.h26 p.h29 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a47 a48 a51)
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dI 2 p.h2 p.h3 p.h4 p.h8 p.h14 p.h17 p.h18 p.h20 p.h23 p.h25 p.h28 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a48 a49 a50 a51 bad))
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dI 3 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h14 p.h16 p.h18 p.h21 p.h24 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a50 bad)))
       (fun a48 => Or.elim (gx d)
        (fun a49 => Or.elim (udm ff)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dI 4 p.h3 p.h4 p.h8 p.h9 p.h23 p.h26 p.h29 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a47 a49 a50)
         (fun a50 => Or.elim (iy d)
          (fun a51 => Or.elim (bF ff)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dI 5 p.h3 p.h4 p.h8 p.h9 p.h23 p.h26 p.h29 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a47 a51 a52)
           (fun a52 => Or.elim (iu d)
            (fun a53 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dI 6 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h26 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a47 a53 bad)
            (fun a53 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dI 7 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h22 p.h26 p.h28 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a47 a52 a53 bad)))
          (fun a51 => Or.elim (bF aa)
           (fun a52 => Or.elim (bF gg)
            (fun a53 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dI 8 p.h2 p.h3 p.h4 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 a46 a50 a51 a52 a53 bad)
            (fun a53 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dI 9 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h16 p.h18 p.h21 p.h24 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a49 a53 bad))
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dI 10 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h26 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a47 a49 a52 bad))))
        (fun a49 => Or.elim (ure tt)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dI 11 p.h32 hh.2.2.2.2.1 a49 a50)
         (fun a50 => Or.elim (bF aa)
          (fun a51 => Or.elim (bF gg)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dJ 0 p.h2 p.h3 p.h4 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 p.h31 hh.2.2.1 hh.2.2.2.1 a46 a48 a49 a50 a51 a52 bad)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dJ 1 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h16 p.h18 p.h21 p.h22 p.h24 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a48 a52 bad))
          (fun a51 => Or.elim (gy d)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dJ 2 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h26 p.h29 p.h31 hh.2.2.1 hh.2.2.2.2.2.2.1 a46 a47 a50 a51 a52 bad)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dJ 3 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h28 p.h31 hh.2.2.1 hh.2.2.2.2.2.2.1 a46 a50 a51 a52 bad)))))))
     (fun a46 => Or.elim (bF gg)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dJ 4 p.h2 p.h3 p.h4 p.h11 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 a47 bad)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dJ 5 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h24 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a47 bad))))
theorem PointEven74.cut2 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r-f)/2-(r-f)/2%2<=t)):
 0<=100000000*i-56564734*b+100000000*v+44693814*k+26816288*r-24520084*e-34081441*w+7161387*c-1245188*j-10197310*G+10404842*f+10404842*t-20809684*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply iJ
private theorem iK {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0<=100000000*i-48680213*b-51524029*v+28583737*k+16544327*r-5464633*e-20516770*w+6511679*c-10506138*G+10572848*f+10572848*t-11700076*aa:=by
 by_contra! bad
 rcases p.br with zz|ll|hh
 ·exact Or.elim (uit gg)
   (fun a42 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dJ 6 p.h15 p.h17 p.h25 a42)
   (fun a42 => Or.elim (udm aa)
    (fun a43 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dJ 7 p.h0 p.h2 p.h3 p.h6 p.h7 p.h11 p.h12 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 bad)
    (fun a43 => Or.elim (udm q)
     (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dJ 8 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h15 p.h18 p.h21 p.h24 p.h33 zz.1.2.2.2.2.2.2.2 a42 a43 a44 bad)
     (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dJ 9 p.h0 p.h2 p.h4 p.h11 p.h13 p.h14 p.h18 p.h20 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.2 a42 a44 bad)))
 ·exact Or.elim (udm q)
   (fun a40 => Or.elim (uit ff)
    (fun a41 => Or.elim (udm d)
     (fun a42 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dJ 10 p.h6 p.h8 p.h23 p.h29 a41 a42)
     (fun a42 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dJ 11 p.h2 p.h3 p.h8 p.h9 p.h11 p.h12 p.h17 p.h18 p.h21 p.h23 p.h28 p.h33 ll.1 a40 a41 a42 bad))
    (fun a41 => Or.elim (gb tt)
     (fun a42 => Or.elim (udm ff)
      (fun a43 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dK 0 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a40 a42 a43 bad)
      (fun a43 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dK 1 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 a40 a43 bad))
     (fun a42 => Or.elim (udm e)
      (fun a43 => Or.elim (ure tt)
       (fun a44 => Or.elim (udm ff)
        (fun a45 => Or.elim (udm d)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dK 2 p.h3 p.h9 p.h23 p.h29 p.h32 p.h33 ll.1 ll.2.2.2.1 ll.2.2.2.2.2 a43 a44 a45 a46)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dK 3 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 p.h31 p.h33 ll.1 a40 a41 a42 a46 bad))
        (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dK 4 p.h0 p.h2 p.h3 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a40 a42 a45 bad))
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dK 5 p.h0 p.h2 p.h5 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.2.1 a40 a43 a44 a45 a46 bad)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dK 6 p.h0 p.h2 p.h3 p.h5 p.h9 p.h11 p.h16 p.h21 p.h24 p.h33 a40 a43 a45 a46 bad))
        (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dK 7 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a40 a43 a45 bad)))
      (fun a43 => Or.elim (udm aa)
       (fun a44 => Or.elim (udm gg)
        (fun a45 => Or.elim (udm w)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dK 8 p.h0 p.h2 p.h3 p.h11 p.h13 p.h17 p.h22 p.h25 p.h31 a41 a42 a43 a44 a45 a46 bad)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dK 9 p.h0 p.h2 p.h3 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 a40 a41 a42 a43 a44 a45 a46 bad))
        (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dK 10 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h22 p.h24 p.h33 a40 a41 a44 a45 bad))
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dK 11 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 a40 a41 a44 bad)))))
   (fun a40 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dL 0 p.h0 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 bad)
 ·exact Or.elim (cN q)
   (fun a44 => Or.elim (uit ff)
    (fun a45 => Or.elim (g9 d)
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dL 1 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad)
     (fun a46 => Or.elim (udm gg)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dL 2 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h25 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a45 a46 a47 bad)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dL 3 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47)))
    (fun a45 => Or.elim (g8 d)
     (fun a46 => Or.elim (udm ff)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dL 4 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 bad)
      (fun a47 => Or.elim (gr d)
       (fun a48 => Or.elim (bF ff)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dL 5 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 a49 bad)
        (fun a49 => Or.elim (gq d)
         (fun a50 => Or.elim (cN ff)
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dL 6 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a50 a51 bad)
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dL 7 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a51 bad))
         (fun a50 => Or.elim (udm aa)
          (fun a51 => Or.elim (udm gg)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dL 8 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 hh.2.2.2.2.1 a44 a49 a50 a51 a52 bad)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dL 9 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a52))
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dL 10 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 a51 bad))))
       (fun a48 => Or.elim (go tt)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dL 11 p.h32 hh.2.2.2.2.1 a48 a49)
        (fun a49 => Or.elim (udm aa)
         (fun a50 => Or.elim (udm gg)
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dM 0 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 p.h31 a44 a47 a48 a49 a50 a51 bad)
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dM 1 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a51))
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dM 2 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 p.h31 hh.1 hh.2.2.2.2.2.2.1 a44 a46 a47 a49 a50 bad)))))
     (fun a46 => Or.elim (udm aa)
      (fun a47 => Or.elim (udm gg)
       (fun a48 => Or.elim (gz w)
        (fun a49 => Or.elim (bF q)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dM 3 p.h1 p.h3 p.h4 p.h9 p.h11 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a50)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dM 4 p.h0 p.h2 p.h11 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 a45 a46 a47 a48 a49 a50 bad))
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dM 5 p.h1 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a47 a48 a49))
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dM 6 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48))
      (fun a47 => Or.elim (udm e)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dM 7 p.h3 p.h14 p.h18 p.h23 hh.2.2.2.1 a47 a48 a49)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dM 8 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad))
       (fun a48 => Or.elim (bF aa)
        (fun a49 => Or.elim (udm gg)
         (fun a50 => Or.elim (gB w)
          (fun a51 => Or.elim (bF q)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dM 9 p.h1 p.h3 p.h4 p.h11 p.h18 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a52)
           (fun a52 => Or.elim p.vt
            (fun a53 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dM 10 p.h0 p.h2 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.2.1 a45 a46 a48 a49 a50 a51 a52 a53 bad)
            (fun a53 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dM 11 p.h18 a47 a53.2.2.2.1)))
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dN 0 p.h2 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a48 a49 a50 a51 bad))
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dN 1 p.h1 p.h3 p.h4 p.h11 p.h16 p.h18 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a50))
        (fun a49 => Or.elim (udm ff)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dN 2 p.h2 p.h3 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 bad)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dN 3 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a48 a50 bad)))))))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => Or.elim p.vt
     (fun a46 => Or.elim (gq d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dN 4 p.h2 p.h3 p.h4 p.h8 p.h17 p.h18 p.h20 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a47 a48 bad)
       (fun a48 => Or.elim (i1 d)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dN 5 p.h2 p.h7 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a49 bad)
        (fun a49 => Or.elim (hN tt)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dN 6 p.h32 hh.2.2.2.2.1 a49 a50)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dN 7 p.h2 p.h7 p.h17 p.h18 p.h20 p.h22 p.h25 p.h29 p.h31 hh.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 a48 a50 bad))))
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dN 8 p.h2 p.h7 p.h14 p.h17 p.h18 p.h20 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad))
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dN 9 p.h0 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a45 a46.1 a46.2.2.2.1 bad))
    (fun a45 => Or.elim (uit ff)
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dN 10 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 bad)
     (fun a46 => Or.elim (fN q)
      (fun a47 => Or.elim (cN z)
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dN 11 p.h0 p.h2 p.h3 p.h7 p.h11 p.h18 p.h22 p.h24 p.h27 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a46 a48 bad)
       (fun a48 => Or.elim (gx d)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dP 0 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h26 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a48 a49 bad)
        (fun a49 => Or.elim (ure tt)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dP 1 p.h32 hh.2.2.2.2.1 a49 a50)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dP 2 p.h0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h26 p.h31 hh.2.2.2.2.2.2.1 a46 a47 a48 a50 bad))))
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dP 3 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h20 p.h22 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 a47 bad))))
theorem PointEven74.cut3 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r-f)/2-(r-f)/2%2<=t)):
 0<=100000000*i-48680213*b-51524029*v+28583737*k+16544327*r-5464633*e-20516770*w+6511679*c-10506138*G+10572848*f+10572848*t-11700076*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply iK
private theorem iL {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0<=100000000*i-49922026*b-65455925*v+30137944*k+17252157*r-8740360*e-22102794*w+6493428*c-9592586*G+9649489*f+9649489*t-11859514*aa:=by
 by_contra! bad
 rcases p.br with zz|ll|hh
 ·exact Or.elim p.vt
   (fun a42 => Or.elim (uit gg)
    (fun a43 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dP 4 p.h15 p.h17 p.h25 a43)
    (fun a43 => Or.elim (udm aa)
     (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dP 5 p.h0 p.h2 p.h5 p.h6 p.h11 p.h12 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a44 bad)
     (fun a44 => Or.elim (udm q)
      (fun a45 => Or.elim (udm e)
       (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dP 6 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h15 p.h18 p.h21 p.h24 p.h33 a43 a44 a45 a46 bad)
       (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dP 7 p.h0 p.h2 p.h5 p.h11 p.h15 p.h18 p.h24 p.h33 zz.1.2.2.2.2.2.2.2 a42 a43 a44 a46 bad))
      (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dP 8 p.h2 p.h11 p.h13 p.h14 p.h18 p.h20 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a45 bad))))
   (fun a42 => Or.elim zz.2.2.1
    (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dP 9 a42.1 a48)
    (fun a48 => Or.elim (uit gg)
     (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dP 10 p.h15 p.h17 p.h25 a51)
     (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dP 11 p.h0 p.h2 p.h15 p.h18 p.h24 p.h33 a42.2.1 a42.2.2.1 a42.2.2.2.2.1 a48.1 a48.2.1 a48.2.2 a51 bad)))
 ·exact Or.elim p.vt
   (fun a40 => Or.elim (uit ff)
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (udm d)
      (fun a43 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dQ 0 p.h6 p.h8 p.h23 p.h29 a41 a43)
      (fun a43 => Or.elim (ure tt)
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dQ 1 p.h2 p.h3 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a41 a42 a44 bad)
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dQ 2 p.h2 p.h3 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h28 p.h31 p.h33 a41 a42 a43 a44 bad)))
     (fun a42 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dQ 3 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h23 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a41 a42 bad))
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (gb tt)
      (fun a43 => Or.elim (udm ff)
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dQ 4 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a43 a44 bad)
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dQ 5 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 a42 a44 bad))
      (fun a43 => Or.elim (udm e)
       (fun a44 => Or.elim (ure tt)
        (fun a45 => Or.elim (udm ff)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dQ 6 p.h0 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a44 a45 a46 bad)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dQ 7 p.h0 p.h2 p.h3 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a42 a43 a46 bad))
        (fun a45 => Or.elim (udm aa)
         (fun a46 => Or.elim (udm gg)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dQ 8 p.h2 p.h5 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.2.1 a40 a42 a44 a45 a46 a47 bad)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dQ 9 p.h0 p.h2 p.h5 p.h9 p.h11 p.h16 p.h21 p.h24 p.h33 a40 a42 a44 a46 a47 bad))
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dQ 10 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a42 a44 a46 bad)))
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (udm w)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dQ 11 p.h0 p.h2 p.h5 p.h13 p.h17 p.h22 p.h25 p.h31 a40 a41 a43 a44 a45 a46 a47 bad)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dU 0 p.h0 p.h2 p.h3 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 a41 a42 a43 a44 a45 a46 a47 bad))
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dU 1 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h22 p.h24 p.h33 a41 a42 a45 a46 bad))
        (fun a45 => Or.elim (ure tt)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dU 2 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 a42 a45 a46 bad)
         (fun a46 => Or.elim (bF aa)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dU 3 p.h0 p.h2 p.h3 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 a41 a42 a44 a46 a47 bad)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dU 4 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a42 a47 bad))))))
     (fun a42 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dU 5 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a42 bad)))
   (fun a40 => Or.elim (udm q)
    (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dU 6 p.h0 p.h2 p.h8 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 a40.1 a40.2.2.1 a40.2.2.2.2.2 a46 bad)
    (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dU 7 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40.2.1 a40.2.2.2.1 a46 bad))
 ·exact Or.elim (cN q)
   (fun a44 => Or.elim (uit ff)
    (fun a45 => Or.elim (g9 d)
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dU 8 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad)
     (fun a46 => Or.elim (udm gg)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dU 9 p.h2 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a45 a46 a47 bad)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dU 10 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47)))
    (fun a45 => Or.elim (g8 d)
     (fun a46 => Or.elim (udm ff)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dU 11 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 bad)
      (fun a47 => Or.elim (gr d)
       (fun a48 => Or.elim (bF ff)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dV 0 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 a49 bad)
        (fun a49 => Or.elim (gq d)
         (fun a50 => Or.elim (cN ff)
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dV 1 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a50 a51 bad)
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dV 2 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a51 bad))
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dV 3 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 bad)))
       (fun a48 => Or.elim (go tt)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dV 4 p.h32 hh.2.2.2.2.1 a48 a49)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dV 5 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 p.h31 hh.1 hh.2.2.2.2.2.2.1 a44 a47 a48 a49 bad))))
     (fun a46 => Or.elim (udm aa)
      (fun a47 => Or.elim (udm gg)
       (fun a48 => Or.elim (gz w)
        (fun a49 => Or.elim (bF q)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dV 6 p.h1 p.h3 p.h4 p.h9 p.h11 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a50)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dV 7 p.h0 p.h2 p.h11 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 a45 a46 a47 a48 a49 a50 bad))
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dV 8 p.h1 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a47 a48 a49))
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dV 9 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48))
      (fun a47 => Or.elim (udm e)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dV 10 p.h3 p.h14 p.h18 p.h23 hh.2.2.2.1 a47 a48 a49)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dV 11 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad))
       (fun a48 => Or.elim (bF aa)
        (fun a49 => Or.elim (udm gg)
         (fun a50 => Or.elim (gB w)
          (fun a51 => Or.elim p.vt
           (fun a52 => Or.elim (bF q)
            (fun a53 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dW 0 p.h1 p.h3 p.h4 p.h11 p.h18 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a53)
            (fun a53 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dW 1 p.h0 p.h2 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.2.1 a45 a46 a48 a49 a50 a51 a52 a53 bad))
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dW 2 p.h18 a47 a52.2.2.2.1))
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dW 3 p.h2 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a48 a49 a50 a51 bad))
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dW 4 p.h1 p.h3 p.h4 p.h11 p.h16 p.h18 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a50))
        (fun a49 => Or.elim (udm ff)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dW 5 p.h2 p.h3 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 bad)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dW 6 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a48 a50 bad)))))))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => Or.elim p.vt
     (fun a46 => Or.elim (gq d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dW 7 p.h2 p.h3 p.h4 p.h8 p.h17 p.h18 p.h20 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a47 a48 bad)
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dW 8 p.h2 p.h7 p.h17 p.h18 p.h20 p.h22 p.h25 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 a48 bad))
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dW 9 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad))
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dW 10 p.h0 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a45 a46.1 a46.2.2.2.1 bad))
    (fun a45 => Or.elim (uit ff)
     (fun a46 => Or.elim (gp q)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dW 11 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h18 p.h21 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 a47 bad)
      (fun a47 => Or.elim (bF gg)
       (fun a48 => Or.elim (gy d)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dY 0 p.h2 p.h3 p.h4 p.h8 p.h14 p.h18 p.h20 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 a47 a49 bad)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dY 1 p.h2 p.h4 p.h8 p.h12 p.h14 p.h17 p.h18 p.h20 p.h23 p.h25 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a46 a47 a48 a49 bad))
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dY 2 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a48 bad)))
     (fun a46 => Or.elim (gx d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dY 3 p.h0 p.h2 p.h8 p.h9 p.h11 p.h18 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a47 a48 bad)
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dY 4 p.h0 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h22 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a48 bad))
      (fun a47 => Or.elim (fN q)
       (fun a48 => Or.elim (cN z)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dY 5 p.h0 p.h2 p.h4 p.h8 p.h11 p.h14 p.h18 p.h20 p.h24 p.h27 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a47 a49 bad)
        (fun a49 => Or.elim (ure tt)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dY 6 p.h32 hh.2.2.2.2.1 a47 a50)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dY 7 p.h0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h26 p.h31 hh.2.2.2.2.2.2.1 a46 a48 a49 a50 bad)))
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dY 8 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h20 p.h22 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 a48 bad)))))
theorem PointEven74.cut4 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r-f)/2-(r-f)/2%2<=t)):
 0<=100000000*i-49922026*b-65455925*v+30137944*k+17252157*r-8740360*e-22102794*w+6493428*c-9592586*G+9649489*f+9649489*t-11859514*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply iL
private theorem iM {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0<=100000000*i-51768206*b-64728014*v+29585629*k+17102110*r-7497531*e-21547848*w+6517487*c-10079672*G+10099577*f+10099577*t-10653042*aa:=by
 by_contra! bad
 rcases p.br with zz|ll|hh
 ·exact Or.elim p.vt
   (fun a42 => Or.elim (uit gg)
    (fun a43 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dY 9 p.h15 p.h17 p.h25 a43)
    (fun a43 => Or.elim (udm aa)
     (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dY 10 p.h0 p.h2 p.h5 p.h6 p.h11 p.h12 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a44 bad)
     (fun a44 => Or.elim (udm q)
      (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dY 11 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h15 p.h18 p.h21 p.h24 p.h33 zz.1.2.2.2.2.2.2.2 a43 a44 a45 bad)
      (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dZ 0 p.h2 p.h11 p.h13 p.h14 p.h18 p.h20 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a45 bad))))
   (fun a42 => Or.elim zz.2.2.1
    (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dZ 1 a42.1 a48)
    (fun a48 => Or.elim (uit gg)
     (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dZ 2 p.h15 p.h17 p.h25 a51)
     (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dZ 3 p.h0 p.h2 p.h11 p.h14 p.h18 p.h24 p.h30 zz.1.2.1 a42.2.1 a42.2.2.2.1 a48.1 a48.2.1 a48.2.2 a51 bad)))
 ·exact Or.elim p.vt
   (fun a40 => Or.elim (uit ff)
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (udm d)
      (fun a43 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dZ 4 p.h6 p.h8 p.h23 p.h29 a41 a43)
      (fun a43 => Or.elim (ure tt)
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dZ 5 p.h2 p.h3 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a41 a42 a44 bad)
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dZ 6 p.h2 p.h3 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h28 p.h31 p.h33 a41 a42 a43 a44 bad)))
     (fun a42 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dZ 7 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h23 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a41 a42 bad))
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (gb tt)
      (fun a43 => Or.elim (udm ff)
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dZ 8 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a43 a44 bad)
       (fun a44 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dZ 9 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 a42 a44 bad))
      (fun a43 => Or.elim (udm e)
       (fun a44 => Or.elim (ure tt)
        (fun a45 => Or.elim (udm ff)
         (fun a46 => Or.elim (udm d)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dZ 10 p.h3 p.h9 p.h23 p.h29 p.h32 p.h33 ll.1 ll.2.2.2.1 ll.2.2.2.2.2 a44 a45 a46 a47)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z dZ 11 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 p.h31 p.h33 ll.1 a41 a42 a43 a47 bad))
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e5 0 p.h0 p.h2 p.h3 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a42 a43 a46 bad))
        (fun a45 => Or.elim (udm aa)
         (fun a46 => Or.elim (udm gg)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e5 1 p.h2 p.h5 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.2.1 a40 a42 a44 a45 a46 a47 bad)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e5 2 p.h0 p.h2 p.h5 p.h9 p.h11 p.h16 p.h21 p.h24 p.h33 a40 a42 a44 a46 a47 bad))
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e5 3 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a42 a44 a46 bad)))
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (udm w)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e5 4 p.h0 p.h2 p.h5 p.h13 p.h17 p.h22 p.h25 p.h31 a40 a41 a43 a44 a45 a46 a47 bad)
          (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e5 5 p.h0 p.h2 p.h3 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 a41 a42 a43 a44 a45 a46 a47 bad))
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e5 6 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h22 p.h24 p.h33 a41 a42 a45 a46 bad))
        (fun a45 => Or.elim (ure tt)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e5 7 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 a42 a45 a46 bad)
         (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e5 8 p.h0 p.h2 p.h3 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a41 a42 a44 a46 bad)))))
     (fun a42 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e5 9 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a42 bad)))
   (fun a40 => Or.elim (udm q)
    (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e5 10 p.h0 p.h2 p.h8 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 a40.1 a40.2.2.1 a40.2.2.2.2.2 a46 bad)
    (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e5 11 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40.2.1 a40.2.2.2.1 a46 bad))
 ·exact Or.elim (cN q)
   (fun a44 => Or.elim (uit ff)
    (fun a45 => Or.elim (g9 d)
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e6 0 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad)
     (fun a46 => Or.elim (udm gg)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e6 1 p.h2 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a45 a46 a47 bad)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e6 2 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47)))
    (fun a45 => Or.elim (g8 d)
     (fun a46 => Or.elim (udm ff)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e6 3 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 bad)
      (fun a47 => Or.elim (gr d)
       (fun a48 => Or.elim (bF ff)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e6 4 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 a49 bad)
        (fun a49 => Or.elim (gq d)
         (fun a50 => Or.elim (cN ff)
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e6 5 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a50 a51 bad)
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e6 6 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a51 bad))
         (fun a50 => Or.elim (udm aa)
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e6 7 p.h0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h21 p.h22 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 a51 bad)
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e6 8 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 a51 bad))))
       (fun a48 => Or.elim (go tt)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e6 9 p.h32 hh.2.2.2.2.1 a48 a49)
        (fun a49 => Or.elim (udm aa)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e6 10 p.h0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h21 p.h22 p.h28 p.h31 hh.2.2.2.2.2.2.1 a44 a47 a48 a49 a50 bad)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e6 11 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 p.h31 hh.1 hh.2.2.2.2.2.2.1 a44 a46 a47 a49 a50 bad)))))
     (fun a46 => Or.elim (udm aa)
      (fun a47 => Or.elim (udm gg)
       (fun a48 => Or.elim (gz w)
        (fun a49 => Or.elim (bF q)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e7 0 p.h1 p.h3 p.h4 p.h9 p.h11 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a50)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e7 1 p.h0 p.h2 p.h11 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 a45 a46 a47 a48 a49 a50 bad))
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e7 2 p.h1 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a47 a48 a49))
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e7 3 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48))
      (fun a47 => Or.elim (udm e)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e7 4 p.h3 p.h14 p.h18 p.h23 hh.2.2.2.1 a47 a48 a49)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e7 5 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad))
       (fun a48 => Or.elim (bF aa)
        (fun a49 => Or.elim (udm gg)
         (fun a50 => Or.elim (gB w)
          (fun a51 => Or.elim p.vt
           (fun a52 => Or.elim (bF q)
            (fun a53 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e7 6 p.h1 p.h3 p.h4 p.h11 p.h18 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a53)
            (fun a53 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e7 7 p.h0 p.h2 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.2.1 a45 a46 a48 a49 a50 a51 a52 a53 bad))
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e7 8 p.h18 a47 a52.2.2.2.1))
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e7 9 p.h2 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a48 a49 a50 a51 bad))
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e7 10 p.h1 p.h3 p.h4 p.h11 p.h16 p.h18 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a50))
        (fun a49 => Or.elim (udm ff)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e7 11 p.h2 p.h3 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 bad)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e8 0 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a48 a50 bad)))))))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => Or.elim p.vt
     (fun a46 => Or.elim (gq d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e8 1 p.h2 p.h3 p.h4 p.h8 p.h17 p.h18 p.h20 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a47 a48 bad)
       (fun a48 => Or.elim (i1 d)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e8 2 p.h2 p.h7 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a49 bad)
        (fun a49 => Or.elim (hN tt)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e8 3 p.h32 hh.2.2.2.2.1 a49 a50)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e8 4 p.h2 p.h7 p.h17 p.h18 p.h20 p.h22 p.h25 p.h29 p.h31 hh.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 a48 a50 bad))))
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e8 5 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad))
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e8 6 p.h0 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a45 a46.1 a46.2.2.2.1 bad))
    (fun a45 => Or.elim (uit ff)
     (fun a46 => Or.elim (gp q)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e8 7 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h18 p.h21 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 a47 bad)
      (fun a47 => Or.elim (bF gg)
       (fun a48 => Or.elim (gy d)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e8 8 p.h2 p.h3 p.h4 p.h8 p.h14 p.h18 p.h20 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 a47 a49 bad)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e8 9 p.h2 p.h4 p.h8 p.h12 p.h14 p.h17 p.h18 p.h20 p.h23 p.h25 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a46 a47 a48 a49 bad))
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e8 10 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a48 bad)))
     (fun a46 => Or.elim (gx d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => Or.elim (gp q)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e8 11 p.h0 p.h2 p.h3 p.h9 p.h11 p.h18 p.h21 p.h22 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a46 a49 bad)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e9 0 p.h2 p.h3 p.h4 p.h8 p.h18 p.h20 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a47 a48 a49 bad))
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e9 1 p.h0 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h22 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a48 bad))
      (fun a47 => Or.elim (fN q)
       (fun a48 => Or.elim (cN z)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e9 2 p.h0 p.h2 p.h4 p.h8 p.h11 p.h14 p.h18 p.h20 p.h24 p.h27 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a47 a49 bad)
        (fun a49 => Or.elim (ure tt)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e9 3 p.h32 hh.2.2.2.2.1 a47 a50)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e9 4 p.h0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h26 p.h31 hh.2.2.2.2.2.2.1 a46 a48 a49 a50 bad)))
       (fun a48 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e9 5 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h20 p.h22 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 a48 bad)))))
theorem PointEven74.cut5 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r-f)/2-(r-f)/2%2<=t)):
 0<=100000000*i-51768206*b-64728014*v+29585629*k+17102110*r-7497531*e-21547848*w+6517487*c-10079672*G+10099577*f+10099577*t-10653042*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply iM
private theorem iN {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullFlat74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0<=100000000*i-67076932*b-65015083*v+27532732*k+16636448*r+5830820*e-22467268*w+7146023*c-100000000*j+8536639*G-38338361*t+23323278*aa:=by
 by_contra! bad
 rcases p.br with zz|ll|hh
 ·exact Or.elim p.vt
   (fun a44 => Or.elim (udm q)
    (fun a45 => Or.elim (uit gg)
     (fun a46 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e9 6 p.h15 p.h17 p.h25 a46)
     (fun a46 => Or.elim (uit aa)
      (fun a47 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e9 7 p.h9 p.h19 a47)
      (fun a47 => Or.elim (udm u)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => Or.elim (udm d)
         (fun a50 => Or.elim (udm i)
          (fun a51 => Or.elim (uit q)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e9 8 p.h5 p.h8 p.h9 p.h21 p.h23 p.h29 p.h31 zz.1.2.2.2.2.2.1 a48 a49 a50 a52)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e9 9 p.h2 p.h10 p.h15 p.h20 p.h23 p.h24 p.h29 p.h31 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.2.2.2 a44 a46 a47 a48 a49 a50 a51 a52 bad))
          (fun a51 => Or.elim (udm w)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e9 10 p.h2 p.h5 p.h15 p.h23 p.h24 p.h29 p.h31 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a44 a46 a47 a48 a49 a50 a51 a52 bad)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z e9 11 p.h3 p.h11 p.h15 p.h21 p.h23 p.h24 p.h29 p.h31 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a45 a46 a47 a48 a49 a50 a51 a52 bad)))
         (fun a50 => Or.elim (uit q)
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z ee 0 p.h2 p.h4 p.h5 p.h7 p.h11 p.h15 p.h19 p.h21 p.h24 p.h35 zz.1.2.2.2.1 a44 a46 a47 a51 bad)
          (fun a51 => Or.elim (uit ff)
           (fun a52 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z ee 1 p.h12 p.h23 zz.1.2.2.2.2.2.1 a52)
           (fun a52 => Or.elim (udm tt)
            (fun a53 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z ee 2 p.h28 p.h33 a50 a53)
            (fun a53 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z ee 3 p.h2 p.h4 p.h7 p.h14 p.h15 p.h19 p.h20 p.h22 p.h24 p.h32 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.1 a44 a46 a51 a52 a53 bad)))))
        (fun a49 => Or.elim (uit q)
         (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z ee 4 p.h2 p.h4 p.h5 p.h7 p.h11 p.h15 p.h19 p.h21 p.h24 p.h35 zz.1.2.2.2.1 a44 a46 a47 a50 bad)
         (fun a50 => Or.elim (udm aa)
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z ee 5 p.h2 p.h4 p.h7 p.h13 p.h15 p.h19 p.h20 p.h22 p.h24 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.1 a44 a46 a49 a50 a51 bad)
          (fun a51 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z ee 6 p.h2 p.h3 p.h4 p.h7 p.h11 p.h13 p.h15 p.h19 p.h21 p.h22 p.h24 p.h35 zz.1.2.2.2.1 a45 a46 a49 a51 bad))))
       (fun a48 => Or.elim (uit q)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z ee 7 p.h2 p.h4 p.h5 p.h7 p.h15 p.h19 p.h21 p.h24 p.h30 p.h35 zz.1.2.2.2.1 a44 a46 a47 a48 a49 bad)
        (fun a49 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z ee 8 p.h2 p.h4 p.h6 p.h7 p.h13 p.h14 p.h15 p.h19 p.h20 p.h24 p.h30 p.h35 zz.1.2.2.2.1 a44 a46 a48 a49 bad)))))
    (fun a45 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z ee 9 p.h2 p.h4 p.h6 p.h7 p.h15 p.h17 p.h19 p.h20 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.1 zz.1.2.2.2.2.2.2.1 a44 a45 bad))
   (fun a44 => Or.elim zz.2.2.1
    (fun a50 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z ee 10 a44.1 a50)
    (fun a50 => Or.elim (uit gg)
     (fun a53 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z ee 11 p.h15 p.h17 p.h25 a53)
     (fun a53 => Or.elim (udm tt)
      (fun a54 => Or.elim (uit u)
       (fun a55 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fM 0 p.h0 p.h2 p.h7 p.h15 p.h19 p.h24 p.h31 p.h35 zz.1.2.2.2.1 a44.2.1 a44.2.2.1 a44.2.2.2.2.1 a50.2.2 a53 a55 bad)
       (fun a55 => Or.elim zz.2.2.2
        (fun a56 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fM 1 a44.1 a56)
        (fun yz => Or.elim yz (fun a56 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fM 2 p.h30 a44.2.2.2.1 a50.2.1 a55 a56) (fun a56 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fM 3 p.h0 p.h2 p.h7 p.h15 p.h19 p.h24 p.h30 p.h35 zz.1.2.2.2.1 a44.2.1 a44.2.2.2.1 a50.2.1 a53 a55 a56 bad))))
      (fun a54 => a7 i b v k r e w a c j G f t q aa gg ff d tt u z fM 4 p.h0 p.h2 p.h7 p.h14 p.h15 p.h19 p.h24 p.h32 p.h35 zz.1.2.2.2.1 a44.2.1 a44.2.2.1 a44.2.2.2.2.1 a50.2.2 a53 a54 bad))))
 ·exact a7 i b v k r e w a c j G f t q aa gg ff d tt u z fM 5 p.h0 p.h2 p.h4 p.h6 p.h8 p.h9 p.h11 p.h17 p.h19 p.h35 ll.1 ll.2.2.1 ll.2.2.2.2 bad
 ·exact a7 i b v k r e w a c j G f t q aa gg ff d tt u z fM 6 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h19 p.h35 hh.1 hh.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 bad
theorem PointEven74.cut6 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:(a-w-r)%2=0/\(r-f)%4=0/\t=a%2):
 0<=100000000*i-67076932*b-65015083*v+27532732*k+16636448*r+5830820*e-22467268*w+7146023*c-100000000*j+8536639*G-38338361*t+23323278*(a/2):=by
 have pp:=p.uCN5 h
 clear p h
 revert pp
 apply iN
end ProximityPrize.SubmissionBinaryLower.T60
