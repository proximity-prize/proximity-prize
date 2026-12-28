import ProximityPrize.SubmissionBinaryLower.EvenWeight74
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.T60
structure HullMoving74 (i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ):Prop where
 h0:0 ≤ i
 h1:0 ≤ b
 h2:0 ≤ i-b
 h3:0 ≤ v
 h4:0 ≤ -i-v+1
 h5:0 ≤ i+k
 h6:0 ≤ r
 h7:0 ≤ e
 h8:0 ≤ -e+1
 h9:0 ≤ a
 h10:0 ≤ 6*i+4*k+r-2*w
 h11:0 ≤ 3*i-b-4*v+2*k-w
 h12:0 ≤ i+f
 h13:0 ≤ r-f
 h14:0 ≤ i-a+2*f+1
 h15:0 ≤ G
 h16:0 ≤ -c+G
 h17:0 ≤ c-G+32
 h18:0 ≤ a-2*aa
 h19:0 ≤ -a+2*aa+1
 h20:0 ≤ k-r+w-16*q
 h21:0 ≤ -k+r-w+16*q
 h22:0 ≤ -e+f-2*ff
 h23:0 ≤ e-f+2*ff
 h24:0 ≤ c-64*gg
 h25:0 ≤ -c+64*gg
 h26:0 ≤ G-32*z
 h27:0 ≤ -G+32*z
 h28:0 ≤ r-f-2*d
 h29:0 ≤ -r+f+2*d
 h30:0 ≤ t
 h31:0 ≤ t-2*tt
 h32:0 ≤ -t+2*tt
 h33:0 ≤ w-a-G+f+t+1
 vt:(0 ≤ -v) ∨ (0 ≤ v-1 ∧ 0 ≤ -v+1 ∧ 0 ≤ a-1 ∧ 0 ≤ -a+1 ∧ 0 ≤ 2*k-w-4 ∧ 0 ≤ r-1)
 br:((0 ≤ G ∧ 0 ≤ -G ∧ 0 ≤ j ∧ 0 ≤ -j ∧ 0 ≤ 2*i-2*w+a ∧ 0 ≤ -i-e+1 ∧ 0 ≤ i+r-w ∧ 0 ≤ i+r-e-w) ∧ ((0 ≤ w) ∨ (0 ≤ k+w)) ∧ ((0 ≤ -v) ∨ (0 ≤ -e ∧ 0 ≤ r-2 ∧ 0 ≤ -w)) ∧ ((0 ≤ -v) ∨ (0 ≤ w) ∨ (0 ≤ k+w-1))) ∨ (0 ≤ G-32 ∧ 0 ≤ -e+j ∧ 0 ≤ e-j ∧ 0 ≤ -i-v+e ∧ 0 ≤ t-d+1 ∧ 0 ≤ i+r-w) ∨ (0 ≤ G-32 ∧ 0 ≤ -e+j ∧ 0 ≤ e-j ∧ 0 ≤ -i-v+e ∧ 0 ≤ t-d+1 ∧ 0 ≤ -i-r+w-1 ∧ 0 ≤ r+w-a-2*G ∧ 0 ≤ -r-w+a+2*G ∧ 0 ≤ i-4*v+2*r-w ∧ 0 ≤ 5*i+4*r-2*e-5*w+4*G+2)

theorem PointEven74.uAA1 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0≤t ∧ t%2=0 ∧ a+G-w-f≤t+1 ∧ (G=0 ∨ (r-f)/2-(r-f)/2%2≤t)) :
 HullMoving74 i b v k r e w a c j G f t ((k-r+w)/16) (a/2) ((G/32)/2) (f/2) ((r-f)/2) (t/2) 0 (G/32):=by
 obtain ⟨base,three,ords,fst,br⟩:=p
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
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
 ·clear * - three; omega
 clear three
 rcases br with ⟨hz,hj,ha,hie,hw,hew,hneg,h3⟩ | ⟨hg,hj,hie,hl | hh⟩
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
 h0:0 ≤ i
 h1:0 ≤ b
 h2:0 ≤ i-b
 h3:0 ≤ v
 h4:0 ≤ -i-v+1
 h5:0 ≤ i+k
 h6:0 ≤ r
 h7:0 ≤ e
 h8:0 ≤ -e+1
 h9:0 ≤ a
 h10:0 ≤ 6*i+4*k+r-2*w
 h11:0 ≤ 3*i-b-4*v+2*k-w
 h12:0 ≤ i+f
 h13:0 ≤ r-f
 h14:0 ≤ i-a+2*f+1
 h15:0 ≤ G
 h16:0 ≤ -c+G
 h17:0 ≤ c-G+32
 h18:0 ≤ a-2*aa
 h19:0 ≤ -a+2*aa+1
 h20:0 ≤ k-r+w-16*q
 h21:0 ≤ -k+r-w+16*q
 h22:0 ≤ -e+f-2*ff
 h23:0 ≤ e-f+2*ff
 h24:0 ≤ c-64*gg
 h25:0 ≤ -c+64*gg
 h26:0 ≤ G-32*z
 h27:0 ≤ -G+32*z
 h28:0 ≤ r-f-2*d
 h29:0 ≤ -r+f+2*d
 h30:0 ≤ -r-w+a-2*u
 h31:0 ≤ r+w-a+2*u
 h32:0 ≤ r-f-4*tt
 h33:0 ≤ -r+f+4*tt
 h34:0 ≤ -a+t+2*aa
 h35:0 ≤ a-t-2*aa
 vt:(0 ≤ -v) ∨ (0 ≤ v-1 ∧ 0 ≤ -v+1 ∧ 0 ≤ a-1 ∧ 0 ≤ -a+1 ∧ 0 ≤ 2*k-w-4 ∧ 0 ≤ r-1)
 br:((0 ≤ G ∧ 0 ≤ -G ∧ 0 ≤ j ∧ 0 ≤ -j ∧ 0 ≤ 2*i-2*w+a ∧ 0 ≤ -i-e+1 ∧ 0 ≤ i+r-w ∧ 0 ≤ i+r-e-w) ∧ ((0 ≤ w) ∨ (0 ≤ k+w)) ∧ ((0 ≤ -v) ∨ (0 ≤ -e ∧ 0 ≤ r-2 ∧ 0 ≤ -w)) ∧ ((0 ≤ -v) ∨ (0 ≤ w) ∨ (0 ≤ k+w-1))) ∨ (0 ≤ G-32 ∧ 0 ≤ -e+j ∧ 0 ≤ e-j ∧ 0 ≤ -i-v+e ∧ 0 ≤ i+r-w) ∨ (0 ≤ G-32 ∧ 0 ≤ -e+j ∧ 0 ≤ e-j ∧ 0 ≤ -i-v+e ∧ 0 ≤ -i-r+w-1 ∧ 0 ≤ r+w-a-2*G ∧ 0 ≤ -r-w+a+2*G ∧ 0 ≤ i-4*v+2*r-w ∧ 0 ≤ 5*i+4*r-2*e-5*w+4*G+2)

theorem PointEven74.uCN5 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:(a-w-r)%2=0 ∧ (r-f)%4=0 ∧ t=a%2) :
 HullFlat74 i b v k r e w a c j G f t ((k-r+w)/16) (a/2) ((G/32)/2) (f/2) ((r-f)/2) ((r-f)/4) ((a-w-r)/2) (G/32):=by
 obtain ⟨base,three,ords,fst,br⟩:=p
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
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
 ·clear * - three; omega
 clear three
 rcases br with ⟨hz,hj,ha,hie,hw,hew,hneg,h3⟩ | ⟨hg,hj,hie,hl | hh⟩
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

private theorem ub4 (i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ) {cs:List FQ.C} (h:FQ.allOk 21 cs = true) (idx:Nat):
 FQ.ApplyRows [i,b,v,k,r,e,w,a,c,j,G,f,t,q,aa,gg,ff,d,tt,u,z] (FQ.getC cs idx).rs :=
 FQ.applyC _ 21 cs h idx rfl
private theorem uit (w:ℤ):(0 ≤ -w-1) ∨ (0 ≤ w):=by omega
private theorem udm (w:ℤ):(0 ≤ -w) ∨ (0 ≤ w-1):=by omega
private theorem uj8 (w:ℤ):(0 ≤ -w+1) ∨ (0 ≤ w-2):=by omega
private theorem uoF (w:ℤ):(0 ≤ -w+2) ∨ (0 ≤ w-3):=by omega
private theorem uDdN (w:ℤ):(0 ≤ -w+3) ∨ (0 ≤ w-4):=by omega
private theorem uAmP (w:ℤ):(0 ≤ -w+4) ∨ (0 ≤ w-5):=by omega
private theorem uAPm (w:ℤ):(0 ≤ -w+5) ∨ (0 ≤ w-6):=by omega
private theorem uAPn (w:ℤ):(0 ≤ -w+7) ∨ (0 ≤ w-8):=by omega
private theorem uACF (w:ℤ):(0 ≤ -w+8) ∨ (0 ≤ w-9):=by omega
private theorem uBOE (w:ℤ):(0 ≤ -w+9) ∨ (0 ≤ w-10):=by omega
private theorem u5a (w:ℤ):(0 ≤ -w+10) ∨ (0 ≤ w-11):=by omega
private theorem uAPh (w:ℤ):(0 ≤ -w+11) ∨ (0 ≤ w-12):=by omega
private theorem u3C (w:ℤ):(0 ≤ -w+12) ∨ (0 ≤ w-13):=by omega
private theorem u3D (w:ℤ):(0 ≤ -w+13) ∨ (0 ≤ w-14):=by omega
private theorem u3E (w:ℤ):(0 ≤ -w+14) ∨ (0 ≤ w-15):=by omega
private theorem ure (w:ℤ):(0 ≤ -w+15) ∨ (0 ≤ w-16):=by omega
private theorem uDdL (w:ℤ):(0 ≤ -w+16) ∨ (0 ≤ w-17):=by omega
private theorem uDdM (w:ℤ):(0 ≤ -w+29) ∨ (0 ≤ w-30):=by omega
private theorem uDdO (w:ℤ):(0 ≤ -w+30) ∨ (0 ≤ w-31):=by omega
private theorem uAPi (w:ℤ):(0 ≤ -w+31) ∨ (0 ≤ w-32):=by omega
private theorem uAPj (w:ℤ):(0 ≤ -w+32) ∨ (0 ≤ w-33):=by omega
private theorem uAPk (w:ℤ):(0 ≤ -w+38) ∨ (0 ≤ w-39):=by omega
private theorem uAPl (w:ℤ):(0 ≤ -w+39) ∨ (0 ≤ w-40):=by omega
private def qR0:FQ.R:=.le (.k 0) (.v 10)
private def qR1:FQ.R:=.le (.k 0) (.add (.sub (.v 8) (.v 10)) (.k 32))
private def qR2:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.mul 64 (.v 15)))
private def qR3:FQ.R:=.le (.k 0) (.sub (.neg (.v 15)) (.k 1))
private def qR4:FQ.R:=.le (.k 0) (.v 0)
private def qR5:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 1))
private def qR6:FQ.R:=.le (.k 0) (.add (.v 0) (.v 3))
private def qR7:FQ.R:=.le (.k 0) (.v 4)
private def qR8:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 3 (.v 0)) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.v 6))
private def qR9:FQ.R:=.le (.k 0) (.add (.v 0) (.v 11))
private def qR10:FQ.R:=.le (.k 0) (.sub (.v 8) (.mul 64 (.v 15)))
private def qR11:FQ.R:=.le (.k 0) (.v 12)
private def qR12:FQ.R:=.le (.k 0) (.neg (.v 10))
private def qR13:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.v 4)) (.v 5)) (.v 6))
private def qR14:FQ.R:=.le (.k 0) (.neg (.v 2))
private def qR15:FQ.R:=.le (.k 0) (.v 15)
private def qR16:FQ.R:=.le (.k 0) (.neg (.v 14))
private def qR17:FQ.R:=.lt (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 41852423 (.v 1))) (.mul 73778485 (.v 2))) (.mul 30609576 (.v 3))) (.mul 18914689 (.v 4))) (.mul 9897803 (.v 5))) (.mul 22842762 (.v 6))) (.mul 6800069 (.v 8))) (.mul 10492696 (.v 10))) (.mul 10590105 (.v 11))) (.mul 10590105 (.v 12))) (.mul 13776892 (.v 14))) (.k 0)
private def qR18:FQ.R:=.le (.k 0) (.v 2)
private def qR19:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 11))
private def qR20:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 0) (.v 7)) (.mul 2 (.v 11))) (.k 1))
private def qR21:FQ.R:=.le (.k 0) (.sub (.v 7) (.mul 2 (.v 14)))
private def qR22:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 3)) (.v 4)) (.v 6)) (.mul 16 (.v 13)))
private def qR23:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.v 6) (.v 7)) (.v 10)) (.v 11)) (.v 12)) (.k 1))
private def qR24:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 1))
private def qR25:FQ.R:=.le (.k 0) (.neg (.v 13))
private def qR26:FQ.R:=.le (.k 0) (.neg (.v 5))
private def qR27:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 1))
private def qR28:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.mul 16 (.v 13)))
private def qR29:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.v 4)) (.v 6))
private def qR30:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 1))
private def qR31:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private def qR32:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.k 1))
private def qR33:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.k 1))
private def qR34:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 2))
private def qR35:FQ.R:=.le (.k 0) (.neg (.v 6))
private def qR36:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.k 1))
private def qR37:FQ.R:=.le (.k 0) (.add (.sub (.v 5) (.v 11)) (.mul 2 (.v 16)))
private def qR38:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.mul 2 (.v 17)))
private def qR39:FQ.R:=.le (.k 0) (.sub (.neg (.v 16)) (.k 1))
private def qR40:FQ.R:=.le (.k 0) (.neg (.v 17))
private def qR41:FQ.R:=.le (.k 0) (.v 7)
private def qR42:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.mul 2 (.v 17)))
private def qR43:FQ.R:=.le (.k 0) (.sub (.v 10) (.k 32))
private def qR44:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 1))
private def qR45:FQ.R:=.le (.k 0) (.add (.sub (.v 12) (.v 17)) (.k 1))
private def qR46:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.mul 2 (.v 18)))
private def qR47:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.k 14))
private def qR48:FQ.R:=.le (.k 0) (.neg (.v 16))
private def qR49:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.v 11)) (.mul 2 (.v 16)))
private def qR50:FQ.R:=.le (.k 0) (.sub (.v 16) (.k 1))
private def qR51:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.k 15))
private def qR52:FQ.R:=.le (.k 0) (.v 5)
private def qR53:FQ.R:=.le (.k 0) (.sub (.v 12) (.mul 2 (.v 18)))
private def qR54:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 15))
private def qR55:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 0)) (.v 2)) (.v 5))
private def qR56:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 16))
private def qR57:FQ.R:=.le (.k 0) (.neg (.v 15))
private def qR58:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 10))
private def qR59:FQ.R:=.le (.k 0) (.sub (.v 15) (.k 1))
private def qR60:FQ.R:=.le (.k 0) (.v 16)
private def qR61:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 1))
private def qR62:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.k 1))
private def qR63:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 2))
private def qR64:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 1))
private def qR65:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 1))
private def qR66:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 4) (.v 6)) (.v 7)) (.mul 2 (.v 10)))
private def qR67:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.k 2))
private def qR68:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 13))
private def qR69:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 14))
private def qR70:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 12))
private def qR71:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 11))
private def qR72:FQ.R:=.le (.k 0) (.add (.neg (.v 16)) (.k 1))
private def qR73:FQ.R:=.le (.k 0) (.sub (.v 16) (.k 2))
private def qR74:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 12))
private def qR75:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.k 5))
private def qR76:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 6))
private def qR77:FQ.R:=.le (.k 0) (.v 1)
private def qR78:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 0)) (.v 2)) (.k 1))
private def qR79:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 0)) (.v 4)) (.v 6)) (.k 1))
private def qR80:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.k 1))
private def qR81:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 13))
private def qR82:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.k 38))
private def qR83:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 2))
private def qR84:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 7)) (.mul 2 (.v 14))) (.k 1))
private def qR85:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 6)) (.v 7)) (.mul 2 (.v 10)))
private def qR86:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 39))
private def qR87:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.k 39))
private def qR88:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 40))
private def qR89:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 0) (.mul 4 (.v 2))) (.mul 2 (.v 4))) (.v 6))
private def qR90:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 3))
private def qR91:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 10))
private def qR92:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.mul 5 (.v 0)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 5 (.v 6))) (.mul 4 (.v 10))) (.k 2))
private def qR93:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.k 4))
private def qR94:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 5))
private def qR95:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 11))
private def qR96:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 31))
private def qR97:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 32))
private def qR98:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.k 8))
private def qR99:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 9))
private def qR100:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 0)) (.v 5)) (.k 1))
private def qR101:FQ.R:=.lt (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 54475607 (.v 1))) (.mul 88502303 (.v 2))) (.mul 32246323 (.v 3))) (.mul 18460210 (.v 4))) (.mul 6443582 (.v 5))) (.mul 19576194 (.v 6))) (.mul 6786479 (.v 8))) (.mul 18236899 (.v 10))) (.mul 18306049 (.v 11))) (.mul 18306049 (.v 12))) (.mul 24351248 (.v 14))) (.k 0)
private def qR102:FQ.R:=.le (.k 0) (.neg (.v 18))
private def qR103:FQ.R:=.le (.k 0) (.neg (.v 0))
private def qR104:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 1))
private def qR105:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 1))
private def qR106:FQ.R:=.le (.k 0) (.sub (.neg (.v 13)) (.k 1))
private def qR107:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.k 1))
private def qR108:FQ.R:=.le (.k 0) (.v 13)
private def qR109:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 2))
private def qR110:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 1))
private def qR111:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 2))
private def qR112:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.k 13))
private def qR113:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.k 12))
private def qR114:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 13))
private def qR115:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 14))
private def qR116:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.mul 32 (.v 20)))
private def qR117:FQ.R:=.le (.k 0) (.add (.neg (.v 20)) (.k 2))
private def qR118:FQ.R:=.le (.k 0) (.sub (.v 10) (.mul 32 (.v 20)))
private def qR119:FQ.R:=.le (.k 0) (.sub (.v 20) (.k 3))
private def qR120:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.k 7))
private def qR121:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 32))
private def qR122:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 8))
private def qR123:FQ.R:=.le (.k 0) (.add (.neg (.v 15)) (.k 1))
private def qR124:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 33))
private def qR125:FQ.R:=.le (.k 0) (.sub (.v 15) (.k 2))
private def qR126:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 6 (.v 0)) (.mul 4 (.v 3))) (.v 4)) (.mul 2 (.v 6)))
private def qR127:FQ.R:=.le (.k 0) (.neg (.v 9))
private def qR128:FQ.R:=.lt (.sub (.add (.add (.sub (.sub (.add (.sub (.sub (.add (.add (.add (.sub (.mul 100000000 (.v 0)) (.mul 56564734 (.v 1))) (.mul 100000000 (.v 2))) (.mul 44693814 (.v 3))) (.mul 26816288 (.v 4))) (.mul 24520084 (.v 5))) (.mul 34081441 (.v 6))) (.mul 7161387 (.v 8))) (.mul 1245188 (.v 9))) (.mul 10197310 (.v 10))) (.mul 10404842 (.v 11))) (.mul 10404842 (.v 12))) (.mul 20809684 (.v 14))) (.k 0)
private def qR129:FQ.R:=.le (.k 0) (.add (.sub (.mul 2 (.v 0)) (.mul 2 (.v 6))) (.v 7))
private def qR130:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.k 2))
private def qR131:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 3))
private def qR132:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 9))
private def qR133:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.k 2))
private def qR134:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 3))
private def qR135:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.k 16))
private def qR136:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.k 3))
private def qR137:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 4))
private def qR138:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 17))
private def qR139:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 30))
private def qR140:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 29))
private def qR141:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 30))
private def qR142:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 31))
private def qR143:FQ.R:=.lt (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 48680213 (.v 1))) (.mul 51524029 (.v 2))) (.mul 28583737 (.v 3))) (.mul 16544327 (.v 4))) (.mul 5464633 (.v 5))) (.mul 20516770 (.v 6))) (.mul 6511679 (.v 8))) (.mul 10506138 (.v 10))) (.mul 10572848 (.v 11))) (.mul 10572848 (.v 12))) (.mul 11700076 (.v 14))) (.k 0)
private def qR144:FQ.R:=.le (.k 0) (.add (.neg (.v 16)) (.k 2))
private def qR145:FQ.R:=.le (.k 0) (.sub (.v 16) (.k 3))
private def qR146:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.k 9))
private def qR147:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 10))
private def qR148:FQ.R:=.lt (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 49922026 (.v 1))) (.mul 65455925 (.v 2))) (.mul 30137944 (.v 3))) (.mul 17252157 (.v 4))) (.mul 8740360 (.v 5))) (.mul 22102794 (.v 6))) (.mul 6493428 (.v 8))) (.mul 9592586 (.v 10))) (.mul 9649489 (.v 11))) (.mul 9649489 (.v 12))) (.mul 11859514 (.v 14))) (.k 0)
private def qR149:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 3)) (.v 6)) (.k 4))
private def qR150:FQ.R:=.lt (.sub (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 51768206 (.v 1))) (.mul 64728014 (.v 2))) (.mul 29585629 (.v 3))) (.mul 17102110 (.v 4))) (.mul 7497531 (.v 5))) (.mul 21547848 (.v 6))) (.mul 6517487 (.v 8))) (.mul 10079672 (.v 10))) (.mul 10099577 (.v 11))) (.mul 10099577 (.v 12))) (.mul 10653042 (.v 14))) (.k 0)
private def qR151:FQ.R:=.le (.k 0) (.sub (.neg (.v 14)) (.k 1))
private def qR152:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 4) (.v 6)) (.v 7)) (.mul 2 (.v 19)))
private def qR153:FQ.R:=.le (.k 0) (.neg (.v 19))
private def qR154:FQ.R:=.le (.k 0) (.sub (.sub (.v 7) (.v 12)) (.mul 2 (.v 14)))
private def qR155:FQ.R:=.le (.k 0) (.v 14)
private def qR156:FQ.R:=.lt (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 100000000 (.v 0)) (.mul 67076932 (.v 1))) (.mul 65015083 (.v 2))) (.mul 27532732 (.v 3))) (.mul 16636448 (.v 4))) (.mul 5830820 (.v 5))) (.mul 22467268 (.v 6))) (.mul 7146023 (.v 8))) (.mul 100000000 (.v 9))) (.mul 8536639 (.v 10))) (.mul 38338361 (.v 12))) (.mul 23323278 (.v 14))) (.k 0)
private def qR157:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 4)) (.v 11)) (.mul 4 (.v 18)))
private def qR158:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 11)) (.mul 4 (.v 18)))
private def qR159:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 4)) (.v 6)) (.v 7)) (.mul 2 (.v 19)))
private def qR160:FQ.R:=.le (.k 0) (.sub (.v 19) (.k 1))
private def qR161:FQ.R:=.le (.k 0) (.sub (.neg (.v 19)) (.k 1))
private def qR162:FQ.R:=.le (.k 0) (.v 19)
private def qR163:FQ.R:=.le (.k 0) (.v 6)
private def qR164:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.v 6)) (.k 1))
private theorem ok0:FQ.allOk 21 [
 ⟨[qR0,qR1,qR2,qR3],[1,1,1,64]⟩,
 ⟨[qR4,qR5,qR6,qR7,qR8,qR9,qR10,qR11,qR12,qR13,qR14,qR15,qR16,qR17],[7050093,28907464,4719658,9016886,12944959,10590105,6800069,10590105,10492696,9897803,21998649,435204416,13776892,1]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR19,qR20,qR0,qR21,qR22,qR10,qR23,qR15,qR24,qR25,qR26,qR17],[24075927,41009884,23222878,42694962,13658606,6829303,194818,28009513,24170772,13600138,21180210,870408832,28465242,386732352,19795606,2]⟩,
 ⟨[qR4,qR5,qR6,qR8,qR0,qR21,qR10,qR23,qR13,qR14,qR15,qR24,qR27,qR17],[8623312,27334245,1573220,14518178,97409,10590105,6800069,10590105,18914689,15705773,435204416,7403318,9016886,1]⟩,
 ⟨[qR4,qR5,qR8,qR19,qR20,qR21,qR28,qR10,qR11,qR12,qR29,qR13,qR14,qR15,qR30,qR17],[4921653,34737563,7114860,3186787,6888446,6888446,16379856,6800069,10590105,10492696,22209955,9897803,45319045,435204416,262077696,1]⟩,
 ⟨[qR31,qR14],[1,1]⟩,
 ⟨[qR0,qR1,qR2,qR3],[1,1,1,64]⟩,
 ⟨[qR4,qR5,qR8,qR20,qR21,qR10,qR11,qR12,qR32,qR33,qR26,qR34,qR35,qR15,qR17],[44485897,53095270,30609576,10590105,13776892,13600138,21180210,20985392,25118666,3186787,19795606,37829378,15075948,870408832,2]⟩,
 ⟨[qR7,qR36,qR37,qR38,qR39,qR40],[1,1,1,1,2,2]⟩,
 ⟨[qR5,qR18,qR36,qR41,qR8,qR20,qR1,qR21,qR22,qR37,qR42,qR23,qR43,qR39,qR25,qR44,qR17],[20504942,11611439,33973730,19154274,21347481,15452615,6800069,6888446,12085386,24075927,6829303,10590105,6897478,48151854,193366176,13658606,1]⟩,
 ⟨[qR5,qR36,qR41,qR8,qR20,qR1,qR21,qR28,qR37,qR38,qR23,qR45,qR29,qR14,qR39,qR30,qR17],[37680462,16798210,1978754,4171961,5174573,6800069,6888446,22265654,6900407,3448739,3692627,6897478,44629082,57090641,13800814,356250464,1]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR46,qR23,qR43,qR25,qR47,qR48,qR17],[17246624,34180581,50540090,40283515,27891227,49524265,13600138,13776892,37829378,20487909,20487909,41668119,34282865,605270048,40975818,40975818,2]⟩]=true:=by decide +kernel
private theorem ok1:FQ.allOk 21 [
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR19,qR1,qR21,qR22,qR49,qR23,qR43,qR25,qR50,qR17],[15452615,20504942,11611439,3068500,3701659,21347481,6829303,6800069,6888446,12085386,6829303,10590105,6897478,193366176,13658606,1]⟩,
 ⟨[qR4,qR5,qR18,qR41,qR8,qR1,qR21,qR22,qR37,qR46,qR23,qR43,qR25,qR26,qR51,qR48,qR17],[17246624,34180581,50540090,27891227,49524265,13600138,13776892,37829378,20487909,20487909,41668119,34282865,605270048,40283515,40975818,40975818,2]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR19,qR1,qR21,qR22,qR49,qR53,qR23,qR43,qR25,qR54,qR50,qR17],[53761163,65216485,20027681,9302795,60340784,27891227,20400207,20665338,28852840,38996204,11104977,20665338,9587457,461645440,22209954,77992408,3]⟩,
 ⟨[qR5,qR6,qR8,qR9,qR1,qR22,qR2,qR53,qR55,qR14,qR25,qR26,qR56,qR16,qR57,qR17],[37924350,41668119,3928073,10590105,10492696,18914689,3692627,10590105,1966793,56099400,302635024,11864596,21180210,13776892,236328128,1]⟩,
 ⟨[qR4,qR5,qR6,qR41,qR8,qR58,qR22,qR10,qR23,qR14,qR25,qR26,qR16,qR59,qR17],[8623312,27334245,20487909,10590105,14518178,97409,18914689,6897478,10590105,15705773,302635024,9897803,13776892,441438592,1]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR19,qR20,qR1,qR21,qR22,qR23,qR43,qR25,qR26,qR24,qR17],[24075927,41009884,23222878,42694962,13658606,6829303,13600138,28009513,24170772,21180210,13794956,386732352,19795606,28465242,2]⟩,
 ⟨[qR4,qR5,qR6,qR19,qR1,qR49,qR2,qR53,qR14,qR60,qR54,qR27,qR16,qR57,qR35,qR17],[27538001,41852423,30609576,18914689,10492696,29504794,3692627,10590105,73778485,59009588,21180210,19606991,13776892,236328128,22842762,1]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR1,qR22,qR49,qR2,qR53,qR60,qR25,qR54,qR27,qR16,qR57,qR61,qR17],[17246624,34180581,50540090,49524265,20985392,37829378,21180210,7385254,21180210,42360420,605270048,42360420,1384604,27553784,472656256,41668119,2]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR19,qR58,qR22,qR49,qR10,qR23,qR60,qR25,qR16,qR59,qR17],[15452615,20504942,11611439,3068500,10590105,21347481,6829303,97409,12085386,6829303,6897478,10590105,13658606,193366176,13776892,441438592,1]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR8,qR19,qR1,qR21,qR22,qR46,qR23,qR43,qR25,qR24,qR51,qR17],[63604469,95695407,85374407,49489015,113566708,20487909,34000345,73438434,74085536,20487909,73438434,54975299,1185368576,77992408,40975818,5]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR19,qR1,qR21,qR22,qR49,qR53,qR23,qR60,qR25,qR27,qR56,qR62,qR17],[60152801,68412304,7244405,57144965,34282865,20400207,11077881,22461202,54975299,20692434,11077881,109950598,359379232,25281890,41384868,19174914,3]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR8,qR19,qR20,qR1,qR21,qR22,qR23,qR43,qR25,qR63,qR17],[24075927,41009884,23222878,19795606,42694962,13658606,6829303,13600138,28009513,24170772,21180210,13794956,386732352,28465242,2]⟩]=true:=by decide +kernel
private theorem ok2:FQ.allOk 21 [
 ⟨[qR4,qR5,qR36,qR8,qR20,qR1,qR21,qR28,qR38,qR23,qR43,qR45,qR29,qR14,qR30,qR17],[14764959,104212689,29693409,21344580,3701659,20400207,20665338,49139568,7403318,16963679,5885798,14806636,113286953,135957135,786233088,3]⟩,
 ⟨[qR4,qR5,qR36,qR8,qR1,qR21,qR22,qR23,qR43,qR31,qR64,qR65,qR25,qR17],[15452615,20504942,9897803,21347481,6800069,6888446,12085386,10590105,6897478,11611439,3701659,6829303,193366176,1]⟩,
 ⟨[qR4,qR5,qR36,qR8,qR20,qR1,qR21,qR28,qR38,qR23,qR45,qR29,qR32,qR33,qR30,qR17],[6900407,75360924,19795606,8343922,3448739,13600138,13776892,44531308,6897478,7385254,13794956,89258164,114181282,2942899,712500928,2]⟩,
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR39,qR68,qR17],[119188476,131150479,65216485,41852423,6800069,6888446,53095270,95695407,106285512,140517235,25557269,10590105,72104931,849524320,191390814,201980919,1]⟩,
 ⟨[qR5,qR36,qR8,qR9,qR20,qR1,qR21,qR22,qR37,qR42,qR55,qR45,qR66,qR67,qR39,qR69,qR17],[140517235,89480132,110597303,97719759,30252795,40800414,41330676,37537150,29811616,64873103,281698,63540630,11077881,600594400,59623232,193286836,6]⟩,
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR70,qR48,qR17],[119188476,131150479,65216485,41852423,6800069,6888446,53095270,95695407,106285512,140517235,25557269,10590105,72104931,849524320,201980919,191390814,1]⟩,
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR71,qR72,qR17],[119188476,131150479,65216485,41852423,6800069,6888446,53095270,95695407,106285512,140517235,25557269,10590105,72104931,849524320,201980919,191390814,1]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR49,qR38,qR43,qR45,qR66,qR67,qR73,qR17],[148389148,201980919,128388394,46027505,46222093,216543311,68000690,68884460,126990862,52950525,52950525,193286836,105901050,115106553,2031853792,105901050,10]⟩,
 ⟨[qR46,qR45,qR74,qR75],[1,1,1,2]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR1,qR21,qR22,qR49,qR42,qR53,qR43,qR66,qR67,qR50,qR74,qR76,qR17],[53761163,65216485,20027681,9302795,60340784,20400207,20665338,28852840,38996204,7225889,31770315,30252795,20665338,461645440,77992408,14451778,63540630,3]⟩,
 ⟨[qR77,qR18,qR78,qR41,qR8,qR22,qR43,qR79,qR66,qR80],[2,9,1,1,2,4,2,5,1,64]⟩,
 ⟨[qR4,qR5,qR8,qR1,qR28,qR49,qR2,qR42,qR55,qR45,qR60,qR81,qR16,qR57,qR82,qR83,qR17],[61240308,30071464,11780959,10492696,7047658,36552452,3692627,25962347,26654649,10590105,73104904,62514799,13776892,236328128,18109461,112762528,1]⟩]=true:=by decide +kernel
private theorem ok3:FQ.allOk 21 [
 ⟨[qR77,qR18,qR8,qR1,qR84,qR22,qR49,qR2,qR42,qR55,qR85,qR67,qR60,qR81,qR16,qR57,qR86],[1,7,1,10,5,2,3,10,3,3,5,32,6,6,10,640,8]⟩,
 ⟨[qR77,qR18,qR78,qR41,qR8,qR58,qR22,qR10,qR79,qR66,qR67,qR59],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[qR18,qR20,qR21,qR37,qR55,qR24,qR26,qR48],[1,1,1,2,1,2,3,4]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR1,qR21,qR22,qR49,qR42,qR43,qR45,qR66,qR67,qR81,qR50,qR17],[53761163,65216485,20027681,9302795,60340784,20400207,20665338,28852840,38996204,7225889,30252795,31770315,20665338,461645440,46222093,77992408,3]⟩,
 ⟨[qR77,qR18,qR78,qR8,qR21,qR22,qR43,qR79,qR66,qR24,qR80],[2,9,1,2,1,4,2,5,1,2,64]⟩,
 ⟨[qR4,qR5,qR1,qR28,qR49,qR2,qR42,qR45,qR60,qR81,qR27,qR62,qR14,qR57,qR87,qR83,qR17],[58147577,41852423,10492696,30609576,60114370,3692627,49524265,10590105,120228740,109638635,50216567,13776892,73778485,236328128,53452338,489753216,1]⟩,
 ⟨[qR18,qR36,qR8,qR1,qR84,qR22,qR49,qR2,qR55,qR45,qR85,qR67,qR60,qR81,qR62,qR57,qR88,qR17],[119188476,24864967,41852423,78853858,34180581,53095270,10590105,72053789,25557269,10590105,34180581,849524320,21180210,10590105,82138054,4611442496,106285512,1]⟩,
 ⟨[qR77,qR18,qR78,qR8,qR58,qR21,qR22,qR10,qR79,qR66,qR67,qR24,qR59],[2,9,1,2,2,1,4,2,5,1,64,2,128]⟩,
 ⟨[qR21,qR24,qR33],[1,2,1]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR8,qR20,qR1,qR21,qR22,qR38,qR43,qR45,qR66,qR67,qR63,qR17],[243827771,403961838,256776788,197956060,433086622,52950525,136001380,283163631,253981724,105901050,386573672,211802100,230213106,4063707584,290789422,20]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR1,qR21,qR28,qR37,qR38,qR43,qR45,qR66,qR89,qR90,qR91,qR48,qR17],[41852423,169777858,2193207,77353447,6800069,6888446,30609576,67455644,78045749,10084265,10590105,6888446,60340784,489753216,145501393,134911288,1]⟩,
 ⟨[qR5,qR52,qR1,qR21,qR28,qR2,qR38,qR46,qR55,qR45,qR66,qR89,qR92,qR90,qR57,qR14,qR93,qR17],[125557269,31182614,125058700,20665338,91828728,104658493,31770315,31770315,6579621,63540630,20665338,12383242,33727822,1469259648,6698143552,165222866,63540630,3]⟩]=true:=by decide +kernel
private theorem ok4:FQ.allOk 21 [
 ⟨[qR5,qR52,qR1,qR21,qR28,qR49,qR2,qR38,qR53,qR55,qR66,qR92,qR90,qR57,qR14,qR91,qR50,qR94,qR17],[209262115,84993002,224942156,34442230,153047880,24766484,190941811,28184041,52950525,10966035,34442230,60340784,2448766080,12220275904,357926390,56368082,49532968,105901050,5]⟩,
 ⟨[qR5,qR52,qR20,qR1,qR21,qR28,qR2,qR42,qR55,qR45,qR85,qR92,qR90,qR57,qR14,qR95,qR17],[41852423,2138710,24766484,74708212,6888446,30609576,67908143,38942863,2193207,10590105,17878038,7114860,489753216,4346121152,71585278,88475831,1]⟩,
 ⟨[qR4,qR5,qR36,qR20,qR1,qR21,qR28,qR2,qR38,qR45,qR85,qR89,qR90,qR57,qR31,qR33,qR17],[232913987,502229076,118773636,31770315,542595220,82661352,367314912,460994392,63540630,127081260,208341434,433086622,5877038592,29503641088,847004668,259232471,12]⟩,
 ⟨[qR5,qR18,qR36,qR8,qR9,qR20,qR1,qR21,qR37,qR10,qR38,qR45,qR66,qR89,qR59,qR39,qR17],[159285810,178625726,152412167,91828728,78669486,23063089,26421002,41330676,93025349,14379412,31770315,63540630,18267587,63495431,920282368,186050698,6]⟩,
 ⟨[qR4,qR5,qR36,qR41,qR8,qR1,qR21,qR10,qR38,qR45,qR66,qR89,qR92,qR59,qR96,qR17],[325868674,955714860,135334762,146148242,550972368,31444752,247984056,213357732,381243780,381243780,394132298,113033997,110493073,13654894848,381243780,36]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR20,qR21,qR22,qR49,qR10,qR42,qR45,qR66,qR59,qR60,qR97,qR98,qR17],[52119065,66858583,13459289,7660697,58698686,4926294,20665338,25568644,37354106,20400207,15436379,31770315,15739044,1305613248,74708212,62643073,409098304,3]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR1,qR21,qR28,qR49,qR38,qR45,qR66,qR89,qR92,qR60,qR99,qR17],[48851471,109785393,7658912,1757528,57624299,27200276,27553784,7189706,21180210,21180210,42360420,27553784,18068914,10084265,42360420,115035296,4]⟩,
 ⟨[qR0,qR1,qR2,qR3],[1,1,1,64]⟩,
 ⟨[qR9,qR37,qR100,qR39],[1,1,1,2]⟩,
 ⟨[qR4,qR5,qR7,qR52,qR8,qR22,qR49,qR10,qR11,qR12,qR14,qR25,qR15,qR16,qR60,qR101],[32928145,111604304,48474565,74248893,51822517,6906065,54918147,20359437,54918147,54710697,58216841,110497040,1303003968,73053744,109836294,3]⟩,
 ⟨[qR5,qR6,qR0,qR21,qR37,qR10,qR38,qR46,qR23,qR13,qR14,qR15,qR24,qR102,qR48,qR40,qR103,qR101],[54475607,32246323,24972942,43209841,69229617,6786479,44325825,24903792,43209841,62786035,88502303,434334656,62068434,49807584,138459234,88651650,49507965,1]⟩,
 ⟨[qR18,qR8,qR0,qR21,qR22,qR37,qR10,qR38,qR46,qR23,qR100,qR25,qR15,qR24,qR102,qR48,qR40,qR104,qR101],[129400125,54475607,93367405,111604304,76704891,151542936,6786479,58244681,93298255,111604304,145099354,1227278256,434334656,198857360,186596510,303085872,116489362,81672533,1]⟩]=true:=by decide +kernel
private theorem ok5:FQ.allOk 21 [
 ⟨[qR5,qR78,qR52,qR8,qR20,qR21,qR22,qR10,qR42,qR11,qR12,qR14,qR25,qR15,qR24,qR44,qR101],[111604304,18768211,19330746,51822517,51696356,51696356,6906065,20359437,48474565,54918147,54710697,39448630,110497040,1303003968,30338968,96949130,3]⟩,
 ⟨[qR4,qR5,qR52,qR8,qR19,qR21,qR22,qR49,qR10,qR11,qR23,qR12,qR14,qR25,qR15,qR50,qR101],[8576897,99428680,61845338,63998141,24123317,36526872,31257313,42514592,20359437,18391275,36526872,18183825,9514345,500117008,1303003968,85029184,3]⟩,
 ⟨[qR5,qR78,qR7,qR52,qR8,qR19,qR20,qR21,qR22,qR10,qR53,qR12,qR14,qR25,qR15,qR105,qR101],[111604304,3598727,30338968,19330746,51822517,18135597,36526872,36526872,6906065,20359437,54918147,54710697,54618114,110497040,1303003968,109836294,3]⟩,
 ⟨[qR5,qR78,qR52,qR8,qR19,qR20,qR1,qR21,qR28,qR11,qR12,qR29,qR14,qR30,qR101],[47314424,11312565,6443582,7161183,6045199,12175624,6786479,12175624,17923957,18306049,11450420,30338968,48545006,286783312,1]⟩,
 ⟨[qR31,qR14],[1,1]⟩,
 ⟨[qR0,qR1,qR2,qR3],[1,1,1,64]⟩,
 ⟨[qR4,qR5,qR52,qR8,qR20,qR21,qR10,qR11,qR12,qR32,qR33,qR34,qR35,qR15,qR101],[8250091,76704891,12887164,32246323,18306049,24351248,13572958,36612098,36473798,48019314,6045199,36920420,6906065,868669312,2]⟩,
 ⟨[qR41,qR37,qR38,qR46,qR23,qR43,qR29,qR51,qR48,qR103,qR40,qR26],[1,2,1,1,1,1,1,2,4,1,2,2]⟩,
 ⟨[qR36,qR9,qR37,qR103,qR39],[1,1,1,1,2]⟩,
 ⟨[qR36,qR41,qR37,qR38,qR46,qR23,qR43,qR29,qR48,qR103,qR40,qR47],[2,1,2,1,1,1,1,1,4,1,2,2]⟩,
 ⟨[qR4,qR5,qR8,qR19,qR1,qR22,qR49,qR2,qR53,qR14,qR25,qR27,qR60,qR54,qR16,qR57,qR101],[32928145,111604304,51822517,48474565,54710697,6906065,103392712,34351260,54918147,58216841,110497040,122723458,206785424,109836294,73053744,2198480640,3]⟩,
 ⟨[qR36,qR41,qR58,qR37,qR10,qR38,qR46,qR23,qR29,qR51,qR48,qR103,qR40,qR59],[2,1,1,2,1,1,1,1,1,2,4,1,2,64]⟩]=true:=by decide +kernel
private theorem ok6:FQ.allOk 21 [
 ⟨[qR36,qR21,qR37,qR38,qR46,qR23,qR43,qR29,qR51,qR48,qR103,qR40,qR24],[2,1,2,1,1,1,1,1,2,4,1,2,2]⟩,
 ⟨[qR5,qR18,qR41,qR8,qR9,qR1,qR21,qR22,qR37,qR46,qR23,qR43,qR25,qR48,qR103,qR47,qR101],[58244681,25821526,24123317,50706533,1024697,13572958,24351248,36920420,12887164,11862467,48474565,25573725,590726720,25774328,11388977,23724934,2]⟩,
 ⟨[qR5,qR18,qR52,qR41,qR8,qR1,qR22,qR37,qR46,qR23,qR43,qR51,qR48,qR103,qR16,qR106,qR101],[58244681,25821526,1024697,48474565,50706533,13572958,36920420,11862467,11862467,48474565,25573725,23724934,23724934,10364280,48702496,590726720,2]⟩,
 ⟨[qR4,qR5,qR52,qR41,qR1,qR28,qR42,qR46,qR23,qR43,qR14,qR51,qR44,qR16,qR107,qR108,qR101],[45524393,54475607,6443582,69012582,6786479,32246323,50706533,50706533,69012582,57562162,88502303,101413066,101413066,24351248,120835099,515941168,1]⟩,
 ⟨[qR5,qR18,qR8,qR9,qR1,qR22,qR37,qR2,qR53,qR25,qR48,qR103,qR54,qR16,qR57,qR109,qR101],[58244681,25821526,50706533,49499262,36473798,36920420,12887164,22900840,36612098,590726720,25774328,59863542,73224196,48702496,1465653760,48474565,2]⟩,
 ⟨[qR5,qR18,qR41,qR8,qR9,qR58,qR22,qR37,qR10,qR46,qR23,qR25,qR51,qR48,qR103,qR16,qR59,qR101],[58244681,25821526,48474565,50706533,1024697,12000767,36920420,12887164,25573725,11862467,48474565,590726720,23724934,25774328,11388977,48702496,1636718400,2]⟩,
 ⟨[qR5,qR18,qR8,qR20,qR1,qR21,qR22,qR37,qR46,qR23,qR43,qR25,qR51,qR48,qR103,qR24,qR101],[116489362,51643052,101413066,1024697,27145916,97973827,73840840,25774328,23724934,96949130,51147450,1181453440,47449868,51548656,21753257,98542662,4]⟩,
 ⟨[qR77,qR18,qR78,qR36,qR41,qR8,qR22,qR37,qR38,qR46,qR23,qR43,qR25,qR51,qR39,qR110],[1,7,3,5,3,1,2,5,2,3,3,3,32,6,10,4]⟩,
 ⟨[qR5,qR18,qR41,qR8,qR9,qR1,qR21,qR22,qR42,qR23,qR43,qR55,qR25,qR104,qR111,qR101],[93298255,34338101,18391275,70128566,11862467,20359437,36526872,43518163,11862467,54918147,20566887,19330746,696290608,3784326,23724934,3]⟩,
 ⟨[qR77,qR18,qR78,qR36,qR41,qR8,qR22,qR37,qR38,qR46,qR23,qR43,qR25,qR48,qR47,qR40],[1,7,3,5,3,1,2,5,2,3,3,3,32,10,6,4]⟩,
 ⟨[qR5,qR18,qR41,qR8,qR1,qR21,qR22,qR49,qR42,qR23,qR43,qR55,qR25,qR104,qR60,qR44,qR101],[93298255,46200568,18391275,70128566,20359437,36526872,43518163,11862467,11862467,54918147,20566887,31193213,696290608,27509260,23724934,23724934,3]⟩,
 ⟨[qR5,qR18,qR8,qR19,qR1,qR21,qR22,qR49,qR53,qR23,qR43,qR55,qR25,qR104,qR60,qR54,qR101],[99428680,52330993,63998141,24123317,20359437,36526872,31257313,42514592,18391275,36526872,2175612,61845338,500117008,70422235,85029184,36782550,3]⟩]=true:=by decide +kernel
private theorem ok7:FQ.allOk 21 [
 ⟨[qR5,qR18,qR52,qR41,qR8,qR1,qR21,qR22,qR37,qR46,qR23,qR43,qR25,qR112,qR72,qR103,qR101],[58244681,25821526,1024697,24123317,50706533,13572958,24351248,36920420,11862467,11862467,48474565,25573725,590726720,23724934,23724934,10364280,2]⟩,
 ⟨[qR5,qR18,qR41,qR8,qR19,qR1,qR21,qR22,qR49,qR23,qR43,qR55,qR25,qR50,qR104,qR101],[93298255,46200568,18391275,70128566,11862467,20359437,36526872,43518163,11862467,54918147,20566887,31193213,696290608,23724934,27509260,3]⟩,
 ⟨[qR5,qR18,qR52,qR41,qR8,qR19,qR1,qR21,qR22,qR46,qR23,qR43,qR55,qR25,qR113,qR101],[151542936,54877114,18169677,42514592,120835099,11862467,33932395,60878120,80438583,11862467,103392712,46140612,14048233,1287017328,23724934,5]⟩,
 ⟨[qR4,qR5,qR52,qR8,qR19,qR1,qR21,qR22,qR49,qR53,qR23,qR43,qR14,qR25,qR73,qR114,qR101],[8576897,99428680,61845338,63998141,24123317,20359437,36526872,31257313,42514592,18391275,36526872,2175612,9514345,500117008,85029184,36782550,3]⟩,
 ⟨[qR5,qR6,qR52,qR41,qR8,qR1,qR22,qR23,qR43,qR55,qR14,qR16,qR106,qR101],[35053574,11862467,1261442,18306049,19422033,6786479,18460210,18306049,6855629,5182140,5632031,24351248,295363360,1]⟩,
 ⟨[qR4,qR5,qR52,qR19,qR1,qR28,qR49,qR2,qR53,qR14,qR50,qR115,qR16,qR57,qR107,qR108,qR101],[45524393,54475607,75456164,50706533,18236899,32246323,69012582,11450420,18306049,88502303,138025164,36612098,24351248,732826880,51822517,515941168,1]⟩,
 ⟨[qR5,qR18,qR52,qR8,qR1,qR22,qR49,qR2,qR53,qR55,qR25,qR50,qR115,qR16,qR57,qR109,qR101],[58244681,36185806,39134982,50706533,36473798,36920420,36612098,22900840,36612098,10364280,590726720,73224196,73224196,48702496,1465653760,48474565,2]⟩,
 ⟨[qR5,qR18,qR52,qR41,qR8,qR19,qR58,qR22,qR10,qR46,qR23,qR55,qR25,qR51,qR16,qR59,qR101],[151542936,54877114,18169677,103392712,120835099,11862467,12208217,80438583,46140612,11862467,103392712,14048233,1287017328,23724934,121756240,2952999168,5]⟩,
 ⟨[qR5,qR18,qR52,qR8,qR19,qR1,qR21,qR22,qR49,qR23,qR43,qR55,qR25,qR50,qR24,qR101],[93298255,18691308,27509260,70128566,11862467,20359437,54918147,43518163,11862467,54918147,20566887,3683953,696290608,23724934,36782550,3]⟩,
 ⟨[qR5,qR78,qR7,qR8,qR9,qR1,qR22,qR2,qR53,qR55,qR14,qR25,qR56,qR16,qR57,qR101],[111604304,2659256,48474565,51822517,54918147,54710697,6906065,34351260,54918147,19330746,36226839,110497040,109836294,73053744,2198480640,3]⟩,
 ⟨[qR4,qR5,qR18,qR7,qR41,qR8,qR58,qR22,qR10,qR23,qR55,qR25,qR16,qR59,qR101],[15646793,93298255,34338101,11862467,54918147,70128566,207450,43518163,20566887,54918147,19330746,696290608,73053744,1316280768,3]⟩,
 ⟨[qR5,qR18,qR8,qR19,qR20,qR1,qR21,qR22,qR37,qR23,qR43,qR25,qR24,qR48,qR103,qR101],[186596510,30014710,140257132,23724934,31193213,40718874,141029507,87036326,38661492,109836294,41133774,1392581216,135951526,77322984,38561119,6]⟩]=true:=by decide +kernel
private theorem ok8:FQ.allOk 21 [
 ⟨[qR5,qR18,qR7,qR8,qR1,qR21,qR22,qR23,qR43,qR55,qR25,qR24,qR104,qR101],[93298255,34338101,11862467,70128566,20359437,54918147,43518163,54918147,20566887,19330746,696290608,36782550,15646793,3]⟩,
 ⟨[qR4,qR5,qR52,qR8,qR19,qR1,qR21,qR22,qR49,qR53,qR23,qR43,qR14,qR25,qR56,qR50,qR101],[8576897,99428680,61845338,63998141,24123317,20359437,36526872,31257313,42514592,18391275,36526872,2175612,9514345,500117008,36782550,85029184,3]⟩,
 ⟨[qR5,qR78,qR8,qR20,qR1,qR21,qR28,qR2,qR38,qR23,qR55,qR45,qR29,qR14,qR30,qR57,qR101],[47314424,4868983,7161183,2043475,8104750,12175624,17923957,1318271,4086950,10132149,6443582,8173900,40471117,48545006,286783312,84369344,1]⟩,
 ⟨[qR5,qR78,qR41,qR8,qR9,qR1,qR21,qR10,qR38,qR23,qR55,qR45,qR29,qR14,qR59,qR101],[230114673,5626834,23587064,96738969,6597743,12780586,73053744,27938288,6597743,96640808,38661492,13195486,117359003,99769616,1788050432,6]⟩,
 ⟨[qR4,qR5,qR8,qR1,qR21,qR22,qR23,qR43,qR55,qR31,qR64,qR65,qR25,qR101],[15646793,93298255,70128566,20359437,36526872,43518163,54918147,20566887,19330746,34338101,18391275,11862467,696290608,3]⟩,
 ⟨[qR78,qR36,qR20,qR37,qR31,qR64,qR39],[1,2,1,2,1,1,4]⟩,
 ⟨[qR4,qR5,qR1,qR21,qR28,qR49,qR2,qR38,qR23,qR55,qR45,qR29,qR32,qR33,qR30,qR57,qR60,qR101],[1261442,54475607,12878872,12175624,32246323,6474011,6092393,6474011,5358027,12917593,12948022,57180544,75584710,6817597,515941168,389913152,12948022,1]⟩,
 ⟨[qR5,qR78,qR8,qR20,qR1,qR21,qR10,qR38,qR23,qR55,qR45,qR29,qR32,qR64,qR59,qR101],[460229346,4655925,193477938,6597743,25561172,146107488,55876576,13195486,193281616,77322984,26390972,234718006,206136975,53771871,3576100864,12]⟩,
 ⟨[qR77,qR18,qR36,qR41,qR8,qR22,qR37,qR38,qR43,qR66,qR67,qR103,qR70,qR48],[1,4,5,3,1,2,5,5,6,3,32,3,10,10]⟩,
 ⟨[qR5,qR18,qR52,qR41,qR8,qR1,qR21,qR22,qR38,qR43,qR45,qR66,qR67,qR103,qR71,qR101],[151542936,40828881,32217910,42514592,120835099,33932395,60878120,80438583,91530245,149533324,91530245,103392712,1287017328,14048233,91530245,5]⟩,
 ⟨[qR46,qR45,qR74,qR75],[1,1,1,2]⟩,
 ⟨[qR4,qR5,qR52,qR8,qR1,qR21,qR22,qR49,qR38,qR53,qR43,qR55,qR66,qR67,qR70,qR50,qR76,qR101],[18091242,99428680,52330993,63998141,20359437,36526872,31257313,42514592,12403555,54918147,38702484,9514345,36526872,500117008,24807110,85029184,109836294,3]⟩]=true:=by decide +kernel
private theorem ok9:FQ.allOk 21 [
 ⟨[qR77,qR18,qR41,qR8,qR22,qR43,qR79,qR66,qR103,qR80],[2,8,1,2,4,2,5,1,1,64]⟩,
 ⟨[qR4,qR5,qR52,qR41,qR1,qR28,qR38,qR43,qR45,qR66,qR68,qR16,qR14,qR82,qR83,qR101],[45524393,54475607,6443582,69012582,6786479,32246323,18306049,126574744,18306049,69012582,18306049,24351248,88502303,120835099,515941168,1]⟩,
 ⟨[qR77,qR18,qR8,qR1,qR84,qR22,qR2,qR85,qR67,qR103,qR16,qR57,qR86],[1,4,1,4,2,2,4,2,32,3,4,256,5]⟩,
 ⟨[qR77,qR18,qR41,qR8,qR58,qR22,qR10,qR79,qR66,qR67,qR103,qR59],[2,8,1,2,2,4,2,5,1,64,1,128]⟩,
 ⟨[qR4,qR5,qR8,qR1,qR22,qR38,qR43,qR55,qR45,qR66,qR67,qR68,qR16,qR31,qR64,qR101],[18169677,151542936,120835099,33932395,80438583,91530245,149533324,32217910,91530245,103392712,1287017328,91530245,121756240,73046791,103392712,5]⟩,
 ⟨[qR20,qR21,qR37,qR103,qR24,qR48,qR26],[1,1,2,1,2,4,2]⟩,
 ⟨[qR36,qR20,qR21,qR37,qR103,qR24,qR39],[2,1,1,2,1,2,4]⟩,
 ⟨[qR4,qR5,qR8,qR1,qR21,qR49,qR42,qR45,qR66,qR81,qR27,qR60,qR14,qR62,qR87,qR101],[26556140,76704891,32246323,13572958,11450420,62082098,25470000,36612098,11450420,87552098,74969262,124164196,48019314,25801656,18356485,2]⟩,
 ⟨[qR77,qR18,qR36,qR8,qR22,qR37,qR38,qR67,qR68,qR103,qR48,qR88],[1,4,2,1,2,2,2,32,4,3,4,3]⟩,
 ⟨[qR77,qR18,qR36,qR8,qR58,qR21,qR22,qR37,qR10,qR38,qR66,qR67,qR68,qR103,qR24,qR48,qR59],[1,4,5,1,6,3,2,5,6,5,3,32,10,3,6,10,384]⟩,
 ⟨[qR36,qR20,qR21,qR37,qR103,qR48,qR63],[2,1,1,2,1,4,2]⟩,
 ⟨[qR21,qR24,qR33],[1,2,1]⟩]=true:=by decide +kernel
private theorem ok10:FQ.allOk 21 [
 ⟨[qR4,qR5,qR52,qR8,qR1,qR21,qR22,qR49,qR38,qR43,qR55,qR45,qR66,qR67,qR81,qR50,qR101],[18091242,99428680,52330993,63998141,20359437,36526872,31257313,42514592,12403555,38702484,9514345,54918147,36526872,500117008,30111037,85029184,3]⟩,
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR68,qR39,qR101],[192826946,208526175,99428680,54475607,6786479,12175624,76704891,151542936,169848985,211758188,63426821,18306049,111604304,1227278256,321391921,303085872,1]⟩,
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR70,qR48,qR101],[192826946,208526175,99428680,54475607,6786479,12175624,76704891,151542936,169848985,211758188,63426821,18306049,111604304,1227278256,321391921,303085872,1]⟩,
 ⟨[qR5,qR18,qR41,qR8,qR1,qR21,qR22,qR49,qR38,qR43,qR55,qR45,qR66,qR67,qR104,qR50,qR101],[321391921,164399631,30111037,223364149,67864790,121756240,124265068,91530245,91530245,189230354,155966065,183060490,151867277,1988241088,164481697,183060490,10]⟩,
 ⟨[qR5,qR18,qR8,qR1,qR21,qR22,qR49,qR42,qR55,qR45,qR66,qR67,qR104,qR60,qR81,qR62,qR101],[105879094,58781407,57547727,20359437,17175630,18356485,74766662,19848515,94097408,54918147,17175630,293703760,115575133,149533324,94615177,38702484,3]⟩,
 ⟨[qR5,qR18,qR8,qR1,qR21,qR22,qR38,qR43,qR55,qR45,qR66,qR67,qR68,qR104,qR63,qR101],[151542936,73046791,120835099,33932395,103392712,80438583,91530245,149533324,32217910,91530245,103392712,1287017328,91530245,18169677,85029184,5]⟩,
 ⟨[qR4,qR5,qR36,qR8,qR9,qR20,qR1,qR21,qR2,qR42,qR55,qR45,qR85,qR69,qR57,qR101],[25394184,76704891,35132150,32246323,17923957,31257313,50285928,24351248,36712970,43826485,48019314,36612098,6906065,124265068,2349630080,2]⟩,
 ⟨[qR77,qR18,qR78,qR41,qR8,qR58,qR22,qR10,qR79,qR66,qR67,qR59],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[qR5,qR52,qR1,qR21,qR28,qR2,qR38,qR55,qR45,qR66,qR89,qR92,qR90,qR57,qR14,qR91,qR101],[163426821,35068826,123975601,36526872,96738969,103616164,54918147,55421244,54918147,36526872,14096113,35579662,1547823504,6631434496,153701213,54918147,3]⟩,
 ⟨[qR5,qR52,qR20,qR1,qR21,qR28,qR2,qR42,qR55,qR45,qR85,qR92,qR90,qR57,qR14,qR95,qR101],[54475607,2292200,28192226,78914835,12175624,32246323,72128356,38078403,18473748,18306049,16016602,7161183,515941168,4616214784,70028555,94462855,1]⟩,
 ⟨[qR4,qR5,qR20,qR1,qR21,qR28,qR2,qR38,qR55,qR45,qR85,qR89,qR90,qR57,qR31,qR33,qR101],[121969255,653707284,54918147,569126600,146107488,386955876,487688852,109836294,77322984,219672588,175141906,446728298,6191294016,31212086528,802208540,266331247,12]⟩,
 ⟨[qR5,qR52,qR8,qR9,qR20,qR21,qR10,qR116,qR38,qR55,qR45,qR66,qR89,qR92,qR59,qR117,qR101],[920458692,21459494,386955876,186987448,16342570,292214976,162875496,106370864,219672588,243401524,439345176,275872406,83207561,55107525,10424031744,3403867648,24]⟩]=true:=by decide +kernel
private theorem ok11:FQ.allOk 21 [
 ⟨[qR5,qR18,qR52,qR8,qR1,qR21,qR22,qR118,qR38,qR46,qR45,qR66,qR89,qR98,qR119,qR103,qR51,qR101],[36685776,25171613,6443582,17789831,6786479,12175624,3333339,12900828,18306049,18306049,36612098,12175624,10628648,53333424,412826496,683917,36612098,1]⟩,
 ⟨[qR5,qR8,qR9,qR20,qR1,qR21,qR22,qR118,qR53,qR55,qR66,qR89,qR98,qR119,qR103,qR56,qR101],[271864819,163940037,106473168,19987612,54291832,97404992,69909490,63231400,146448392,51548656,77417380,177405,1118551840,2023404800,38774459,292896784,8]⟩,
 ⟨[qR5,qR18,qR36,qR41,qR8,qR9,qR1,qR21,qR22,qR118,qR38,qR55,qR45,qR66,qR119,qR120,qR101],[321391921,91448179,18578793,30111037,223364149,91530245,67864790,121756240,124265068,189230354,91530245,83014613,183060490,151867277,6055371328,1988241088,10]⟩,
 ⟨[qR18,qR78,qR36,qR41,qR37,qR118,qR38,qR66,qR89,qR119,qR39,qR121],[5,1,3,1,3,2,3,1,1,64,6,6]⟩,
 ⟨[qR5,qR36,qR20,qR1,qR21,qR28,qR37,qR2,qR42,qR55,qR45,qR85,qR104,qR39,qR122,qR123,qR124,qR101],[54475607,89219904,63998141,121881933,12175624,32246323,7161183,115095454,102529050,88502303,18306049,51822517,70028555,14322366,515941168,7366109056,223364149,1]⟩,
 ⟨[qR5,qR18,qR36,qR41,qR8,qR9,qR58,qR21,qR22,qR10,qR38,qR55,qR45,qR66,qR98,qR125,qR101],[321391921,91448179,18578793,30111037,223364149,91530245,121365564,121756240,124265068,189230354,91530245,83014613,183060490,151867277,1988241088,12110742656,10]⟩,
 ⟨[qR5,qR18,qR8,qR1,qR21,qR22,qR49,qR118,qR38,qR55,qR45,qR66,qR89,qR98,qR119,qR104,qR60,qR101],[275180159,179697364,160624697,54291832,97404992,63278810,73224196,103206624,73224196,124772852,146448392,97404992,30111037,1012460960,3302611968,137607565,146448392,8]⟩,
 ⟨[qR5,qR52,qR8,qR9,qR20,qR1,qR21,qR28,qR38,qR55,qR45,qR66,qR89,qR92,qR99,qR101],[2511061144,137273546,975377704,376206492,104793538,434334656,779239936,113009264,585793568,583148660,1171587136,674446398,294871979,154016479,1808148224,64]⟩,
 ⟨[qR0,qR1,qR2,qR3],[1,1,1,64]⟩,
 ⟨[qR5,qR18,qR6,qR126,qR8,qR9,qR10,qR11,qR12,qR127,qR13,qR103,qR15,qR16,qR128],[51595785,119875796,25571100,2296204,4968949,10404842,7161387,10404842,10197310,1245188,24520084,40775882,458328768,20809684,1]⟩,
 ⟨[qR5,qR18,qR6,qR36,qR8,qR0,qR21,qR22,qR10,qR23,qR127,qR103,qR15,qR106,qR128],[38894739,170679980,36170112,24520084,17669995,207532,10404842,26816288,7161387,10404842,1245188,28074836,458328768,429060608,1]⟩,
 ⟨[qR20,qR21,qR37,qR103,qR24,qR26,qR48],[1,1,2,1,2,2,4]⟩]=true:=by decide +kernel
private theorem ok12:FQ.allOk 21 [
 ⟨[qR5,qR18,qR8,qR19,qR0,qR21,qR22,qR49,qR10,qR23,qR127,qR25,qR103,qR15,qR26,qR50,qR128],[26838035,218906796,29726699,12056704,207532,10404842,14759584,12056704,7161387,10404842,1245188,236153344,16018132,458328768,12463380,24113408,1]⟩,
 ⟨[qR5,qR18,qR8,qR0,qR21,qR28,qR10,qR23,qR127,qR13,qR103,qR15,qR108,qR27,qR128],[38894739,170679980,17669995,207532,10404842,9353824,7161387,10404842,1245188,36170112,28074836,458328768,149661184,11650028,1]⟩,
 ⟨[qR0,qR1,qR2,qR3],[1,1,1,64]⟩,
 ⟨[qR9,qR37,qR100,qR39],[1,1,1,2]⟩,
 ⟨[qR5,qR18,qR78,qR6,qR22,qR49,qR10,qR11,qR12,qR127,qR100,qR15,qR60,qR16,qR35,qR106,qR128],[56564734,113959594,13959594,71510102,26816288,10404842,7161387,10404842,10197310,1245188,14115242,458328768,20809684,20809684,7265153,429060608,1]⟩,
 ⟨[qR5,qR18,qR7,qR28,qR49,qR10,qR11,qR12,qR127,qR100,qR104,qR15,qR60,qR16,qR35,qR108,qR128],[56564734,100000000,71510102,44693814,10404842,7161387,10404842,10197310,1245188,14115242,57550508,458328768,20809684,20809684,78775255,715101024,1]⟩,
 ⟨[qR5,qR18,qR78,qR8,qR22,qR49,qR10,qR11,qR12,qR127,qR100,qR25,qR15,qR60,qR16,qR61,qR128],[20809683,256979798,13959594,35755051,26816288,10404842,7161387,10404842,10197310,1245188,14115242,429060608,458328768,20809684,20809684,28489898,1]⟩,
 ⟨[qR18,qR8,qR0,qR21,qR22,qR37,qR10,qR38,qR46,qR23,qR127,qR100,qR25,qR104,qR15,qR24,qR102,qR48,qR40,qR128],[326258936,56564734,80721637,90918947,68435654,122133471,7161387,41619366,80514105,90918947,1245188,146653555,1094970464,76959353,458328768,161028210,161028210,244266942,83238732,1]⟩,
 ⟨[qR5,qR18,qR78,qR8,qR20,qR21,qR49,qR10,qR42,qR11,qR12,qR127,qR129,qR100,qR15,qR60,qR44,qR128],[34217827,198809647,9422019,22346907,16272109,10404842,4676912,7161387,26816288,10404842,10197310,1245188,5867267,19843172,458328768,9353824,53632576,1]⟩,
 ⟨[qR5,qR18,qR78,qR52,qR8,qR19,qR22,qR49,qR10,qR11,qR12,qR127,qR25,qR15,qR50,qR130,qR128],[90918947,642345732,27244712,14634070,78775255,56979796,23469068,88194322,21484161,31214526,30591930,3735564,375505088,1374986304,176388644,62429052,3]⟩,
 ⟨[qR5,qR18,qR8,qR19,qR0,qR21,qR22,qR10,qR46,qR23,qR127,qR100,qR25,qR104,qR15,qR102,qR131,qR128],[122133471,1142760796,160690199,36170112,37207772,88194322,97911328,35806935,36170112,88194322,6225940,122600420,1566581248,18396352,2291643840,72340224,72340224,5]⟩,
 ⟨[qR5,qR18,qR78,qR6,qR0,qR21,qR22,qR10,qR23,qR127,qR100,qR15,qR35,qR106,qR128],[56564734,103554752,3554752,71510102,207532,10404842,26816288,7161387,10404842,1245188,24520084,458328768,17669995,429060608,1]⟩]=true:=by decide +kernel
private theorem ok13:FQ.allOk 21 [
 ⟨[qR5,qR18,qR7,qR19,qR20,qR21,qR28,qR10,qR53,qR12,qR127,qR100,qR104,qR15,qR105,qR35,qR108,qR128],[56564734,100000000,61105260,10404842,10404842,10404842,44693814,7161387,10404842,10197310,1245188,24520084,57550508,458328768,20809684,78775255,715101024,1]⟩,
 ⟨[qR5,qR18,qR78,qR8,qR20,qR21,qR22,qR37,qR10,qR53,qR12,qR127,qR100,qR25,qR15,qR105,qR61,qR48,qR128],[20809683,246574956,3554752,35755051,10404842,10404842,26816288,10404842,7161387,10404842,10197310,1245188,34924926,429060608,458328768,20809684,28489898,20809684,1]⟩,
 ⟨[qR5,qR18,qR78,qR8,qR19,qR20,qR21,qR22,qR49,qR10,qR53,qR12,qR127,qR100,qR25,qR15,qR105,qR50,qR128],[90918947,625765276,10664256,78775255,56979796,31214526,31214526,23469068,25765270,21484161,31214526,30591930,3735564,47794982,375505088,1374986304,62429052,51530540,3]⟩,
 ⟨[qR0,qR1,qR2,qR3],[1,1,1,64]⟩,
 ⟨[qR5,qR18,qR78,qR8,qR19,qR20,qR21,qR28,qR10,qR11,qR12,qR127,qR100,qR29,qR30,qR15,qR128],[38894739,174234732,3554752,17669995,10404842,10404842,10404842,9353824,7161387,10404842,10197310,1245188,24520084,25765270,149661184,458328768,1]⟩,
 ⟨[qR7,qR36,qR37,qR38,qR39,qR40],[1,1,1,1,2,2]⟩,
 ⟨[qR77,qR18,qR78,qR36,qR41,qR8,qR22,qR37,qR38,qR46,qR23,qR43,qR25,qR39,qR51,qR110],[1,7,3,5,3,1,2,5,2,3,3,3,32,10,6,4]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR46,qR23,qR43,qR132,qR25,qR39,qR47,qR128],[20809683,271095040,28074836,43850328,18085056,35755051,7161387,10404842,26816288,18085056,18085056,28489898,25453975,1245188,429060608,36170112,36170112,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR1,qR21,qR42,qR46,qR23,qR43,qR132,qR51,qR111,qR133,qR128],[34217827,190646176,1258548,25765272,26816288,22346907,7161387,10404842,26816288,26816288,37221130,34185207,1245188,53632576,53632576,48955664,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR20,qR1,qR21,qR22,qR37,qR2,qR53,qR132,qR25,qR39,qR54,qR57,qR134,qR128],[20809683,281499882,38479678,36170114,35755051,10404842,10197310,10404842,26816288,10404842,3035923,10404842,1245188,429060608,20809684,20809684,194299072,28489898,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR58,qR21,qR22,qR37,qR10,qR46,qR23,qR132,qR25,qR39,qR51,qR59,qR128],[20809683,271095040,28074836,43850328,18085056,35755051,18292588,10404842,26816288,18085056,25453975,18085056,28489898,1245188,429060608,36170112,36170112,1629054400,1]⟩,
 ⟨[qR5,qR18,qR78,qR6,qR36,qR8,qR20,qR1,qR21,qR22,qR37,qR2,qR53,qR132,qR39,qR56,qR57,qR106,qR128],[49299581,167540290,38479678,56979796,36170114,7265153,10404842,10197310,10404842,26816288,10404842,3035923,10404842,1245188,20809684,20809684,194299072,429060608,1]⟩]=true:=by decide +kernel
private theorem ok14:FQ.allOk 21 [
 ⟨[qR5,qR18,qR36,qR41,qR20,qR1,qR21,qR28,qR37,qR2,qR42,qR53,qR132,qR39,qR44,qR56,qR57,qR107,qR108,qR128],[56564734,100000000,30720860,33030424,43435266,10197310,10404842,44693814,4955588,3035923,71510102,10404842,1245188,9911176,143020204,20809684,194299072,78775255,715101024,1]⟩,
 ⟨[qR77,qR18,qR78,qR36,qR8,qR22,qR37,qR38,qR25,qR39,qR109,qR110],[1,7,3,2,1,2,2,2,32,4,3,4]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR20,qR1,qR21,qR22,qR2,qR42,qR53,qR132,qR25,qR56,qR57,qR111,qR128],[90918947,686442893,71341873,77295816,12882635,78775255,44097161,30591930,31214526,23469068,9107769,56979796,31214526,3735564,375505088,62429052,582897216,113959592,3]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR20,qR58,qR21,qR22,qR10,qR42,qR23,qR132,qR25,qR44,qR59,qR128],[26838035,240953280,22046484,25765272,6028352,29726699,6028352,207532,10404842,14759584,7368919,12056704,10404842,1245188,236153344,24113408,471610816,1]⟩,
 ⟨[qR77,qR18,qR78,qR36,qR41,qR8,qR22,qR37,qR38,qR46,qR23,qR43,qR25,qR47,qR48,qR40],[1,7,3,5,3,1,2,5,2,3,3,3,32,6,10,4]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR1,qR22,qR37,qR46,qR23,qR43,qR132,qR25,qR48,qR16,qR112,qR128],[20809683,271095040,28074836,43850328,28489898,35755051,7161387,26816288,18085056,18085056,28489898,25453975,1245188,429060608,36170112,20809684,36170112,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR1,qR42,qR46,qR23,qR43,qR132,qR47,qR44,qR16,qR133,qR128],[34217827,190646176,1258548,25765272,37221130,22346907,7161387,26816288,26816288,37221130,34185207,1245188,53632576,53632576,20809684,48955664,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR22,qR49,qR2,qR53,qR132,qR25,qR60,qR16,qR115,qR57,qR134,qR128],[20809683,271095040,28074836,15360430,35755051,10197310,26816288,10404842,3035923,10404842,1245188,429060608,20809684,20809684,20809684,194299072,28489898,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR58,qR22,qR37,qR10,qR46,qR23,qR132,qR25,qR47,qR48,qR16,qR59,qR128],[20809683,271095040,28074836,43850328,28489898,35755051,18292588,26816288,18085056,25453975,18085056,28489898,1245188,429060608,36170112,36170112,20809684,1629054400,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR21,qR22,qR37,qR46,qR23,qR43,qR132,qR25,qR47,qR48,qR24,qR128],[20809683,271095040,28074836,43850328,35755051,7161387,28489898,26816288,18085056,18085056,28489898,25453975,1245188,429060608,36170112,36170112,36170112,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR19,qR1,qR21,qR22,qR46,qR23,qR43,qR132,qR25,qR113,qR128],[122133471,1246964864,104204068,128826360,36170112,160690199,36170112,35806935,52024210,97911328,36170112,88194322,73014707,6225940,1566581248,72340224,5]⟩,
 ⟨[qR5,qR18,qR78,qR41,qR8,qR19,qR1,qR49,qR23,qR43,qR132,qR55,qR50,qR16,qR133,qR128],[34217827,190646176,207532,10404842,22346907,26816288,7161387,26816288,10404842,7368919,1245188,1051016,53632576,20809684,22139376,1]⟩]=true:=by decide +kernel
private theorem ok15:FQ.allOk 21 [
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR22,qR49,qR2,qR53,qR132,qR25,qR50,qR114,qR16,qR57,qR134,qR128],[20809683,271095040,28074836,15360430,35755051,10197310,26816288,10404842,3035923,10404842,1245188,429060608,20809684,20809684,20809684,194299072,28489898,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR19,qR58,qR22,qR10,qR46,qR23,qR132,qR25,qR47,qR16,qR59,qR128],[122133471,1246964864,104204068,128826360,88194322,160690199,36170112,37207772,97911328,73014707,36170112,88194322,6225940,1566581248,72340224,104048420,4672941248,5]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR19,qR1,qR21,qR22,qR46,qR23,qR43,qR132,qR25,qR24,qR112,qR128],[122133471,1246964864,104204068,128826360,160690199,36170112,35806935,88194322,97911328,36170112,88194322,73014707,6225940,1566581248,72340224,72340224,5]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR19,qR1,qR21,qR46,qR23,qR43,qR132,qR47,qR24,qR133,qR128],[34217827,190646176,1258548,25765272,22346907,26816288,7161387,37221130,26816288,37221130,34185207,1245188,53632576,53632576,48955664,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR22,qR49,qR2,qR53,qR132,qR25,qR50,qR115,qR62,qR57,qR134,qR128],[20809683,271095040,28074836,15360430,35755051,10197310,26816288,10404842,3035923,10404842,1245188,429060608,20809684,20809684,20809684,194299072,28489898,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR19,qR58,qR21,qR22,qR10,qR46,qR23,qR132,qR25,qR47,qR24,qR59,qR128],[122133471,1246964864,104204068,128826360,160690199,36170112,37207772,88194322,97911328,73014707,36170112,88194322,6225940,1566581248,72340224,72340224,4672941248,5]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR19,qR1,qR21,qR22,qR46,qR23,qR43,qR132,qR25,qR47,qR63,qR128],[122133471,1246964864,104204068,128826360,160690199,36170112,35806935,88194322,97911328,36170112,88194322,73014707,6225940,1566581248,72340224,72340224,5]⟩,
 ⟨[qR5,qR18,qR41,qR8,qR19,qR1,qR22,qR46,qR23,qR43,qR132,qR25,qR16,qR103,qR26,qR51,qR128],[122133471,1142760796,88194322,160690199,36170112,35806935,97911328,36170112,88194322,73014707,6225940,1566581248,104048420,104204068,128826360,72340224,5]⟩,
 ⟨[qR5,qR18,qR6,qR8,qR9,qR1,qR22,qR2,qR53,qR132,qR25,qR16,qR57,qR103,qR26,qR56,qR128],[49299581,129060612,56979796,7265153,10404842,10197310,26816288,3035923,10404842,1245188,429060608,20809684,194299072,38479678,25765272,20809684,1]⟩,
 ⟨[qR5,qR18,qR6,qR36,qR1,qR22,qR49,qR2,qR53,qR132,qR60,qR54,qR16,qR57,qR103,qR35,qR106,qR128],[56564734,100000000,71510102,15360430,10197310,26816288,10404842,3035923,10404842,1245188,20809684,20809684,20809684,194299072,28074836,7265153,429060608,1]⟩,
 ⟨[qR4,qR5,qR18,qR19,qR1,qR28,qR49,qR2,qR53,qR132,qR60,qR54,qR16,qR57,qR27,qR35,qR108,qR128],[43435266,56564734,100000000,71510102,10197310,44693814,81914944,3035923,10404842,1245188,163829888,20809684,20809684,194299072,56149672,78775255,715101024,1]⟩,
 ⟨[qR5,qR18,qR36,qR8,qR1,qR22,qR2,qR38,qR53,qR132,qR25,qR54,qR16,qR57,qR103,qR61,qR40,qR128],[15607262,263829888,25765272,40957472,10197310,37221130,3035923,10404842,10404842,1245188,595538080,20809684,20809684,194299072,38479678,44097161,20809684,1]⟩]=true:=by decide +kernel
private theorem ok16:FQ.allOk 21 [
 ⟨[qR5,qR18,qR8,qR1,qR49,qR2,qR42,qR53,qR132,qR60,qR54,qR16,qR57,qR107,qR103,qR27,qR44,qR128],[34217827,189387628,22346907,10197310,37221130,3035923,26816288,10404842,1245188,74442260,20809684,20809684,194299072,11734534,1258548,11455858,53632576,1]⟩,
 ⟨[qR5,qR18,qR78,qR6,qR36,qR8,qR1,qR22,qR49,qR2,qR53,qR132,qR60,qR54,qR16,qR57,qR106,qR128],[49299581,157135448,28074836,56979796,15360430,7265153,10197310,26816288,10404842,3035923,10404842,1245188,20809684,20809684,20809684,194299072,429060608,1]⟩,
 ⟨[qR5,qR18,qR19,qR1,qR28,qR49,qR2,qR53,qR132,qR55,qR60,qR54,qR16,qR57,qR107,qR104,qR108,qR128],[56564734,156149672,71510102,10197310,44693814,81914944,3035923,10404842,1245188,56149672,163829888,20809684,20809684,194299072,78775255,99584938,715101024,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR22,qR2,qR38,qR53,qR132,qR25,qR54,qR16,qR57,qR109,qR40,qR128],[15607262,302309566,38479678,25765272,40957472,10197310,37221130,3035923,10404842,10404842,1245188,595538080,20809684,20809684,194299072,44097161,20809684,1]⟩,
 ⟨[qR5,qR18,qR78,qR8,qR1,qR22,qR49,qR2,qR42,qR53,qR132,qR55,qR25,qR60,qR54,qR16,qR57,qR44,qR128],[90918947,642345732,16346206,78775255,30591930,23469068,88194322,9107769,56979796,31214526,3735564,10898506,375505088,176388644,62429052,62429052,582897216,113959592,3]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR19,qR58,qR22,qR49,qR10,qR23,qR132,qR25,qR60,qR16,qR59,qR128],[26838035,234924928,16018132,13708568,10404842,29726699,12056704,207532,14759584,12056704,7368919,10404842,1245188,236153344,24113408,20809684,471610816,1]⟩,
 ⟨[qR77,qR18,qR78,qR36,qR8,qR21,qR22,qR37,qR38,qR46,qR23,qR43,qR25,qR24,qR51,qR48,qR40],[1,7,3,5,1,3,2,5,2,3,3,3,32,6,6,10,4]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR21,qR42,qR46,qR23,qR43,qR132,qR24,qR51,qR44,qR133,qR128],[34217827,190646176,1258548,25765272,22346907,7161387,37221130,26816288,26816288,37221130,34185207,1245188,53632576,53632576,53632576,48955664,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR22,qR49,qR2,qR53,qR132,qR25,qR60,qR54,qR62,qR57,qR134,qR128],[20809683,271095040,28074836,15360430,35755051,10197310,26816288,10404842,3035923,10404842,1245188,429060608,20809684,20809684,20809684,194299072,28489898,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR58,qR21,qR22,qR37,qR10,qR46,qR23,qR132,qR25,qR24,qR51,qR48,qR59,qR128],[20809683,271095040,28074836,43850328,35755051,18292588,28489898,26816288,18085056,25453975,18085056,28489898,1245188,429060608,36170112,36170112,36170112,1629054400,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR21,qR22,qR37,qR46,qR23,qR43,qR132,qR25,qR51,qR48,qR63,qR128],[20809683,271095040,28074836,43850328,35755051,7161387,28489898,26816288,18085056,18085056,28489898,25453975,1245188,429060608,36170112,36170112,36170112,1]⟩,
 ⟨[qR5,qR18,qR78,qR8,qR19,qR1,qR21,qR49,qR23,qR43,qR132,qR55,qR50,qR133,qR128],[34217827,190646176,207532,22346907,26816288,7161387,10404842,26816288,10404842,7368919,1245188,1051016,53632576,22139376,1]⟩]=true:=by decide +kernel
private theorem ok17:FQ.allOk 21 [
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR22,qR49,qR2,qR53,qR132,qR25,qR54,qR50,qR130,qR57,qR134,qR128],[20809683,271095040,28074836,15360430,35755051,10197310,26816288,10404842,3035923,10404842,1245188,429060608,20809684,20809684,20809684,194299072,28489898,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR19,qR58,qR21,qR22,qR10,qR46,qR23,qR132,qR25,qR24,qR51,qR59,qR128],[122133471,1246964864,104204068,128826360,160690199,36170112,37207772,88194322,97911328,73014707,36170112,88194322,6225940,1566581248,72340224,72340224,4672941248,5]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR19,qR1,qR21,qR22,qR46,qR23,qR43,qR132,qR25,qR51,qR131,qR128],[122133471,1246964864,104204068,128826360,160690199,36170112,35806935,88194322,97911328,36170112,88194322,73014707,6225940,1566581248,72340224,72340224,5]⟩,
 ⟨[qR5,qR18,qR8,qR19,qR20,qR1,qR21,qR22,qR23,qR43,qR132,qR25,qR24,qR103,qR26,qR128],[26838035,218906796,29726699,12056704,6028352,7161387,16433194,14759584,10404842,7368919,1245188,236153344,12056704,22046484,25765272,1]⟩,
 ⟨[qR5,qR18,qR6,qR36,qR1,qR22,qR49,qR2,qR53,qR132,qR60,qR56,qR62,qR57,qR103,qR35,qR106,qR128],[56564734,100000000,71510102,15360430,10197310,26816288,10404842,3035923,10404842,1245188,20809684,20809684,20809684,194299072,28074836,7265153,429060608,1]⟩,
 ⟨[qR4,qR5,qR18,qR19,qR1,qR28,qR49,qR2,qR53,qR132,qR60,qR56,qR62,qR57,qR27,qR35,qR108,qR128],[43435266,56564734,100000000,71510102,10197310,44693814,81914944,3035923,10404842,1245188,163829888,20809684,20809684,194299072,56149672,78775255,715101024,1]⟩,
 ⟨[qR5,qR18,qR36,qR8,qR1,qR22,qR2,qR38,qR53,qR132,qR25,qR56,qR62,qR57,qR103,qR61,qR40,qR128],[15607262,263829888,25765272,40957472,10197310,37221130,3035923,10404842,10404842,1245188,595538080,20809684,20809684,194299072,38479678,44097161,20809684,1]⟩,
 ⟨[qR5,qR18,qR8,qR1,qR49,qR2,qR42,qR53,qR132,qR60,qR56,qR62,qR57,qR107,qR103,qR27,qR44,qR128],[34217827,189387628,22346907,10197310,37221130,3035923,26816288,10404842,1245188,74442260,20809684,20809684,194299072,11734534,1258548,11455858,53632576,1]⟩,
 ⟨[qR5,qR18,qR78,qR6,qR36,qR8,qR1,qR22,qR49,qR2,qR53,qR132,qR60,qR56,qR62,qR57,qR106,qR128],[49299581,157135448,28074836,56979796,15360430,7265153,10197310,26816288,10404842,3035923,10404842,1245188,20809684,20809684,20809684,194299072,429060608,1]⟩,
 ⟨[qR5,qR18,qR19,qR1,qR28,qR49,qR2,qR53,qR132,qR55,qR60,qR56,qR62,qR57,qR107,qR104,qR108,qR128],[56564734,156149672,71510102,10197310,44693814,81914944,3035923,10404842,1245188,56149672,163829888,20809684,20809684,194299072,78775255,99584938,715101024,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR22,qR2,qR38,qR53,qR132,qR25,qR56,qR62,qR57,qR109,qR40,qR128],[15607262,302309566,38479678,25765272,40957472,10197310,37221130,3035923,10404842,10404842,1245188,595538080,20809684,20809684,194299072,44097161,20809684,1]⟩,
 ⟨[qR5,qR18,qR78,qR8,qR1,qR22,qR49,qR2,qR42,qR53,qR132,qR55,qR25,qR60,qR56,qR62,qR57,qR44,qR128],[90918947,642345732,16346206,78775255,30591930,23469068,88194322,9107769,56979796,31214526,3735564,10898506,375505088,176388644,62429052,62429052,582897216,113959592,3]⟩]=true:=by decide +kernel
private theorem ok18:FQ.allOk 21 [
 ⟨[qR5,qR18,qR78,qR36,qR8,qR19,qR58,qR21,qR22,qR49,qR10,qR23,qR132,qR25,qR60,qR59,qR128],[26838035,234924928,16018132,13708568,29726699,12056704,207532,10404842,14759584,12056704,7368919,10404842,1245188,236153344,24113408,471610816,1]⟩,
 ⟨[qR77,qR18,qR78,qR36,qR8,qR21,qR22,qR37,qR38,qR46,qR23,qR43,qR25,qR63,qR135,qR48,qR40],[1,7,3,5,1,3,2,5,2,3,3,3,32,6,6,10,4]⟩,
 ⟨[qR5,qR18,qR78,qR8,qR1,qR21,qR49,qR42,qR46,qR23,qR43,qR132,qR60,qR63,qR135,qR44,qR133,qR128],[34217827,190646176,1258548,22346907,7161387,11455858,25765272,26816288,1051016,11455858,8419935,1245188,51530544,2102032,2102032,53632576,23190392,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR20,qR1,qR21,qR22,qR37,qR2,qR53,qR132,qR25,qR56,qR48,qR57,qR134,qR128],[20809683,281499882,38479678,36170114,35755051,10404842,10197310,10404842,26816288,10404842,3035923,10404842,1245188,429060608,20809684,20809684,194299072,28489898,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR58,qR21,qR22,qR37,qR10,qR46,qR23,qR132,qR25,qR63,qR135,qR48,qR59,qR128],[20809683,271095040,28074836,43850328,35755051,18292588,28489898,26816288,18085056,25453975,18085056,28489898,1245188,429060608,36170112,36170112,36170112,1629054400,1]⟩,
 ⟨[qR5,qR18,qR78,qR8,qR19,qR1,qR21,qR49,qR23,qR43,qR132,qR55,qR50,qR133,qR128],[34217827,190646176,207532,22346907,26816288,7161387,10404842,26816288,10404842,7368919,1245188,1051016,53632576,22139376,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR22,qR49,qR2,qR53,qR132,qR25,qR56,qR50,qR136,qR57,qR134,qR128],[20809683,271095040,28074836,15360430,35755051,10197310,26816288,10404842,3035923,10404842,1245188,429060608,20809684,20809684,20809684,194299072,28489898,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR19,qR58,qR21,qR22,qR10,qR46,qR23,qR132,qR25,qR63,qR135,qR59,qR128],[122133471,1246964864,104204068,128826360,160690199,36170112,37207772,88194322,97911328,73014707,36170112,88194322,6225940,1566581248,72340224,72340224,4672941248,5]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR19,qR1,qR21,qR22,qR46,qR23,qR43,qR132,qR25,qR135,qR137,qR128],[122133471,1246964864,104204068,128826360,160690199,36170112,35806935,88194322,97911328,36170112,88194322,73014707,6225940,1566581248,72340224,72340224,5]⟩,
 ⟨[qR5,qR18,qR78,qR6,qR36,qR8,qR1,qR21,qR22,qR23,qR43,qR132,qR106,qR128],[38894739,198754816,28074836,36170112,25765272,17669995,7161387,10404842,26816288,10404842,7368919,1245188,429060608,1]⟩,
 ⟨[qR5,qR18,qR36,qR8,qR19,qR20,qR1,qR21,qR28,qR2,qR53,qR132,qR63,qR138,qR57,qR107,qR108,qR128],[54086940,109911176,25765272,2477794,66554514,38479678,10197310,38479678,39738226,3035923,10404842,1245188,56149672,20809684,194299072,71341873,635811616,1]⟩,
 ⟨[qR77,qR18,qR78,qR36,qR8,qR22,qR37,qR38,qR25,qR109,qR48,qR40],[1,7,3,2,1,2,2,2,32,3,4,4]⟩]=true:=by decide +kernel
private theorem ok19:FQ.allOk 21 [
 ⟨[qR5,qR18,qR78,qR36,qR8,qR20,qR1,qR21,qR22,qR49,qR2,qR42,qR53,qR132,qR25,qR60,qR138,qR57,qR44,qR128],[90918947,673560258,58459238,51530546,78775255,31214526,30591930,31214526,23469068,25765270,9107769,56979796,31214526,3735564,375505088,51530540,62429052,582897216,113959592,3]⟩,
 ⟨[qR5,qR18,qR78,qR8,qR19,qR1,qR21,qR49,qR23,qR43,qR132,qR55,qR50,qR133,qR128],[34217827,190646176,207532,22346907,26816288,7161387,10404842,26816288,10404842,7368919,1245188,1051016,53632576,22139376,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR19,qR20,qR1,qR21,qR22,qR2,qR53,qR132,qR25,qR138,qR57,qR134,qR128],[26012104,250285356,28074836,25765272,30552630,10404842,10404842,10197310,10404842,16411446,3035923,10404842,1245188,262583136,20809684,194299072,12882635,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR19,qR58,qR21,qR22,qR49,qR10,qR23,qR132,qR25,qR60,qR59,qR128],[26838035,234924928,16018132,13708568,29726699,12056704,207532,10404842,14759584,12056704,7368919,10404842,1245188,236153344,24113408,471610816,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR21,qR28,qR23,qR43,qR132,qR29,qR30,qR128],[38894739,198754816,28074836,25765272,17669995,7161387,10404842,9353824,10404842,7368919,1245188,36170112,149661184,1]⟩,
 ⟨[qR18,qR78,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR132,qR45,qR66,qR67,qR68,qR39,qR128],[395953138,69694202,147898743,80514105,56564734,7161387,10404842,68435654,122133471,132538313,178801971,1245188,10404842,90918947,1094970464,254671784,244266942,1]⟩,
 ⟨[qR18,qR78,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR132,qR45,qR66,qR67,qR70,qR48,qR128],[395953138,69694202,147898743,80514105,56564734,7161387,10404842,68435654,122133471,132538313,178801971,1245188,10404842,90918947,1094970464,254671784,244266942,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR1,qR21,qR22,qR49,qR38,qR43,qR132,qR45,qR66,qR67,qR50,qR128],[127335892,1215750338,93799226,102814255,20562849,155487778,35806935,52024210,87506486,26012105,26012105,129994503,6225940,52024210,72587059,1400103776,52024210,5]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR21,qR22,qR49,qR42,qR43,qR132,qR45,qR66,qR67,qR60,qR81,qR128],[26838035,234924928,16018132,13708568,29726699,7161387,10404842,14759584,12056704,1651862,17773761,1245188,10404842,10404842,236153344,24113408,13708566,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR9,qR20,qR1,qR21,qR22,qR42,qR132,qR45,qR66,qR67,qR69,qR128],[59600657,470264916,56149672,51530544,53528811,18188821,17773761,14322774,20809684,17669994,32926659,2490376,20809684,3035923,282719904,86663002,2]⟩,
 ⟨[qR5,qR18,qR78,qR8,qR20,qR1,qR21,qR28,qR2,qR38,qR132,qR55,qR45,qR66,qR92,qR90,qR57,qR128],[222716759,593605855,148222629,3542177,10404842,246911400,41619368,171690902,218265852,20809684,4980752,31214518,41619368,31214526,67137803,2747054432,13969014528,4]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR20,qR21,qR10,qR116,qR38,qR132,qR45,qR66,qR89,qR92,qR59,qR117,qR128],[410613924,2896808428,280775088,249738250,268162884,31214526,124858104,85936644,53970592,62429052,14942256,124858104,93643578,85845451,29722507,5499945216,1727058944,12]⟩]=true:=by decide +kernel
private theorem ok20:FQ.allOk 21 [
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR20,qR1,qR21,qR22,qR118,qR38,qR132,qR45,qR66,qR119,qR120,qR128],[254671784,2457512781,213610557,257652720,67137803,310975556,26012105,71613870,104048420,175012972,259989006,52024210,12451880,104048420,145174118,8319648192,2800207552,10]⟩,
 ⟨[qR18,qR78,qR36,qR41,qR37,qR118,qR38,qR66,qR89,qR119,qR39,qR121],[5,1,3,1,3,2,3,1,1,64,6,6]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR20,qR1,qR21,qR28,qR37,qR2,qR42,qR132,qR45,qR85,qR39,qR122,qR123,qR124,qR128],[56564734,145744831,45744831,43435267,89180097,167747820,10404842,44693814,17669995,160586433,150285357,1245188,10404842,78775255,35339990,715101024,10277531712,310975556,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR20,qR58,qR21,qR22,qR10,qR38,qR132,qR45,qR66,qR98,qR125,qR128],[254671784,2457512781,213610557,257652720,67137803,310975556,26012105,188375136,104048420,175012972,259989006,52024210,12451880,104048420,145174118,2800207552,16639296384,10]⟩,
 ⟨[qR18,qR78,qR36,qR41,qR37,qR118,qR38,qR66,qR89,qR119,qR96,qR48],[5,1,3,1,3,2,3,1,1,64,6,6]⟩,
 ⟨[qR18,qR78,qR36,qR41,qR37,qR118,qR38,qR66,qR89,qR119,qR139,qR72],[5,1,3,1,3,2,3,1,1,64,6,6]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR21,qR22,qR118,qR38,qR132,qR45,qR66,qR89,qR98,qR119,qR140,qR128],[29852211,262052512,19032308,25765272,26712523,7161387,10404842,8731232,17773761,10404842,1245188,10404842,10404842,9042528,139699712,568760352,10404842,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR21,qR22,qR49,qR118,qR42,qR132,qR45,qR66,qR98,qR119,qR73,qR141,qR128],[26838035,234924928,16018132,13708568,29726699,7161387,10404842,14759584,12056704,17773761,1651862,1245188,10404842,10404842,236153344,568760352,24113408,13708566,1]⟩,
 ⟨[qR5,qR18,qR78,qR8,qR1,qR22,qR49,qR2,qR42,qR132,qR55,qR45,qR98,qR50,qR142,qR62,qR123,qR128],[90918947,642345732,16346206,78775255,30591930,23469068,88194322,9107769,56979796,3735564,10898506,31214526,375505088,176388644,145174118,62429052,582897216,3]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR58,qR21,qR22,qR10,qR38,qR132,qR45,qR66,qR98,qR96,qR125,qR128],[122133471,1246964864,104204068,128826360,36170112,160690199,125402094,52024210,97911328,161209029,52024210,6225940,52024210,88194322,1566581248,52024210,10317377856,5]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR21,qR22,qR118,qR38,qR132,qR45,qR66,qR98,qR119,qR96,qR63,qR128],[122133471,1246964864,104204068,128826360,160690199,35806935,88194322,97911328,161209029,52024210,6225940,52024210,88194322,1566581248,5158688928,52024210,72340224,5]⟩,
 ⟨[qR46,qR45,qR97,qR51],[1,1,1,2]⟩]=true:=by decide +kernel
private theorem ok21:FQ.allOk 21 [
 ⟨[qR5,qR18,qR78,qR8,qR1,qR22,qR49,qR2,qR42,qR53,qR132,qR55,qR98,qR60,qR97,qR56,qR62,qR123,qR128],[90918947,642345732,16346206,78775255,30591930,23469068,88194322,9107769,56979796,31214526,3735564,10898506,375505088,176388644,113959592,62429052,62429052,582897216,3]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR58,qR21,qR22,qR49,qR10,qR38,qR132,qR45,qR66,qR98,qR60,qR125,qR128],[127335892,1215750338,93799226,102814255,20562849,155487778,94187568,52024210,87506486,26012105,129994503,26012105,6225940,52024210,72587059,1400103776,52024210,8319648192,5]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR1,qR21,qR22,qR118,qR38,qR53,qR132,qR66,qR98,qR119,qR56,qR63,qR121,qR128],[122133471,1246964864,104204068,128826360,160690199,35806935,88194322,97911328,161209029,52024210,52024210,6225940,88194322,1566581248,5158688928,104048420,72340224,104048420,5]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR20,qR1,qR21,qR22,qR42,qR53,qR132,qR66,qR98,qR56,qR63,qR124,qR128],[119201314,922341011,94110523,103061088,107057622,53736343,28645548,59808189,35339988,65853318,41619368,4980752,6071846,565439808,83238736,36377642,131706636,4]⟩,
 ⟨[qR5,qR18,qR78,qR8,qR20,qR1,qR21,qR28,qR2,qR38,qR132,qR55,qR45,qR66,qR92,qR99,qR123,qR128],[222716759,593605855,148222629,3542177,10404842,246911400,41619368,171690902,218265852,20809684,4980752,31214518,41619368,31214526,67137803,2747054432,13969014528,4]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR8,qR20,qR1,qR21,qR10,qR38,qR132,qR45,qR66,qR89,qR92,qR125,qR128],[410613924,2896808428,280775088,249738250,268162884,31214526,53970592,124858104,31966052,62429052,14942256,124858104,93643578,85845451,29722507,2045827328,12]⟩,
 ⟨[qR0,qR1,qR2,qR3],[1,1,1,64]⟩,
 ⟨[qR4,qR5,qR18,qR7,qR52,qR8,qR9,qR10,qR11,qR12,qR13,qR15,qR16,qR143],[11876601,68776689,11286890,20638851,1520537,28583737,21145696,13023358,21145696,21012276,12449803,833494912,23400152,2]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR19,qR20,qR0,qR21,qR22,qR10,qR23,qR13,qR15,qR24,qR25,qR143],[15907729,61221278,41508534,36139148,7048566,3524283,133420,24669979,15110822,13023358,21145696,10929266,833494912,25939806,241773152,2]⟩,
 ⟨[qR4,qR5,qR78,qR8,qR19,qR20,qR21,qR28,qR10,qR11,qR12,qR29,qR13,qR15,qR30,qR143],[32594258,43580542,31125345,5099671,1127228,5850038,5850038,18384395,6511679,10572848,10506138,28336861,5464633,416747456,294150320,1]⟩,
 ⟨[qR7,qR36,qR37,qR38,qR39,qR40],[1,1,1,1,2,2]⟩,
 ⟨[qR5,qR18,qR36,qR41,qR8,qR9,qR1,qR21,qR22,qR37,qR42,qR23,qR43,qR25,qR39,qR44,qR143],[86367284,84121333,34969068,14168430,59673355,34612651,19535037,17550114,33595499,18575169,16037482,31718544,19735167,537527984,37150338,32074964,3]⟩]=true:=by decide +kernel
private theorem ok22:FQ.allOk 21 [
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR46,qR23,qR43,qR25,qR47,qR48,qR143],[6191723,26116181,38732099,13483374,12741551,22564032,6511679,5850038,16544327,8018741,8018741,18591589,14597130,264709232,16037482,16037482,1]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR19,qR1,qR21,qR22,qR49,qR23,qR43,qR25,qR50,qR143],[34612651,86367284,84121333,356417,14168430,59673355,16037482,19535037,17550114,33595499,16037482,31718544,19735167,537527984,32074964,3]⟩,
 ⟨[qR18,qR41,qR37,qR38,qR46,qR23,qR43,qR55,qR29,qR26,qR51,qR48,qR40],[1,1,2,1,1,1,1,1,1,3,2,4,2]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR1,qR21,qR22,qR49,qR42,qR53,qR23,qR43,qR25,qR60,qR54,qR44,qR143],[44058271,91090094,65230093,23257633,54950545,19535037,17550114,24149879,39651532,25483102,14168430,17550114,5566737,386398064,79303064,28336860,50966204,3]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR19,qR1,qR21,qR22,qR49,qR53,qR23,qR43,qR25,qR54,qR50,qR143],[44058271,91090094,65230093,23257633,54950545,25483102,19535037,17550114,24149879,39651532,14168430,17550114,5566737,386398064,28336860,79303064,3]⟩,
 ⟨[qR4,qR5,qR6,qR8,qR9,qR1,qR22,qR2,qR53,qR55,qR25,qR26,qR56,qR16,qR57,qR143],[31253132,44707770,37183178,3972443,10572848,10506138,16544327,3994459,10572848,35634257,264709232,41098890,21145696,11700076,255645376,1]⟩,
 ⟨[qR4,qR5,qR18,qR6,qR41,qR8,qR58,qR22,qR10,qR23,qR25,qR26,qR16,qR59,qR143],[6191723,34134922,6657135,16037482,10572848,14545291,66710,16544327,6578389,10572848,264709232,5464633,11700076,421016896,1]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR19,qR20,qR1,qR21,qR22,qR23,qR43,qR25,qR26,qR24,qR143],[26593910,86367284,84121333,59673355,16037482,8018741,19535037,39737285,33595499,31718544,19735167,537527984,16393899,44374342,3]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR19,qR1,qR49,qR2,qR53,qR60,qR54,qR27,qR16,qR57,qR35,qR143],[45472100,68776689,11286890,28583737,33088654,21012276,54234350,7988918,21145696,108468700,42291392,43305084,23400152,511290752,12449803,2]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR1,qR22,qR49,qR2,qR53,qR25,qR60,qR54,qR27,qR16,qR57,qR61,qR143],[6191723,26116181,38732099,22564032,10506138,16544327,10572848,3994459,10572848,264709232,21145696,21145696,5108215,11700076,255645376,18591589,1]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR19,qR58,qR22,qR49,qR10,qR23,qR25,qR60,qR16,qR59,qR143],[34612651,86367284,84121333,356417,31718544,59673355,16037482,200130,33595499,16037482,19735167,31718544,537527984,32074964,35100228,1263050688,3]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR8,qR19,qR1,qR21,qR22,qR49,qR23,qR43,qR25,qR60,qR24,qR143],[34612651,86367284,84121333,356417,59673355,16037482,19535037,31718544,33595499,16037482,31718544,19735167,537527984,32074964,28336860,3]⟩]=true:=by decide +kernel
private theorem ok23:FQ.allOk 21 [
 ⟨[qR4,qR5,qR78,qR36,qR8,qR20,qR1,qR21,qR28,qR38,qR23,qR43,qR45,qR29,qR30,qR143],[32594258,43580542,31125345,5464633,5099671,1574270,6511679,5850038,18384395,3148540,4275768,281309,6297080,38077262,294150320,1]⟩,
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR39,qR68,qR143],[189237462,190104918,91090094,48680213,6511679,5850038,68776689,138599646,149172494,189885805,46040639,10572848,96940132,1100427024,277199292,287772140,1]⟩,
 ⟨[qR5,qR18,qR36,qR8,qR9,qR20,qR1,qR21,qR37,qR2,qR42,qR45,qR85,qR39,qR69,qR57,qR143],[68776689,11286890,13867092,28583737,21322221,24149879,45911882,11700076,2937826,32888524,45538457,21145696,12449803,5875652,112222610,2104865536,2]⟩,
 ⟨[qR77,qR18,qR78,qR41,qR8,qR58,qR22,qR10,qR79,qR66,qR67,qR59],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR70,qR48,qR143],[189237462,190104918,91090094,48680213,6511679,5850038,68776689,138599646,149172494,189885805,46040639,10572848,96940132,1100427024,287772140,277199292,1]⟩,
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR71,qR72,qR143],[189237462,190104918,91090094,48680213,6511679,5850038,68776689,138599646,149172494,189885805,46040639,10572848,96940132,1100427024,287772140,277199292,1]⟩,
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR91,qR144,qR143],[189237462,190104918,91090094,48680213,6511679,5850038,68776689,138599646,149172494,189885805,46040639,10572848,96940132,1100427024,287772140,277199292,1]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR49,qR38,qR43,qR45,qR66,qR67,qR145,qR143],[11513789,28777214,28087967,178209,4758452,19902999,6511679,5850038,11222261,5286424,5286424,17222521,10572848,10608490,179556176,10572848,1]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR1,qR22,qR49,qR2,qR42,qR45,qR67,qR73,qR95,qR16,qR57,qR143],[55758347,96940132,41829941,52507823,49100507,31518414,12449803,68901722,11983377,37183178,31718544,199196848,137803444,106084900,35100228,766936128,3]⟩,
 ⟨[qR77,qR18,qR78,qR41,qR8,qR58,qR22,qR10,qR79,qR66,qR67,qR59],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR1,qR21,qR22,qR49,qR38,qR43,qR45,qR66,qR67,qR73,qR95,qR24,qR143],[57925363,144064279,139726999,99336786,32558395,52507823,55754887,27323165,25541075,85043351,52864240,52507823,892078192,54646330,1782090,46515266,5]⟩,
 ⟨[qR46,qR45,qR74,qR75],[1,1,1,2]⟩]=true:=by decide +kernel
private theorem ok24:FQ.allOk 21 [
 ⟨[qR4,qR5,qR18,qR52,qR8,qR1,qR22,qR49,qR2,qR42,qR53,qR67,qR50,qR74,qR76,qR16,qR57,qR143],[55758347,96940132,41829941,52507823,49100507,31518414,12449803,68901722,11983377,37183178,31718544,199196848,137803444,74366356,63437088,35100228,766936128,3]⟩,
 ⟨[qR77,qR18,qR78,qR41,qR8,qR58,qR22,qR10,qR79,qR66,qR67,qR59],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR1,qR21,qR22,qR49,qR38,qR53,qR43,qR66,qR67,qR70,qR50,qR76,qR24,qR143],[57925363,144064279,139726999,99336786,32558395,52507823,55754887,27323165,25541075,52864240,85043351,52507823,892078192,51082150,54646330,105728480,46515266,5]⟩,
 ⟨[qR77,qR18,qR78,qR41,qR8,qR22,qR43,qR79,qR66,qR80],[2,9,1,1,2,4,2,5,1,64]⟩,
 ⟨[qR4,qR5,qR8,qR1,qR28,qR49,qR2,qR42,qR55,qR45,qR60,qR81,qR16,qR57,qR82,qR83,qR143],[98980566,48036338,643875,10506138,27295987,54413162,3994459,43840314,48948529,10572848,108826324,98253476,11700076,255645376,47168882,436735792,1]⟩,
 ⟨[qR77,qR18,qR8,qR1,qR84,qR22,qR49,qR2,qR42,qR55,qR85,qR67,qR60,qR81,qR16,qR57,qR86],[1,7,1,10,5,2,3,10,3,3,5,32,6,6,10,640,8]⟩,
 ⟨[qR77,qR18,qR78,qR41,qR8,qR58,qR22,qR10,qR79,qR66,qR67,qR59],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[qR18,qR20,qR21,qR37,qR55,qR24,qR26,qR48],[1,1,1,2,1,2,3,4]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR1,qR21,qR22,qR49,qR42,qR43,qR45,qR66,qR67,qR81,qR50,qR143],[44058271,91090094,65230093,23257633,54950545,19535037,17550114,24149879,39651532,7932988,23116851,31718544,17550114,386398064,47584520,79303064,3]⟩,
 ⟨[qR77,qR18,qR78,qR8,qR21,qR22,qR43,qR79,qR66,qR24,qR80],[2,9,1,2,1,4,2,5,1,2,64]⟩,
 ⟨[qR4,qR5,qR1,qR28,qR49,qR2,qR42,qR45,qR60,qR81,qR27,qR62,qR57,qR87,qR83,qR14,qR143],[51319787,48680213,10506138,28583737,55700912,3994459,45128064,10572848,111401824,100828976,50236279,11700076,255645376,49100507,457339792,51524029,1]⟩,
 ⟨[qR21,qR24,qR33],[1,2,1]⟩]=true:=by decide +kernel
private theorem ok25:FQ.allOk 21 [
 ⟨[qR5,qR18,qR8,qR1,qR84,qR22,qR49,qR2,qR45,qR85,qR67,qR60,qR81,qR27,qR62,qR57,qR88,qR143],[46040639,102231090,51319787,45779168,12383446,45472100,21145696,32755810,21145696,12383446,727553600,42291392,21145696,10216430,48167044,2096371840,68141793,2]⟩,
 ⟨[qR77,qR18,qR78,qR8,qR58,qR21,qR22,qR10,qR79,qR66,qR67,qR24,qR59],[2,9,1,2,2,1,4,2,5,1,64,2,128]⟩,
 ⟨[qR5,qR18,qR36,qR8,qR20,qR1,qR21,qR22,qR37,qR38,qR43,qR45,qR66,qR67,qR63,qR48,qR143],[28777214,28087967,23205787,19902999,11513789,6511679,22122279,11222261,17741154,5286424,17222521,10572848,10608490,179556176,32544482,35482308,1]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR1,qR21,qR22,qR49,qR42,qR43,qR45,qR66,qR67,qR81,qR27,qR50,qR143],[44058271,91090094,65230093,54950545,19535037,17550114,24149879,39651532,7932988,23116851,31718544,17550114,386398064,47584520,23257633,79303064,3]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR1,qR21,qR28,qR37,qR38,qR43,qR45,qR66,qR89,qR90,qR91,qR48,qR143],[48680213,171908909,3630758,65514849,6511679,5850038,28583737,60050216,70623064,7705617,10572848,5850038,54950545,457339792,130673280,120100432,1]⟩,
 ⟨[qR5,qR52,qR1,qR21,qR28,qR2,qR38,qR55,qR45,qR66,qR89,qR92,qR90,qR57,qR14,qR146,qR143],[146040639,32764043,116518618,17550114,85751211,96983581,31718544,10892274,31718544,17550114,14726095,30025108,1372019376,6206949184,84775433,31718544,3]⟩,
 ⟨[qR46,qR45,qR147,qR93],[1,1,1,2]⟩,
 ⟨[qR5,qR52,qR1,qR21,qR28,qR49,qR2,qR38,qR53,qR55,qR66,qR92,qR90,qR57,qR14,qR91,qR50,qR94,qR143],[48680213,18775265,42766498,5850038,28583737,5890438,36254819,4682410,10572848,3630758,5850038,10990109,457339792,2320308416,47893271,9364820,11780876,21145696,1]⟩,
 ⟨[qR5,qR52,qR20,qR1,qR21,qR28,qR2,qR42,qR55,qR45,qR85,qR92,qR90,qR57,qR14,qR95,qR143],[48680213,1103951,29452190,78109126,5850038,28583737,71597447,48331532,3630758,10572848,23602152,5099671,457339792,4582236608,47893271,107235912,1]⟩,
 ⟨[qR4,qR5,qR36,qR20,qR1,qR21,qR28,qR2,qR38,qR45,qR85,qR89,qR90,qR57,qR31,qR33,qR143],[15504910,48680213,5464633,2643212,42363822,5850038,28583737,35852143,5286424,10572848,15928842,33171665,457339792,2294537152,81162631,19135668,1]⟩,
 ⟨[qR5,qR18,qR36,qR8,qR9,qR20,qR1,qR21,qR37,qR10,qR38,qR45,qR66,qR89,qR59,qR39,qR143],[206330067,258305890,97712581,85751211,63966663,16338332,25513036,35100228,64924783,13557038,31718544,63437088,18761896,56111305,867650432,129849566,6]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR21,qR49,qR10,qR116,qR38,qR45,qR66,qR89,qR92,qR59,qR60,qR117,qR143],[63966663,206330067,160275898,15269078,85751211,35100228,31718544,39070074,25513036,31718544,63437088,35100228,31603807,8169166,2500484736,63437088,816417152,6]⟩]=true:=by decide +kernel
private theorem ok26:FQ.allOk 21 [
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR118,qR38,qR45,qR66,qR98,qR119,qR96,qR143],[46996097,138599646,161585531,27323165,39651532,104801419,32558395,29250190,66684153,117831149,52864240,52864240,68901722,1066946448,3770596768,52864240,5]⟩,
 ⟨[qR46,qR45,qR97,qR51],[1,1,1,2]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR41,qR8,qR1,qR21,qR22,qR49,qR118,qR53,qR66,qR60,qR98,qR119,qR56,qR143],[68141793,149172494,119294139,25541075,7932988,94228571,32558395,29250190,45538457,52864240,54394061,52864240,37183178,105728480,728615312,1740609952,105728480,5]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR1,qR21,qR28,qR49,qR38,qR45,qR66,qR89,qR92,qR60,qR99,qR143],[78510365,281885275,177549096,29396796,107556429,52093432,46800304,13557038,42291392,42291392,84582784,46800304,39878903,15411234,84582784,216912608,8]⟩,
 ⟨[qR0,qR1,qR2,qR3],[1,1,1,64]⟩,
 ⟨[qR4,qR5,qR6,qR7,qR8,qR9,qR10,qR11,qR12,qR13,qR14,qR15,qR16,qR148],[1550181,36559592,3413076,8511797,13362434,9649489,6493428,9649489,9592586,8740360,12006189,415579392,11859514,1]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR19,qR20,qR0,qR21,qR22,qR10,qR23,qR15,qR24,qR25,qR26,qR148],[34517087,175751702,102386266,123780454,36779698,18389849,341418,76286783,66733244,38960568,57896934,2493476352,81416482,1067731904,52442160,6]⟩,
 ⟨[qR4,qR5,qR6,qR8,qR0,qR21,qR10,qR23,qR13,qR14,qR15,qR24,qR27,qR148],[2687873,35421900,1137692,14500126,56903,9649489,6493428,9649489,17252157,7455421,415579392,7439464,8511797,1]⟩,
 ⟨[qR5,qR8,qR19,qR20,qR21,qR28,qR10,qR11,qR12,qR100,qR29,qR13,qR14,qR15,qR30,qR148],[42861364,7060662,2210025,5929757,5929757,16016620,6493428,9649489,9592586,1031859,23350251,7708501,37213277,415579392,256265920,1]⟩,
 ⟨[qR31,qR14],[1,1]⟩,
 ⟨[qR0,qR1,qR2,qR3],[1,1,1,64]⟩,
 ⟨[qR4,qR5,qR0,qR21,qR10,qR23,qR32,qR64,qR149,qR26,qR34,qR35,qR15,qR148],[50077974,49922026,56903,5929757,6493428,9649489,65455925,3719732,15068972,8740360,17252157,16683311,415579392,1]⟩]=true:=by decide +kernel
private theorem ok27:FQ.allOk 21 [
 ⟨[qR7,qR36,qR37,qR38,qR39,qR40],[1,1,1,1,2,2]⟩,
 ⟨[qR5,qR18,qR36,qR41,qR8,qR20,qR1,qR21,qR22,qR37,qR46,qR23,qR43,qR39,qR25,qR51,qR148],[52453951,58648554,46622061,31205059,47390101,5375746,12986856,11859514,34504314,29141341,18389849,37688827,31490511,58282682,552069024,36779698,2]⟩,
 ⟨[qR5,qR18,qR36,qR41,qR8,qR20,qR1,qR21,qR22,qR37,qR42,qR53,qR23,qR39,qR25,qR44,qR56,qR148],[31475394,8330603,18062612,10354111,18446632,13184710,6493428,5929757,6755320,9322252,10496837,6550331,3099158,18644504,108085120,20993674,13100662,1]⟩,
 ⟨[qR5,qR78,qR36,qR8,qR20,qR1,qR21,qR28,qR37,qR38,qR23,qR45,qR29,qR14,qR39,qR30,qR148],[90494793,6835783,22252785,9349259,5661198,12986856,11859514,41577370,4772065,6550331,6198316,13100662,82632015,86679031,9544130,665237920,2]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR46,qR23,qR43,qR25,qR47,qR48,qR148],[5375746,52453951,58648554,35870569,25829313,47390101,12986856,11859514,34504314,18389849,18389849,37688827,31490511,552069024,36779698,36779698,2]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR19,qR1,qR21,qR22,qR49,qR23,qR43,qR25,qR50,qR148],[26453468,87875851,51193133,7831231,11159196,61890227,18389849,19480284,17789271,33366622,18389849,28948467,19650993,533865952,36779698,3]⟩,
 ⟨[qR4,qR5,qR18,qR41,qR8,qR1,qR21,qR22,qR37,qR46,qR23,qR43,qR25,qR26,qR51,qR48,qR148],[5375746,52453951,58648554,25829313,47390101,12986856,11859514,34504314,18389849,18389849,37688827,31490511,552069024,35870569,36779698,36779698,2]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR19,qR1,qR21,qR22,qR49,qR53,qR23,qR43,qR25,qR54,qR50,qR148],[11297644,30531861,12104735,3589143,19390165,8609771,6493428,5929757,8642386,12329503,3719732,5929757,2830599,138278176,7439464,24659006,1]⟩,
 ⟨[qR5,qR6,qR8,qR9,qR1,qR22,qR2,qR53,qR55,qR14,qR25,qR26,qR56,qR16,qR57,qR148],[45071389,37688827,4850637,9649489,9592586,17252157,3099158,9649489,6961616,39091761,276034512,15701976,19298978,11859514,198346112,1]⟩,
 ⟨[qR4,qR5,qR6,qR41,qR8,qR58,qR22,qR10,qR23,qR14,qR25,qR26,qR16,qR59,qR148],[2687873,35421900,18389849,9649489,14500126,56903,17252157,6550331,9649489,7455421,276034512,8740360,11859514,419221184,1]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR19,qR20,qR1,qR21,qR22,qR23,qR43,qR25,qR26,qR24,qR148],[34517087,175751702,102386266,123780454,36779698,18389849,38960568,76286783,66733244,57896934,39301986,1067731904,52442160,81416482,6]⟩,
 ⟨[qR4,qR5,qR6,qR19,qR1,qR49,qR2,qR53,qR14,qR60,qR54,qR27,qR16,qR57,qR35,qR148],[19940030,49922026,30137944,17252157,9592586,26901646,3099158,9649489,65455925,53803292,19298978,18161286,11859514,198346112,22102794,1]⟩]=true:=by decide +kernel
private theorem ok28:FQ.allOk 21 [
 ⟨[qR4,qR5,qR18,qR8,qR1,qR22,qR49,qR2,qR53,qR60,qR25,qR54,qR27,qR16,qR57,qR61,qR148],[5375746,52453951,58648554,47390101,19185172,34504314,19298978,6198316,19298978,38597956,552069024,38597956,1818258,23719028,396692224,37688827,2]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR19,qR58,qR22,qR49,qR10,qR23,qR60,qR25,qR16,qR59,qR148],[26453468,87875851,51193133,7831231,28948467,61890227,18389849,170709,33366622,18389849,19650993,28948467,36779698,533865952,35578542,1257663552,3]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR8,qR19,qR1,qR21,qR22,qR46,qR23,qR43,qR25,qR24,qR51,qR148],[31829214,140329802,109841687,43701800,109280328,18389849,32467140,66637294,67870936,18389849,66637294,51141504,1085934976,73977018,36779698,5]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR19,qR1,qR21,qR22,qR49,qR53,qR23,qR60,qR25,qR27,qR56,qR62,qR148],[13184710,31475394,8330603,18446632,10496837,6493428,3099158,6755320,17047168,6550331,3099158,34094336,108085120,8306808,13100662,5661198,1]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR8,qR19,qR20,qR1,qR21,qR22,qR23,qR43,qR25,qR63,qR148],[34517087,175751702,102386266,52442160,123780454,36779698,18389849,38960568,76286783,66733244,57896934,39301986,1067731904,81416482,6]⟩,
 ⟨[qR5,qR78,qR36,qR8,qR20,qR1,qR21,qR28,qR38,qR23,qR43,qR45,qR29,qR14,qR30,qR148],[128584092,3095577,26221080,21181986,3719732,19480284,17789271,48049860,7439464,14069539,4772065,14878928,107245795,108544254,768797760,3]⟩,
 ⟨[qR4,qR5,qR36,qR8,qR1,qR21,qR22,qR23,qR43,qR31,qR64,qR65,qR25,qR148],[26453468,87875851,26221080,61890227,19480284,17789271,33366622,28948467,19650993,51193133,11159196,18389849,533865952,3]⟩,
 ⟨[qR5,qR78,qR36,qR8,qR20,qR1,qR21,qR28,qR38,qR23,qR45,qR29,qR32,qR33,qR30,qR148],[180989586,8899501,34961440,18698518,6550331,25973712,23719028,83154740,13100662,12396632,26201324,165264030,178130127,4772065,1330475840,4]⟩,
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR39,qR68,qR148],[183998257,198836240,91595583,49922026,6493428,5929757,69706108,140329802,149979291,191951522,49766078,9649489,97525340,1115297728,280659604,290309093,1]⟩,
 ⟨[qR5,qR36,qR8,qR9,qR20,qR1,qR21,qR37,qR2,qR42,qR55,qR45,qR85,qR39,qR69,qR57,qR148],[34853054,18068575,15068972,12156488,12963579,23660230,5929757,4148178,17166802,24285979,5180037,9649489,7033822,8296356,58221447,1098675328,1]⟩,
 ⟨[qR77,qR18,qR78,qR41,qR8,qR58,qR22,qR10,qR79,qR66,qR67,qR59],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR70,qR48,qR148],[183998257,198836240,91595583,49922026,6493428,5929757,69706108,140329802,149979291,191951522,49766078,9649489,97525340,1115297728,290309093,280659604,1]⟩]=true:=by decide +kernel
private theorem ok29:FQ.allOk 21 [
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR71,qR72,qR148],[183998257,198836240,91595583,49922026,6493428,5929757,69706108,140329802,149979291,191951522,49766078,9649489,97525340,1115297728,290309093,280659604,1]⟩,
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR91,qR144,qR148],[183998257,198836240,91595583,49922026,6493428,5929757,69706108,140329802,149979291,191951522,49766078,9649489,97525340,1115297728,290309093,280659604,1]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR49,qR38,qR43,qR45,qR66,qR67,qR145,qR148],[82957406,290309093,181085418,39156155,45028551,208911167,64934280,59297570,116442894,48247445,48247445,177660662,96494890,104326121,1863086304,96494890,10]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR1,qR21,qR22,qR49,qR42,qR43,qR45,qR66,qR67,qR73,qR95,qR148],[11297644,30531861,12104735,3589143,19390165,6493428,5929757,8642386,12329503,2680014,8760356,9649489,5929757,138278176,24659006,15009517,1]⟩,
 ⟨[qR46,qR45,qR74,qR75],[1,1,1,2]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR1,qR21,qR22,qR49,qR42,qR53,qR43,qR66,qR67,qR50,qR74,qR76,qR148],[11297644,30531861,12104735,3589143,19390165,6493428,5929757,8642386,12329503,2680014,9649489,8760356,5929757,138278176,24659006,5360028,19298978,1]⟩,
 ⟨[qR77,qR18,qR78,qR41,qR8,qR22,qR43,qR79,qR66,qR80],[2,9,1,1,2,4,2,5,1,64]⟩,
 ⟨[qR4,qR5,qR8,qR1,qR28,qR49,qR2,qR42,qR55,qR45,qR60,qR81,qR16,qR57,qR82,qR83,qR148],[128127628,82687357,17156695,19185172,25962498,79765790,6198316,60466812,62285070,19298978,159531580,140232602,23719028,396692224,53011391,415399968,2]⟩,
 ⟨[qR77,qR18,qR8,qR1,qR84,qR22,qR49,qR2,qR42,qR55,qR85,qR67,qR60,qR81,qR16,qR57,qR86],[1,7,1,10,5,2,3,10,3,3,5,32,6,6,10,640,8]⟩,
 ⟨[qR77,qR18,qR78,qR41,qR8,qR58,qR22,qR10,qR79,qR66,qR67,qR59],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[qR18,qR20,qR21,qR37,qR55,qR24,qR26,qR48],[1,1,1,2,1,2,3,4]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR1,qR21,qR22,qR49,qR42,qR43,qR45,qR66,qR67,qR81,qR50,qR148],[11297644,30531861,12104735,3589143,19390165,6493428,5929757,8642386,12329503,2680014,8760356,9649489,5929757,138278176,15009517,24659006,1]⟩]=true:=by decide +kernel
private theorem ok30:FQ.allOk 21 [
 ⟨[qR77,qR18,qR78,qR8,qR21,qR22,qR43,qR79,qR66,qR24,qR80],[2,9,1,2,1,4,2,5,1,2,64]⟩,
 ⟨[qR4,qR5,qR1,qR28,qR49,qR2,qR42,qR45,qR60,qR81,qR27,qR62,qR57,qR87,qR14,qR83,qR148],[50077974,49922026,9592586,30137944,57039590,3099158,47390101,9649489,114079180,104429691,48299230,11859514,198346112,52240738,65455925,482207104,1]⟩,
 ⟨[qR21,qR24,qR33],[1,2,1]⟩,
 ⟨[qR5,qR18,qR8,qR1,qR84,qR22,qR49,qR2,qR45,qR85,qR67,qR60,qR81,qR27,qR62,qR57,qR88,qR148],[24883039,34700023,25038987,14968332,2687873,19940030,9649489,8474904,9649489,2687873,319040480,19298978,9649489,909129,17235260,542393856,25564096,1]⟩,
 ⟨[qR77,qR18,qR78,qR8,qR58,qR21,qR22,qR10,qR79,qR66,qR67,qR24,qR59],[2,9,1,2,2,1,4,2,5,1,64,2,128]⟩,
 ⟨[qR5,qR18,qR36,qR8,qR20,qR1,qR21,qR22,qR37,qR38,qR43,qR45,qR66,qR67,qR63,qR48,qR148],[290309093,181085418,205070967,208911167,82957406,64934280,187283527,116442894,117667367,48247445,177660662,96494890,104326121,1863086304,255971914,235334734,10]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR1,qR21,qR22,qR49,qR42,qR43,qR45,qR66,qR67,qR81,qR27,qR50,qR148],[11297644,30531861,12104735,19390165,6493428,5929757,8642386,12329503,2680014,8760356,9649489,5929757,138278176,15009517,3589143,24659006,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR1,qR21,qR28,qR37,qR38,qR43,qR45,qR66,qR89,qR90,qR91,qR48,qR148],[49922026,175318576,8092521,73971517,6493428,5929757,30137944,65231157,74880646,8760356,9649489,5929757,58170495,482207104,140111803,130462314,1]⟩,
 ⟨[qR5,qR52,qR1,qR21,qR28,qR49,qR2,qR38,qR55,qR45,qR66,qR92,qR90,qR57,qR14,qR91,qR50,qR148],[49922026,11008754,44269468,5929757,30137944,4573437,37776040,5076052,8092521,9649489,5929757,11634099,482207104,2417666560,57363404,502615,9146874,1]⟩,
 ⟨[qR5,qR36,qR20,qR1,qR21,qR28,qR2,qR42,qR55,qR45,qR85,qR92,qR90,qR57,qR14,qR95,qR148],[49922026,2711557,22867185,71710090,5929757,30137944,65216662,36084881,8092521,9649489,16937428,7060662,482207104,4173866368,57363404,81819251,1]⟩,
 ⟨[qR4,qR5,qR36,qR20,qR1,qR21,qR28,qR2,qR38,qR45,qR85,qR89,qR90,qR57,qR31,qR33,qR148],[154164887,599064312,104884320,28948467,533244076,71157084,361655328,455322940,57896934,115793868,209066522,417822334,5786485248,29140668160,885818236,251275139,12]⟩,
 ⟨[qR5,qR18,qR36,qR8,qR9,qR20,qR21,qR22,qR37,qR10,qR38,qR45,qR66,qR89,qR59,qR39,qR120,qR148],[266065189,235049440,118031199,133311019,68570851,9067712,47438056,25518486,48108319,51947424,38597956,77195912,38370344,56363191,3324635136,96216638,408295776,8]⟩]=true:=by decide +kernel
private theorem ok31:FQ.allOk 21 [
 ⟨[qR5,qR18,qR78,qR36,qR20,qR21,qR28,qR37,qR10,qR38,qR45,qR66,qR89,qR59,qR39,qR122,qR121,qR148],[49922026,170784720,8092521,72838053,1133464,5929757,30137944,64097693,6493428,71480254,9649489,4796293,57037031,415579392,128195386,482207104,133311019,1]⟩,
 ⟨[qR5,qR78,qR36,qR9,qR20,qR1,qR21,qR28,qR37,qR2,qR42,qR45,qR85,qR39,qR122,qR123,qR124,qR148],[49922026,65455925,73164426,57363404,58170495,114074062,5929757,30137944,64424066,107580634,99630839,9649489,52240738,128848132,482207104,6885160576,208911167,1]⟩,
 ⟨[qR5,qR18,qR36,qR8,qR9,qR20,qR1,qR21,qR37,qR10,qR38,qR45,qR66,qR89,qR39,qR125,qR148],[69706108,67268522,34824151,30137944,13952902,6520009,8506162,11859514,17343431,4480694,9649489,19298978,5339505,19407149,34686862,286764416,2]⟩,
 ⟨[qR4,qR5,qR36,qR41,qR8,qR21,qR37,qR10,qR38,qR45,qR66,qR89,qR92,qR59,qR96,qR48,qR148],[13038134,418236648,39261998,70679278,180827664,71157084,18658524,77921136,134452392,115793868,141836362,15540111,42140423,4986952704,153110916,37317048,12]⟩,
 ⟨[qR4,qR5,qR18,qR41,qR8,qR1,qR21,qR49,qR10,qR38,qR45,qR66,qR89,qR92,qR59,qR50,qR148],[25283360,139412216,40562272,2622444,60275888,17012324,23719028,19298978,8961388,19298978,38597956,26341472,15320605,7831231,573528832,38597956,4]⟩,
 ⟨[qR4,qR5,qR78,qR36,qR8,qR20,qR21,qR28,qR10,qR116,qR42,qR45,qR85,qR90,qR59,qR97,qR117,qR148],[36181418,42861364,37213277,8740360,7060662,36988509,5929757,16016620,6493428,71710090,64327529,9649489,31058752,256265920,415579392,138304547,2294722880,1]⟩,
 ⟨[qR46,qR45,qR97,qR51],[1,1,1,2]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR41,qR8,qR1,qR21,qR22,qR49,qR118,qR53,qR66,qR60,qR98,qR119,qR56,qR148],[51128192,149979291,71243731,4545645,8040042,99630839,32467140,29648785,48571958,48247445,59881864,48247445,37688827,96494890,777151328,1916219648,96494890,5]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR1,qR21,qR28,qR49,qR38,qR45,qR66,qR89,qR92,qR60,qR99,qR148],[49090567,285545473,76748320,3716500,113830735,51947424,47438056,13442082,38597956,38597956,77195912,47438056,36268195,17520712,77195912,215073312,8]⟩,
 ⟨[qR0,qR1,qR2,qR3],[1,1,1,64]⟩,
 ⟨[qR4,qR5,qR6,qR7,qR8,qR9,qR10,qR11,qR12,qR13,qR14,qR15,qR16,qR150],[1049057,37717889,1484995,9604579,14050317,10099577,6517487,10099577,10079672,7497531,8526746,417119168,10653042,1]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR19,qR20,qR0,qR21,qR22,qR10,qR23,qR13,qR15,qR24,qR25,qR150],[3227318,33856365,6919350,17911841,3366526,1683263,19905,11782840,6238053,6517487,10099577,7497531,417119168,12912638,99808848,1]⟩]=true:=by decide +kernel
private theorem ok32:FQ.allOk 21 [
 ⟨[qR5,qR8,qR19,qR20,qR21,qR28,qR10,qR11,qR12,qR100,qR29,qR13,qR14,qR15,qR30,qR150],[46769003,4999203,553465,5326521,5326521,19587223,6517487,10099577,10079672,3229001,31867338,4268530,44731202,417119168,313395568,1]⟩,
 ⟨[qR31,qR14],[1,1]⟩,
 ⟨[qR0,qR1,qR2,qR3],[1,1,1,64]⟩,
 ⟨[qR4,qR5,qR8,qR20,qR21,qR10,qR11,qR12,qR32,qR33,qR26,qR34,qR35,qR15,qR150],[27192753,73950783,29585629,10099577,10653042,13034974,20199154,20159344,11113512,553465,14995062,34204220,13510067,834238336,2]⟩,
 ⟨[qR7,qR36,qR37,qR38,qR39,qR40],[1,1,1,1,2,2]⟩,
 ⟨[qR5,qR18,qR36,qR41,qR8,qR20,qR1,qR21,qR22,qR37,qR46,qR23,qR43,qR39,qR25,qR51,qR150],[56848673,57294928,38768391,30231331,46687739,3088110,13034974,10653042,34204220,23773329,17597109,37796263,30671893,47546658,547267520,35194218,2]⟩,
 ⟨[qR5,qR18,qR36,qR41,qR8,qR20,qR1,qR21,qR22,qR37,qR42,qR53,qR23,qR39,qR25,qR44,qR56,qR150],[100608956,24598606,42816640,30011050,54695662,35304058,19552461,15979563,20634437,20324047,30671893,19612176,10686555,40648094,330150992,61343786,39224352,3]⟩,
 ⟨[qR5,qR78,qR36,qR8,qR20,qR1,qR21,qR28,qR37,qR38,qR23,qR45,qR29,qR14,qR39,qR30,qR150],[47028979,3488977,7757507,4739227,1764336,6517487,5326521,20107175,259976,3268696,3562185,6537392,40477981,42282129,519952,321714800,1]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR46,qR23,qR43,qR25,qR47,qR48,qR150],[3088110,56848673,57294928,32592171,27143221,46687739,13034974,10653042,34204220,17597109,17597109,37796263,30671893,547267520,35194218,35194218,2]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR19,qR1,qR21,qR22,qR49,qR23,qR43,qR25,qR50,qR150],[7409758,31357188,16916058,1631828,4773056,20411018,5865703,6517487,5326521,11236407,5865703,10099577,6537392,179782512,11731406,1]⟩,
 ⟨[qR18,qR41,qR37,qR38,qR46,qR23,qR43,qR55,qR29,qR26,qR51,qR48,qR40],[1,1,2,1,1,1,1,1,1,3,2,4,2]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR1,qR21,qR22,qR49,qR42,qR53,qR23,qR43,qR60,qR25,qR54,qR44,qR150],[31775386,98844620,31655950,18969796,56459998,19552461,15979563,24163109,41462389,27143221,14319168,15979563,5293008,82924778,386609744,28638336,54286442,3]⟩]=true:=by decide +kernel
private theorem ok33:FQ.allOk 21 [
 ⟨[qR4,qR5,qR18,qR52,qR8,qR19,qR1,qR21,qR22,qR49,qR53,qR23,qR43,qR25,qR54,qR50,qR150],[31775386,98844620,31655950,18969796,56459998,27143221,19552461,15979563,24163109,41462389,14319168,15979563,5293008,386609744,28638336,82924778,3]⟩,
 ⟨[qR5,qR6,qR8,qR9,qR1,qR22,qR2,qR53,qR55,qR14,qR25,qR26,qR56,qR16,qR57,qR150],[47322468,37796263,4445738,10099577,10079672,17102110,3562185,10099577,8555522,38389540,273633760,16053053,20199154,10653042,227979840,1]⟩,
 ⟨[qR4,qR5,qR6,qR41,qR8,qR58,qR22,qR10,qR23,qR14,qR25,qR26,qR16,qR59,qR150],[1544055,37222891,17597109,10099577,14545315,19905,17102110,6537392,10099577,6546754,273633760,7497531,10653042,418393088,1]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR19,qR20,qR1,qR21,qR22,qR23,qR43,qR25,qR26,qR24,qR150],[8953813,62714376,33832116,40822036,11731406,5865703,13034974,26064857,22472814,20199154,13074784,359565024,14995062,30823630,2]⟩,
 ⟨[qR4,qR5,qR6,qR19,qR1,qR49,qR2,qR53,qR14,qR60,qR54,qR27,qR16,qR57,qR35,qR150],[18646165,51768206,29585629,17102110,10079672,27201687,3562185,10099577,64728014,54403374,20199154,19704156,10653042,227979840,21547848,1]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR1,qR22,qR49,qR2,qR53,qR60,qR25,qR54,qR27,qR16,qR57,qR61,qR150],[3088110,56848673,57294928,46687739,20159344,34204220,20199154,7124370,20199154,40398308,547267520,40398308,5204092,21306084,455959680,37796263,2]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR19,qR58,qR22,qR49,qR10,qR23,qR60,qR25,qR16,qR59,qR150],[7409758,31357188,16916058,1631828,10099577,20411018,5865703,19905,11236407,5865703,6537392,10099577,11731406,179782512,10653042,418393088,1]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR8,qR19,qR1,qR21,qR22,qR46,qR23,qR43,qR25,qR24,qR51,qR150],[25317384,150920237,108043102,37487655,107920793,17597109,32587435,68094994,67913441,17597109,68094994,50284069,1086615056,82924778,35194218,5]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR19,qR1,qR21,qR22,qR49,qR53,qR23,qR43,qR60,qR25,qR27,qR56,qR150],[31775386,98844620,31655950,56459998,27143221,19552461,15979563,24163109,41462389,14319168,15979563,5293008,82924778,386609744,18969796,28638336,3]⟩,
 ⟨[qR5,qR78,qR36,qR8,qR20,qR1,qR21,qR28,qR38,qR23,qR43,qR45,qR29,qR14,qR30,qR150],[140307009,9687003,22492593,14997609,4773056,19552461,15979563,58761669,9546112,11206507,519952,19092224,119614111,124506603,940186704,3]⟩,
 ⟨[qR4,qR5,qR36,qR8,qR1,qR21,qR22,qR23,qR43,qR31,qR64,qR65,qR25,qR150],[7409758,31357188,7497531,20411018,6517487,5326521,11236407,10099577,6537392,16916058,4773056,5865703,179782512,1]⟩,
 ⟨[qR5,qR78,qR36,qR8,qR20,qR1,qR21,qR28,qR38,qR23,qR45,qR29,qR32,qR33,qR30,qR150],[47028979,3358989,7497531,4739227,1634348,6517487,5326521,20107175,3268696,3562185,6537392,40477981,42412117,129988,321714800,1]⟩]=true:=by decide +kernel
private theorem ok34:FQ.allOk 21 [
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR39,qR68,qR150],[197649428,213722386,98844620,51768206,6517487,5326521,73950783,150920237,161019814,204780097,55304618,10099577,104171141,1183212528,301840474,311940051,1]⟩,
 ⟨[qR5,qR36,qR8,qR9,qR20,qR1,qR21,qR37,qR2,qR42,qR55,qR45,qR85,qR39,qR69,qR57,qR150],[73950783,30764084,29585629,24242733,24163109,47179478,10653042,4655510,34144504,47714287,11113512,20199154,13510067,9311020,115627728,2185248256,2]⟩,
 ⟨[qR77,qR18,qR78,qR41,qR8,qR58,qR22,qR10,qR79,qR66,qR67,qR59],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR70,qR48,qR150],[197649428,213722386,98844620,51768206,6517487,5326521,73950783,150920237,161019814,204780097,55304618,10099577,104171141,1183212528,311940051,301840474,1]⟩,
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR71,qR72,qR150],[197649428,213722386,98844620,51768206,6517487,5326521,73950783,150920237,161019814,204780097,55304618,10099577,104171141,1183212528,311940051,301840474,1]⟩,
 ⟨[qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR37,qR38,qR43,qR55,qR45,qR66,qR67,qR91,qR144,qR150],[197649428,213722386,98844620,51768206,6517487,5326521,73950783,150920237,161019814,204780097,55304618,10099577,104171141,1183212528,311940051,301840474,1]⟩,
 ⟨[qR4,qR5,qR18,qR36,qR41,qR8,qR1,qR21,qR22,qR49,qR38,qR43,qR45,qR66,qR67,qR145,qR150],[70833922,311940051,175687896,24477425,52626047,205742009,65174870,53265210,115627728,50497885,50497885,176160664,100995770,105891257,1850043648,100995770,10]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR41,qR8,qR1,qR22,qR49,qR42,qR45,qR66,qR67,qR73,qR95,qR16,qR150],[77732486,204780097,34948472,73393877,10686555,105829139,39104922,34144504,118379063,57781601,60597462,10686555,546312064,236758126,176160664,63918252,6]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR1,qR21,qR22,qR49,qR38,qR43,qR45,qR66,qR67,qR73,qR95,qR24,qR150],[40312446,158417768,78052978,100423262,32587435,45602401,52918379,37487655,13010230,73393877,50497885,45602401,846694064,74975310,24477425,37939592,5]⟩,
 ⟨[qR46,qR45,qR74,qR75],[1,1,1,2]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR41,qR8,qR1,qR22,qR49,qR42,qR53,qR66,qR67,qR50,qR74,qR76,qR16,qR150],[77732486,204780097,34948472,73393877,10686555,105829139,39104922,34144504,118379063,57781601,60597462,10686555,546312064,236758126,115563202,121194924,63918252,6]⟩,
 ⟨[qR4,qR5,qR18,qR8,qR1,qR21,qR22,qR49,qR38,qR53,qR43,qR66,qR67,qR70,qR50,qR76,qR24,qR150],[40312446,158417768,78052978,100423262,32587435,45602401,52918379,37487655,13010230,50497885,73393877,45602401,846694064,26020460,74975310,100995770,37939592,5]⟩]=true:=by decide +kernel
private theorem ok35:FQ.allOk 21 [
 ⟨[qR77,qR18,qR78,qR41,qR8,qR22,qR43,qR79,qR66,qR80],[2,9,1,1,2,4,2,5,1,64]⟩,
 ⟨[qR4,qR5,qR8,qR1,qR28,qR49,qR2,qR42,qR55,qR45,qR60,qR81,qR16,qR57,qR82,qR83,qR150],[133290242,88098183,15438229,20159344,28294800,82698174,7124370,62499020,67703112,20199154,165396348,145197194,21306084,455959680,55952267,452716800,2]⟩,
 ⟨[qR77,qR18,qR8,qR1,qR84,qR22,qR49,qR2,qR42,qR55,qR85,qR67,qR60,qR81,qR16,qR57,qR86],[1,7,1,10,5,2,3,10,3,3,5,32,6,6,10,640,8]⟩,
 ⟨[qR77,qR18,qR78,qR41,qR8,qR58,qR22,qR10,qR79,qR66,qR67,qR59],[2,9,1,1,2,2,4,2,5,1,64,128]⟩,
 ⟨[qR18,qR20,qR21,qR37,qR55,qR24,qR26,qR48],[1,1,1,2,1,2,3,4]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR1,qR21,qR22,qR49,qR42,qR43,qR45,qR66,qR67,qR81,qR50,qR150],[31775386,98844620,31655950,18969796,56459998,19552461,15979563,24163109,41462389,11163658,21272571,30298731,15979563,386609744,52626047,82924778,3]⟩,
 ⟨[qR77,qR18,qR78,qR8,qR21,qR22,qR43,qR79,qR66,qR24,qR80],[2,9,1,2,1,4,2,5,1,2,64]⟩,
 ⟨[qR4,qR5,qR1,qR28,qR49,qR2,qR42,qR45,qR60,qR81,qR27,qR62,qR57,qR87,qR14,qR83,qR150],[48231794,51768206,10079672,29585629,56787316,3562185,46687739,10099577,113574632,103475055,49289785,10653042,227979840,51133477,64728014,473370064,1]⟩,
 ⟨[qR21,qR24,qR33],[1,2,1]⟩,
 ⟨[qR5,qR18,qR8,qR1,qR84,qR22,qR49,qR2,qR45,qR85,qR67,qR60,qR81,qR27,qR62,qR57,qR88,qR150],[27652309,31735574,24115897,13167782,1544055,18646165,10099577,6650295,10099577,1544055,298338640,20199154,10099577,2602046,13741152,425618880,22758269,1]⟩,
 ⟨[qR77,qR18,qR78,qR8,qR58,qR21,qR22,qR10,qR79,qR66,qR67,qR24,qR59],[2,9,1,2,2,1,4,2,5,1,64,2,128]⟩,
 ⟨[qR5,qR18,qR36,qR8,qR20,qR1,qR21,qR22,qR37,qR38,qR43,qR45,qR66,qR67,qR63,qR48,qR150],[311940051,175687896,166145269,205742009,70833922,65174870,176725179,115627728,91169959,50497885,176160664,100995770,105891257,1850043648,246919938,182339918,10]⟩]=true:=by decide +kernel
private theorem ok36:FQ.allOk 21 [
 ⟨[qR4,qR5,qR18,qR8,qR1,qR21,qR22,qR49,qR42,qR43,qR45,qR66,qR67,qR81,qR27,qR50,qR150],[31775386,98844620,31655950,56459998,19552461,15979563,24163109,41462389,11163658,21272571,30298731,15979563,386609744,52626047,18969796,82924778,3]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR1,qR21,qR28,qR37,qR38,qR43,qR45,qR66,qR89,qR90,qR91,qR48,qR150],[51768206,169340182,8228204,68956732,6517487,5326521,29585629,61459201,71558778,7090857,10099577,5326521,56459998,473370064,133017979,122918402,1]⟩,
 ⟨[qR5,qR52,qR1,qR21,qR28,qR2,qR38,qR55,qR45,qR66,qR89,qR92,qR90,qR57,qR14,qR146,qR150],[310609236,28563992,242396584,31959126,177513774,203291662,60597462,49369224,60597462,31959126,31463983,61459201,2840220384,13010666368,213142928,60597462,6]⟩,
 ⟨[qR46,qR45,qR147,qR93],[1,1,1,2]⟩,
 ⟨[qR5,qR52,qR1,qR21,qR28,qR49,qR2,qR38,qR53,qR55,qR66,qR92,qR90,qR57,qR14,qR91,qR50,qR94,qR150],[258841030,65755304,222973142,26632605,147928145,31463983,190385707,19033902,50497885,41141020,26632605,56459998,2366850320,12184685248,282499050,38067804,62927966,100995770,5]⟩,
 ⟨[qR5,qR36,qR20,qR1,qR21,qR28,qR2,qR42,qR55,qR45,qR85,qR92,qR90,qR57,qR14,qR95,qR150],[51768206,5727329,31463983,82351408,5326521,29585629,75833921,52828389,8228204,10099577,26137462,4999203,473370064,4853370944,56499810,115756355,1]⟩,
 ⟨[qR4,qR5,qR36,qR20,qR1,qR21,qR28,qR2,qR38,qR45,qR85,qR89,qR90,qR57,qR31,qR33,qR150],[136998779,621218472,89970372,30298731,525191476,63918252,355027548,446981632,60597462,121194924,202117706,411484018,5680440768,28606824448,869199904,235737227,12]⟩,
 ⟨[qR5,qR18,qR36,qR8,qR9,qR20,qR21,qR22,qR37,qR10,qR38,qR45,qR66,qR89,qR59,qR39,qR120,qR150],[282847779,229338952,89641137,131297869,65472237,2293480,42612168,25910706,29660889,52139896,40398308,80796616,40318688,55492897,3336953344,59321778,414571296,8]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR20,qR21,qR28,qR37,qR10,qR38,qR45,qR66,qR89,qR59,qR39,qR122,qR121,qR150],[51768206,168193442,8228204,68670047,286685,5326521,29585629,61172516,6517487,70698723,10099577,5039836,56173313,417119168,122345032,473370064,131297869,1]⟩,
 ⟨[qR5,qR78,qR36,qR9,qR20,qR1,qR21,qR28,qR37,qR2,qR42,qR45,qR85,qR39,qR122,qR123,qR124,qR150],[51768206,64728014,68996544,56499810,56459998,112346626,5326521,29585629,61499013,105829139,97821216,10099577,51133477,122998026,473370064,6773064896,205742009,1]⟩,
 ⟨[qR5,qR18,qR36,qR8,qR9,qR20,qR1,qR21,qR37,qR10,qR38,qR45,qR66,qR89,qR39,qR125,qR150],[73950783,65971640,27808348,29585629,13129221,4891821,8636902,10653042,12813286,4398072,10099577,20199154,5761221,19271288,25626572,281476608,2]⟩,
 ⟨[qR4,qR5,qR18,qR41,qR8,qR21,qR22,qR49,qR10,qR38,qR45,qR66,qR89,qR92,qR59,qR60,qR120,qR150],[48183777,282847779,111847312,17288460,131297869,42612168,25910706,40398308,52139896,40398308,80796616,59900628,26119987,9790970,3336953344,80796616,414571296,8]⟩]=true:=by decide +kernel
private theorem ok37:FQ.allOk 21 [
 ⟨[qR5,qR18,qR78,qR36,qR21,qR28,qR37,qR10,qR38,qR45,qR66,qR89,qR92,qR59,qR96,qR48,qR122,qR150],[103536412,332946664,16456408,135619984,10653042,59171258,121198292,13034974,141397446,20199154,10653042,111486571,286685,834238336,262595738,242396584,946740128,2]⟩,
 ⟨[qR4,qR5,qR18,qR41,qR8,qR1,qR21,qR49,qR10,qR38,qR45,qR66,qR89,qR92,qR59,qR50,qR150],[26251114,147901566,73197460,7328,59171258,17273804,21306084,20199154,8796144,20199154,40398308,21313412,23856121,4895485,562953216,40398308,4]⟩,
 ⟨[qR4,qR5,qR78,qR36,qR8,qR20,qR21,qR28,qR10,qR116,qR42,qR45,qR85,qR90,qR59,qR97,qR117,qR150],[41502201,46769003,44731202,7497531,4999203,41462389,5326521,19587223,6517487,82351408,72825201,10099577,36135868,313395568,417119168,155749979,2635245056,1]⟩,
 ⟨[qR46,qR45,qR97,qR51],[1,1,1,2]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR41,qR8,qR1,qR21,qR22,qR49,qR118,qR53,qR66,qR60,qR98,qR119,qR56,qR150],[45516538,161019814,67644794,13010230,11163658,97821216,32587435,26632605,47714287,50497885,57781601,50497885,37796263,100995770,763428592,1849011232,100995770,5]⟩,
 ⟨[qR4,qR5,qR18,qR52,qR8,qR1,qR21,qR28,qR49,qR38,qR45,qR66,qR89,qR92,qR60,qR99,qR150],[22959888,151200120,55649140,4390744,55872704,26069948,21306084,6597108,20199154,20199154,40398308,21306084,22767595,7090857,40398308,105553728,4]⟩,
 ⟨[qR0,qR1,qR2,qR3],[1,1,1,64]⟩,
 ⟨[qR41,qR84,qR151],[1,1,2]⟩,
 ⟨[qR6,qR36,qR41,qR22,qR37,qR38,qR152,qR100,qR153,qR48,qR40,qR106],[1,1,1,1,2,2,1,1,2,4,4,16]⟩,
 ⟨[qR5,qR126,qR0,qR28,qR37,qR10,qR38,qR152,qR154,qR127,qR13,qR14,qR15,qR155,qR153,qR48,qR40,qR103,qR108,qR156],[335384660,11661639,42683195,91017104,400876071,35730115,400876071,191691805,191691805,500000000,371721971,325075415,2286727360,500000000,383383610,801752142,801752142,277076465,1456273664,5]⟩,
 ⟨[qR5,qR6,qR0,qR37,qR10,qR38,qR152,qR154,qR127,qR100,qR14,qR15,qR155,qR153,qR48,qR40,qR104,qR35,qR156],[67076932,27532732,8536639,21701913,7146023,21701913,38338361,38338361,100000000,15871093,65015083,457345472,100000000,76676722,43403826,43403826,21261429,60805629,1]⟩,
 ⟨[qR18,qR8,qR0,qR22,qR37,qR10,qR38,qR152,qR154,qR127,qR100,qR25,qR15,qR155,qR153,qR48,qR40,qR104,qR61,qR156],[203292645,67076932,8536639,106621132,128323045,7146023,128323045,38338361,38338361,100000000,122492225,1705938112,457345472,100000000,76676722,256646090,256646090,21261429,112892435,1]⟩]=true:=by decide +kernel
private theorem ok38:FQ.allOk 21 [
 ⟨[qR5,qR78,qR6,qR52,qR8,qR0,qR84,qR22,qR10,qR154,qR127,qR14,qR15,qR155,qR106,qR156],[61246112,11246112,32507540,5830820,5830820,8536639,38338361,16636448,7146023,38338361,100000000,30445691,457345472,23323278,266183168,1]⟩,
 ⟨[qR9,qR37,qR100,qR39],[1,1,1,2]⟩,
 ⟨[qR42,qR157,qR44,qR102],[1,1,2,4]⟩,
 ⟨[qR5,qR78,qR52,qR20,qR0,qR84,qR28,qR49,qR10,qR158,qR154,qR127,qR129,qR14,qR15,qR108,qR60,qR105,qR156],[67076932,30415293,23323278,13338361,8536639,50000000,27532732,17492458,7146023,44169180,38338361,100000000,25000000,34599790,457345472,440523712,34984916,176676720,1]⟩,
 ⟨[qR5,qR78,qR6,qR52,qR8,qR0,qR84,qR22,qR10,qR154,qR127,qR14,qR15,qR155,qR106,qR156],[61246112,11246112,32507540,5830820,5830820,8536639,38338361,16636448,7146023,38338361,100000000,30445691,457345472,23323278,266183168,1]⟩,
 ⟨[qR5,qR78,qR52,qR19,qR0,qR84,qR28,qR49,qR10,qR154,qR127,qR129,qR14,qR15,qR50,qR108,qR16,qR156],[67076932,17076932,50000000,44169180,8536639,63338361,27532732,44169180,7146023,38338361,100000000,25000000,47938151,457345472,88338360,440523712,26676722,1]⟩,
 ⟨[qR5,qR18,qR78,qR52,qR8,qR19,qR0,qR84,qR22,qR49,qR10,qR154,qR127,qR25,qR15,qR50,qR24,qR156],[151230796,6185547,1230796,50000000,50000000,32507540,25609917,115015083,17401804,32507540,21438069,115015083,300000000,278428864,1372036416,65015080,69969834,3]⟩,
 ⟨[qR5,qR78,qR6,qR52,qR0,qR84,qR22,qR10,qR159,qR154,qR127,qR14,qR15,qR155,qR160,qR106,qR156],[67076932,14161522,47084590,5830820,8536639,41253771,19551858,7146023,2915410,38338361,100000000,50853561,457345472,17492458,5830820,312829728,1]⟩,
 ⟨[qR5,qR78,qR7,qR52,qR19,qR20,qR0,qR84,qR28,qR10,qR159,qR154,qR127,qR14,qR15,qR160,qR108,qR156],[67076932,5415293,17492458,5830820,76676722,38338361,8536639,50000000,27532732,7146023,50000000,38338361,100000000,59599790,457345472,100000000,440523712,1]⟩,
 ⟨[qR5,qR78,qR7,qR52,qR0,qR1,qR84,qR28,qR154,qR127,qR129,qR29,qR14,qR30,qR156],[67076932,17076932,17492458,5830820,15682662,7146023,50000000,27532732,38338361,100000000,11661639,26676722,47938151,440523712,1]⟩,
 ⟨[qR31,qR14],[1,1]⟩,
 ⟨[qR0,qR1,qR2,qR3],[1,1,1,64]⟩]=true:=by decide +kernel
private theorem ok39:FQ.allOk 21 [
 ⟨[qR4,qR5,qR52,qR0,qR84,qR10,qR152,qR154,qR127,qR32,qR64,qR149,qR35,qR15,qR161,qR156],[32923068,67076932,5830820,8536639,50000000,7146023,16636448,38338361,100000000,65015083,28298087,13766366,25337350,457345472,33272896,1]⟩,
 ⟨[qR31,qR14],[1,1]⟩,
 ⟨[qR159,qR33,qR34,qR162,qR163],[1,1,1,2,1]⟩,
 ⟨[qR4,qR5,qR52,qR0,qR84,qR10,qR159,qR154,qR127,qR32,qR33,qR34,qR15,qR162,qR164,qR156],[32923068,67076932,5830820,8536639,50000000,7146023,50000000,38338361,100000000,65015083,38338361,66636448,457345472,100000000,27532732,1]⟩,
 ⟨[qR4,qR5,qR52,qR20,qR0,qR84,qR10,qR158,qR154,qR127,qR32,qR64,qR149,qR35,qR15,qR105,qR156],[24604844,67076932,5830820,8318224,8536639,50000000,7146023,16636448,38338361,100000000,65015083,19979863,13766366,8700902,457345472,66545792,1]⟩,
 ⟨[qR4,qR5,qR78,qR7,qR36,qR41,qR8,qR1,qR84,qR154,qR43,qR132,qR29,qR156],[6639053,53310566,9949619,7935546,94169180,11661639,13766366,7146023,50000000,38338361,15682662,100000000,8700902,1]⟩,
 ⟨[qR5,qR18,qR78,qR36,qR41,qR8,qR1,qR84,qR154,qR43,qR132,qR85,qR89,qR156],[159931698,80666885,9166342,282507540,34219561,41299098,21438069,150000000,115015083,45517274,300000000,765356,25337350,3]⟩]=true:=by decide +kernel
private theorem uBj9 {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0 ≤ 100000000*i-41852423*b-73778485*v+30609576*k+18914689*r-9897803*e-22842762*w+6800069*c-10492696*G+10590105*f+10590105*t-13776892*aa:=by
 by_contra! bad
 rcases p.br with zz|ll|hh
 ·exact Or.elim p.vt
   (fun a42 => Or.elim (uit gg)
    (fun a43 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok0 0 p.h15 p.h17 p.h25 a43)
    (fun a43 => Or.elim (udm aa)
     (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok0 1 p.h0 p.h2 p.h5 p.h6 p.h11 p.h12 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a44 bad)
     (fun a44 => Or.elim (udm q)
      (fun a45 => Or.elim (udm e)
       (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok0 2 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h15 p.h18 p.h21 p.h24 p.h33 a43 a44 a45 a46 bad)
       (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok0 3 p.h0 p.h2 p.h5 p.h11 p.h15 p.h18 p.h24 p.h33 zz.1.2.2.2.2.2.2.2 a42 a43 a44 a46 bad))
      (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok0 4 p.h0 p.h2 p.h11 p.h13 p.h14 p.h18 p.h20 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a45 bad))))
   (fun a42 => Or.elim zz.2.2.1
    (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok0 5 a42.1 a48)
    (fun a48 => Or.elim (uit gg)
     (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok0 6 p.h15 p.h17 p.h25 a51)
     (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok0 7 p.h0 p.h2 p.h11 p.h14 p.h18 p.h24 p.h30 zz.1.2.1 a42.2.1 a42.2.2.2.1 a48.1 a48.2.1 a48.2.2 a51 bad)))
 ·exact Or.elim p.vt
   (fun a40 => Or.elim (uit ff)
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (udm d)
      (fun a43 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok0 8 p.h6 p.h8 p.h23 p.h29 a41 a43)
      (fun a43 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok0 9 p.h2 p.h3 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h28 p.h33 ll.1 a41 a42 a43 bad))
     (fun a42 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok0 10 p.h2 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h20 p.h23 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a41 a42 bad))
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (u3E tt)
      (fun a43 => Or.elim (udm ff)
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok0 11 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a43 a44 bad)
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok1 0 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 a42 a44 bad))
      (fun a43 => Or.elim (udm e)
       (fun a44 => Or.elim (ure tt)
        (fun a45 => Or.elim (udm ff)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok1 1 p.h0 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a44 a45 a46 bad)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok1 2 p.h0 p.h2 p.h3 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a42 a43 a46 bad))
        (fun a45 => Or.elim (udm aa)
         (fun a46 => Or.elim (udm gg)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok1 3 p.h2 p.h5 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.2.1 a40 a42 a44 a45 a46 a47 bad)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok1 4 p.h0 p.h2 p.h5 p.h9 p.h11 p.h16 p.h21 p.h24 p.h33 a40 a42 a44 a46 a47 bad))
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok1 5 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a42 a44 a46 bad)))
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (udm w)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok1 6 p.h0 p.h2 p.h5 p.h13 p.h17 p.h22 p.h25 p.h31 a40 a41 a43 a44 a45 a46 a47 bad)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok1 7 p.h0 p.h2 p.h3 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 a41 a42 a43 a44 a45 a46 a47 bad))
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok1 8 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h22 p.h24 p.h33 a41 a42 a45 a46 bad))
        (fun a45 => Or.elim (ure tt)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok1 9 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 a42 a45 a46 bad)
         (fun a46 => Or.elim (uj8 aa)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok1 10 p.h0 p.h2 p.h3 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 a41 a42 a44 a46 a47 bad)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok1 11 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a42 a47 bad))))))
     (fun a42 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok2 0 p.h0 p.h2 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a42 bad)))
   (fun a40 => Or.elim (udm q)
    (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok2 1 p.h0 p.h2 p.h8 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 a40.1 a40.2.2.1 a40.2.2.2.2.2 a46 bad)
    (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok2 2 p.h0 p.h2 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40.2.1 a40.2.2.2.1 a46 bad))
 ·exact Or.elim (uoF q)
   (fun a44 => Or.elim (uit ff)
    (fun a45 => Or.elim (u3D d)
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok2 3 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad)
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok2 4 p.h2 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h21 p.h23 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad))
    (fun a45 => Or.elim (u3C d)
     (fun a46 => Or.elim (udm ff)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok2 5 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 bad)
      (fun a47 => Or.elim (uAPh d)
       (fun a48 => Or.elim (uj8 ff)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok2 6 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 a49 bad)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok2 7 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 bad))
       (fun a48 => Or.elim (uAPm tt)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok2 8 p.h32 hh.2.2.2.2.1 a48 a49)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok2 9 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 p.h31 hh.1 hh.2.2.2.2.2.2.1 a44 a47 a48 a49 bad))))
     (fun a46 => Or.elim (udm aa)
      (fun a47 => Or.elim (udm gg)
       (fun a48 => Or.elim (uAPk w)
        (fun a49 => Or.elim (uj8 q)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok2 10 p.h1 p.h3 p.h4 p.h9 p.h11 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a50)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok2 11 p.h0 p.h2 p.h11 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 a45 a46 a47 a48 a49 a50 bad))
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok3 0 p.h1 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a47 a48 a49))
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok3 1 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48))
      (fun a47 => Or.elim (udm e)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok3 2 p.h3 p.h14 p.h18 p.h23 hh.2.2.2.1 a47 a48 a49)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok3 3 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad))
       (fun a48 => Or.elim (uj8 aa)
        (fun a49 => Or.elim p.vt
         (fun a50 => Or.elim (udm gg)
          (fun a51 => Or.elim (uAPl w)
           (fun a52 => Or.elim (uj8 q)
            (fun a53 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok3 4 p.h1 p.h3 p.h4 p.h11 p.h18 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a53)
            (fun a53 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok3 5 p.h0 p.h2 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.2.1 a45 a46 a48 a49 a50 a51 a52 a53 bad))
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok3 6 p.h3 p.h8 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a49 a51 a52 bad))
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok3 7 p.h1 p.h3 p.h4 p.h11 p.h16 p.h18 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a51))
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok3 8 p.h18 a47 a50.2.2.2.1))
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok3 9 p.h0 p.h2 p.h3 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 bad))))))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => Or.elim p.vt
     (fun a46 => Or.elim (u5a d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok3 10 p.h2 p.h3 p.h4 p.h8 p.h17 p.h18 p.h20 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a47 a48 bad)
       (fun a48 => Or.elim (uAmP tt)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok3 11 p.h2 p.h7 p.h17 p.h18 p.h20 p.h25 p.h29 p.h32 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a49 bad)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok4 0 p.h2 p.h7 p.h17 p.h18 p.h20 p.h22 p.h25 p.h29 p.h31 hh.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 a48 a49 bad)))
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok4 1 p.h2 p.h7 p.h14 p.h17 p.h18 p.h20 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad))
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok4 2 p.h0 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a45 a46.1 a46.2.2.2.1 bad))
    (fun a45 => Or.elim (uit ff)
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok4 3 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 bad)
     (fun a46 => Or.elim (uAPi d)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok4 4 p.h0 p.h2 p.h8 p.h9 p.h11 p.h17 p.h18 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a47 bad)
      (fun a47 => Or.elim (uACF q)
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok4 5 p.h0 p.h2 p.h3 p.h7 p.h11 p.h14 p.h18 p.h21 p.h22 p.h24 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a45 a46 a47 a48 bad)
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok4 6 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h20 p.h22 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 a48 bad)))))
theorem PointEven74.cut0 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0≤t ∧ t%2=0 ∧ a+G-w-f≤t+1 ∧ (G=0 ∨ (r-f)/2-(r-f)/2%2≤t)):
 0 ≤ 100000000*i-41852423*b-73778485*v+30609576*k+18914689*r-9897803*e-22842762*w+6800069*c-10492696*G+10590105*f+10590105*t-13776892*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply uBj9
private theorem uBkA {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0 ≤ 100000000*i-54475607*b-88502303*v+32246323*k+18460210*r+6443582*e-19576194*w+6786479*c-18236899*G+18306049*f+18306049*t-24351248*aa:=by
 by_contra! bad
 rcases p.br with zz|ll|hh
 ·exact Or.elim p.vt
   (fun a42 => Or.elim (udm q)
    (fun a43 => Or.elim (uit gg)
     (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok4 7 p.h15 p.h17 p.h25 a44)
     (fun a44 => Or.elim (udm aa)
      (fun a45 => Or.elim (uit ff)
       (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok4 8 p.h12 p.h23 zz.1.2.2.2.2.2.1 a46)
       (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok4 9 p.h0 p.h2 p.h6 p.h7 p.h11 p.h21 p.h22 p.h24 p.h30 zz.1.2.1 a42 a43 a44 a45 a46 bad))
      (fun a45 => Or.elim (udm tt)
       (fun a46 => Or.elim (udm ff)
        (fun a47 => Or.elim (udm d)
         (fun a48 => Or.elim (udm i)
          (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok4 10 p.h2 p.h5 p.h15 p.h18 p.h23 p.h24 p.h29 p.h32 p.h33 zz.1.2.2.2.2.2.2.2 a42 a44 a45 a46 a47 a48 a49 bad)
          (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok4 11 p.h3 p.h11 p.h15 p.h18 p.h21 p.h23 p.h24 p.h29 p.h32 p.h33 zz.1.2.2.2.2.2.1 a43 a44 a45 a46 a47 a48 a49 bad))
         (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok5 0 p.h2 p.h4 p.h7 p.h11 p.h14 p.h18 p.h21 p.h24 p.h28 p.h30 zz.1.2.1 a42 a43 a44 a45 a48 bad))
        (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok5 1 p.h0 p.h2 p.h7 p.h11 p.h13 p.h18 p.h21 p.h22 p.h24 p.h30 p.h33 zz.1.2.1 a42 a43 a44 a47 bad))
       (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok5 2 p.h2 p.h4 p.h6 p.h7 p.h11 p.h13 p.h14 p.h18 p.h21 p.h24 p.h31 zz.1.2.1 a42 a43 a44 a46 bad))))
    (fun a43 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok5 3 p.h2 p.h4 p.h7 p.h11 p.h13 p.h14 p.h17 p.h18 p.h20 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.1 a42 a43 bad))
   (fun a42 => Or.elim zz.2.2.1
    (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok5 4 a42.1 a48)
    (fun a48 => Or.elim (uit gg)
     (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok5 5 p.h15 p.h17 p.h25 a51)
     (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok5 6 p.h0 p.h2 p.h7 p.h11 p.h14 p.h18 p.h24 p.h30 zz.1.2.1 a42.2.1 a42.2.2.2.1 a48.2.1 a48.2.2 a51 bad)))
 ·exact Or.elim p.vt
   (fun a40 => Or.elim (udm q)
    (fun a41 => Or.elim (ure tt)
     (fun a42 => Or.elim (udm ff)
      (fun a43 => Or.elim (udm i)
       (fun a44 => Or.elim (udm d)
        (fun a45 => Or.elim (udm e)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok5 7 p.h9 p.h23 p.h29 p.h32 p.h33 ll.1 ll.2.2.2.2.2 a42 a43 a44 a45 a46)
         (fun a46 => Or.elim (uit ff)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok5 8 p.h8 p.h12 p.h23 a44 a47)
          (fun a47 => Or.elim (u3E tt)
           (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok5 9 p.h8 p.h9 p.h23 p.h29 p.h32 p.h33 ll.1 ll.2.2.2.2.2 a43 a44 a45 a48)
           (fun a48 => Or.elim (udm aa)
            (fun a49 => Or.elim (udm gg)
             (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok5 10 p.h0 p.h2 p.h11 p.h13 p.h17 p.h21 p.h22 p.h25 p.h31 a40 a41 a46 a47 a48 a49 a50 bad)
             (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok5 11 p.h8 p.h9 p.h16 p.h23 p.h24 p.h29 p.h32 p.h33 ll.2.2.2.2.2 a42 a43 a44 a45 a50))
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok6 0 p.h8 p.h18 p.h23 p.h29 p.h32 p.h33 ll.1 ll.2.2.2.2.2 a42 a43 a44 a45 a49)))))
        (fun a45 => Or.elim (u3E tt)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok6 1 p.h2 p.h3 p.h9 p.h11 p.h12 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a41 a43 a44 a46 bad)
         (fun a46 => Or.elim (udm aa)
          (fun a47 => Or.elim (udm gg)
           (fun a48 => Or.elim (uj8 w)
            (fun a49 => Or.elim (uit q)
             (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok6 2 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a43 a44 a47 a50 bad)
             (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok6 3 p.h0 p.h2 p.h7 p.h9 p.h17 p.h20 p.h28 p.h32 p.h33 ll.1 a40 a42 a45 a47 a49 a50 bad))
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok6 4 p.h2 p.h3 p.h11 p.h12 p.h17 p.h21 p.h23 p.h25 p.h31 a41 a43 a44 a46 a47 a48 a49 bad))
           (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok6 5 p.h2 p.h3 p.h9 p.h11 p.h12 p.h16 p.h21 p.h23 p.h24 p.h32 p.h33 a41 a42 a43 a44 a47 a48 bad))
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok6 6 p.h2 p.h3 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a41 a42 a43 a44 a47 bad))))
       (fun a44 => Or.elim (uit ff)
        (fun a45 => Or.elim (uj8 d)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok6 7 p.h1 p.h3 p.h4 p.h8 p.h9 p.h11 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a41 a42 a45 a46)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok6 8 p.h2 p.h3 p.h9 p.h11 p.h12 p.h17 p.h18 p.h21 p.h28 p.h33 ll.1 ll.2.2.2.1 a41 a44 a46 bad))
        (fun a45 => Or.elim (u3E tt)
         (fun a46 => Or.elim (udm d)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok6 9 p.h1 p.h3 p.h4 p.h8 p.h9 p.h11 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a41 a43 a46 a47)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok6 10 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 p.h33 ll.1 ll.2.2.2.1 a41 a44 a45 a47 bad))
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok6 11 p.h2 p.h3 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 ll.2.2.2.1 a41 a44 a45 a46 bad))))
      (fun a43 => Or.elim (u3D tt)
       (fun a44 => Or.elim (uj8 ff)
        (fun a45 => Or.elim (udm i)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok7 0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a41 a44 a45 a46 bad)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok7 1 p.h2 p.h3 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 ll.2.2.2.1 a41 a43 a46 bad))
        (fun a45 => Or.elim (u3C tt)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok7 2 p.h2 p.h3 p.h7 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.2.1 a41 a46 bad)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok7 3 p.h0 p.h2 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a40 a41 a45 a46 bad)))
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (uj8 w)
          (fun a47 => Or.elim (uit q)
           (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok7 4 p.h2 p.h5 p.h7 p.h9 p.h11 p.h17 p.h21 p.h33 ll.1 ll.2.2.2.1 a40 a45 a48 bad)
           (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok7 5 p.h0 p.h2 p.h7 p.h13 p.h17 p.h20 p.h22 p.h25 p.h31 a40 a43 a44 a45 a46 a47 a48 bad))
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok7 6 p.h2 p.h3 p.h7 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.2.1 a41 a43 a44 a45 a46 a47 bad))
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok7 7 p.h2 p.h3 p.h7 p.h9 p.h11 p.h13 p.h16 p.h21 p.h24 p.h32 p.h33 ll.2.2.2.1 a41 a42 a45 a46 bad))
        (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok7 8 p.h2 p.h3 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 ll.2.2.2.1 a41 a43 a45 bad))))
     (fun a42 => Or.elim (udm aa)
      (fun a43 => Or.elim (udm gg)
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok7 9 p.h2 p.h4 p.h6 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.2.1 a40 a41 a42 a43 a44 bad)
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok7 10 p.h0 p.h2 p.h3 p.h6 p.h9 p.h11 p.h16 p.h21 p.h24 p.h33 ll.2.2.2.1 a41 a43 a44 bad))
      (fun a43 => Or.elim (udm ff)
       (fun a44 => Or.elim (udm i)
        (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok7 11 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h23 p.h33 ll.1 a41 a43 a44 a45 bad)
        (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok8 0 p.h2 p.h3 p.h6 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 ll.2.2.2.1 a41 a43 a45 bad))
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok8 1 p.h0 p.h2 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a40 a41 a42 a44 bad))))
    (fun a41 => Or.elim (udm gg)
     (fun a42 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok8 2 p.h2 p.h4 p.h11 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 p.h33 ll.2.2.2.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a41 a42 bad)
     (fun a42 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok8 3 p.h2 p.h4 p.h9 p.h11 p.h12 p.h17 p.h18 p.h24 p.h29 p.h33 ll.2.2.2.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a42 bad)))
   (fun a40 => Or.elim (udm q)
    (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok8 4 p.h0 p.h2 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 ll.2.2.2.1 a40.1 a40.2.2.1 a40.2.2.2.2.2 a46 bad)
    (fun a46 => Or.elim (udm gg)
     (fun a47 => Or.elim (uit ff)
      (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok8 5 p.h4 p.h8 p.h14 p.h23 a40.1 a40.2.2.1 a48)
      (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok8 6 p.h0 p.h2 p.h17 p.h18 p.h20 p.h22 p.h25 p.h29 p.h33 ll.2.2.2.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40.2.1 a40.2.2.2.1 a46 a47 a48 bad))
     (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok8 7 p.h2 p.h4 p.h11 p.h14 p.h17 p.h18 p.h24 p.h29 p.h33 ll.2.2.2.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40.2.1 a40.2.2.1 a47 bad)))
 ·exact Or.elim (uoF q)
   (fun a44 => Or.elim (u3D d)
    (fun a45 => Or.elim (udm i)
     (fun a46 => Or.elim (u3C d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok8 8 p.h1 p.h3 p.h8 p.h9 p.h11 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.2.2.2.1 a44 a46 a47 a48)
       (fun a48 => Or.elim (uAPh d)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok8 9 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h18 p.h21 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad)
        (fun a49 => Or.elim (uAPm tt)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok8 10 p.h32 hh.2.2.2.2.1 a49 a50)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok8 11 p.h0 p.h2 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 p.h31 hh.1 hh.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a48 a50 bad))))
      (fun a47 => Or.elim (udm aa)
       (fun a48 => Or.elim p.vt
        (fun a49 => Or.elim (udm gg)
         (fun a50 => Or.elim (uAPk w)
          (fun a51 => Or.elim (uj8 q)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok9 0 p.h1 p.h3 p.h9 p.h11 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a52)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok9 1 p.h0 p.h2 p.h7 p.h9 p.h17 p.h20 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a45 a48 a49 a51 a52 bad))
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok9 2 p.h1 p.h3 p.h11 p.h17 p.h19 p.h21 p.h25 hh.2.2.2.2.2.2.2.1 a44 a46 a48 a50 a51))
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok9 3 p.h1 p.h3 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a50))
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok9 4 p.h0 p.h2 p.h11 p.h17 p.h21 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a48 a49.1 a49.2.2.1 bad))
       (fun a48 => Or.elim (udm ff)
        (fun a49 => Or.elim (udm e)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok9 5 p.h14 p.h18 p.h23 a46 a48 a49 a50)
         (fun a50 => Or.elim (uit ff)
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok9 6 p.h8 p.h14 p.h18 p.h23 a46 a48 a51)
          (fun a51 => Or.elim p.vt
           (fun a52 => Or.elim (uj8 aa)
            (fun a53 => Or.elim (udm gg)
             (fun a54 => Or.elim (uAPl w)
              (fun a55 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok9 7 p.h0 p.h2 p.h11 p.h17 p.h18 p.h22 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a50 a51 a52 a53 a55 bad)
              (fun a55 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok9 8 p.h1 p.h3 p.h8 p.h11 p.h21 p.h23 p.h29 a44 a45 a46 a49 a55))
             (fun a54 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok9 9 p.h1 p.h3 p.h8 p.h11 p.h16 p.h18 p.h21 p.h23 p.h24 p.h29 hh.2.2.2.2.2.2.1 a44 a45 a46 a48 a49 a54))
            (fun a53 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok9 10 p.h8 p.h14 p.h18 p.h23 a46 a49 a53))
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok9 11 p.h18 a48 a52.2.2.2.1))))
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok10 0 p.h0 p.h2 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a49 bad))))
     (fun a46 => Or.elim (uit ff)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok10 1 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a47 bad)
      (fun a47 => Or.elim (u3C d)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok10 2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 a49 bad)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok10 3 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad))
       (fun a48 => Or.elim (uj8 aa)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok10 4 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 a48 a49 bad)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok10 5 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 a49 bad)))))
    (fun a45 => Or.elim (udm gg)
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok10 6 p.h0 p.h2 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a45 a46 bad)
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok10 7 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46)))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => Or.elim p.vt
     (fun a46 => Or.elim (u5a d)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok10 8 p.h2 p.h7 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok10 9 p.h2 p.h7 p.h14 p.h17 p.h18 p.h20 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad))
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok10 10 p.h0 p.h2 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a45 a46.1 a46.2.2.2.1 bad))
    (fun a45 => Or.elim (uACF q)
     (fun a46 => Or.elim (uoF z)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok10 11 p.h2 p.h7 p.h11 p.h12 p.h14 p.h18 p.h24 p.h27 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a47 bad)
      (fun a47 => Or.elim (udm i)
       (fun a48 => Or.elim (ure tt)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok11 0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h26 p.h29 p.h32 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a47 a48 a49 bad)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok11 1 p.h2 p.h11 p.h12 p.h14 p.h17 p.h18 p.h21 p.h26 p.h31 hh.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a47 a48 a49 bad))
       (fun a48 => Or.elim (uit ff)
        (fun a49 => Or.elim (uAPn q)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok11 2 p.h2 p.h3 p.h8 p.h9 p.h11 p.h12 p.h17 p.h18 p.h21 p.h26 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a50 bad)
         (fun a50 => Or.elim (uj8 gg)
          (fun a51 => Or.elim (uAPj d)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok11 3 p.h3 p.h4 p.h8 p.h9 p.h23 p.h26 p.h29 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a47 a49 a52)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok11 4 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h23 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a48 a49 a50 a51 a52 bad))
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok11 5 p.h2 p.h3 p.h8 p.h9 p.h11 p.h12 p.h16 p.h18 p.h21 p.h24 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a51 bad)))
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok11 6 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h26 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a47 a48 a49 bad))))
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok11 7 p.h2 p.h7 p.h11 p.h12 p.h14 p.h17 p.h18 p.h20 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 bad)))
theorem PointEven74.cut1 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0≤t ∧ t%2=0 ∧ a+G-w-f≤t+1 ∧ (G=0 ∨ (r-f)/2-(r-f)/2%2≤t)):
 0 ≤ 100000000*i-54475607*b-88502303*v+32246323*k+18460210*r+6443582*e-19576194*w+6786479*c-18236899*G+18306049*f+18306049*t-24351248*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply uBkA
private theorem uBkB {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0 ≤ 100000000*i-56564734*b+100000000*v+44693814*k+26816288*r-24520084*e-34081441*w+7161387*c-1245188*j-10197310*G+10404842*f+10404842*t-20809684*aa:=by
 by_contra! bad
 rcases p.br with zz|ll|hh
 ·exact Or.elim (udm q)
   (fun a42 => Or.elim (udm i)
    (fun a43 => Or.elim (uit gg)
     (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok11 8 p.h15 p.h17 p.h25 a44)
     (fun a44 => Or.elim (udm aa)
      (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok11 9 p.h2 p.h3 p.h5 p.h10 p.h11 p.h12 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.2.2 a43 a44 a45 bad)
      (fun a45 => Or.elim (uit q)
       (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok11 10 p.h2 p.h3 p.h5 p.h8 p.h11 p.h15 p.h18 p.h21 p.h24 p.h33 zz.1.2.2.2.1 a43 a44 a46 bad)
       (fun a46 => Or.elim (udm e)
        (fun a47 => Or.elim (udm ff)
         (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok11 11 p.h14 p.h18 p.h23 a43 a45 a47 a48)
         (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok12 0 p.h2 p.h3 p.h11 p.h13 p.h15 p.h18 p.h21 p.h22 p.h24 p.h33 zz.1.2.2.2.1 a42 a43 a44 a47 a48 bad))
        (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok12 1 p.h2 p.h3 p.h11 p.h15 p.h18 p.h20 p.h24 p.h33 zz.1.2.2.2.1 zz.1.2.2.2.2.2.2.2 a43 a44 a46 a47 bad)))))
    (fun a43 => Or.elim (uit gg)
     (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok12 2 p.h15 p.h17 p.h25 a44)
     (fun a44 => Or.elim (uit ff)
      (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok12 3 p.h12 p.h23 zz.1.2.2.2.2.2.1 a45)
      (fun a45 => Or.elim (udm aa)
       (fun a46 => Or.elim (udm w)
        (fun a47 => Or.elim (uit q)
         (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok12 4 p.h2 p.h3 p.h4 p.h5 p.h21 p.h22 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a44 a45 a46 a47 a48 bad)
         (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok12 5 p.h2 p.h3 p.h6 p.h20 p.h22 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a43 a44 a45 a46 a47 a48 bad))
        (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok12 6 p.h2 p.h3 p.h4 p.h11 p.h21 p.h22 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a42 a44 a45 a46 a47 bad))
       (fun a46 => Or.elim (udm tt)
        (fun a47 => Or.elim (udm ff)
         (fun a48 => Or.elim (udm d)
          (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok12 7 p.h3 p.h11 p.h15 p.h18 p.h21 p.h23 p.h24 p.h29 p.h32 p.h33 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a42 a43 a44 a46 a47 a48 a49 bad)
          (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok12 8 p.h2 p.h3 p.h4 p.h11 p.h14 p.h18 p.h22 p.h24 p.h28 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.1 zz.1.2.2.2.2.2.1 a44 a45 a49 bad))
         (fun a48 => Or.elim (uoF aa)
          (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok12 9 p.h2 p.h3 p.h4 p.h7 p.h11 p.h13 p.h21 p.h22 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 a42 a44 a48 a49 bad)
          (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok12 10 p.h2 p.h3 p.h11 p.h13 p.h15 p.h18 p.h21 p.h24 p.h32 p.h33 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a42 a43 a44 a47 a49 bad)))
        (fun a47 => Or.elim (udm w)
         (fun a48 => Or.elim (uit q)
          (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok12 11 p.h2 p.h3 p.h4 p.h5 p.h15 p.h18 p.h21 p.h24 p.h33 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a44 a48 a49 bad)
          (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok13 0 p.h2 p.h3 p.h6 p.h13 p.h14 p.h18 p.h20 p.h24 p.h31 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a43 a44 a47 a48 a49 bad))
         (fun a48 => Or.elim (udm ff)
          (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok13 1 p.h2 p.h3 p.h4 p.h11 p.h14 p.h18 p.h21 p.h23 p.h24 p.h31 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a42 a44 a47 a48 a49 bad)
          (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok13 2 p.h2 p.h3 p.h4 p.h11 p.h13 p.h14 p.h18 p.h21 p.h22 p.h24 p.h31 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a42 a44 a47 a49 bad))))))))
   (fun a42 => Or.elim (uit gg)
    (fun a43 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok13 3 p.h15 p.h17 p.h25 a43)
    (fun a43 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok13 4 p.h2 p.h3 p.h4 p.h11 p.h13 p.h14 p.h18 p.h20 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.1 a42 a43 bad))
 ·exact Or.elim (udm q)
   (fun a40 => Or.elim (uit ff)
    (fun a41 => Or.elim (udm d)
     (fun a42 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok13 5 p.h6 p.h8 p.h23 p.h29 a41 a42)
     (fun a42 => Or.elim (ure tt)
      (fun a43 => Or.elim (uj8 d)
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok13 6 p.h1 p.h3 p.h4 p.h8 p.h9 p.h11 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a40 a41 a43 a44)
       (fun a44 => Or.elim (u3E tt)
        (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok13 7 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 ll.2.2.1 a40 a41 a45 bad)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (uoF w)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok13 8 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h18 p.h28 p.h32 p.h33 ll.1 ll.2.2.1 a43 a44 a47 bad)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok13 9 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h25 p.h31 ll.2.2.1 a40 a41 a45 a46 a47 bad))
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok13 10 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h16 p.h18 p.h21 p.h23 p.h24 p.h32 p.h33 ll.2.2.1 a40 a41 a43 a46 bad))))
      (fun a43 => Or.elim (udm gg)
       (fun a44 => Or.elim (uj8 w)
        (fun a45 => Or.elim (uit q)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok13 11 p.h2 p.h3 p.h4 p.h5 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h25 p.h31 ll.2.2.1 a41 a43 a44 a46 bad)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok14 0 p.h2 p.h3 p.h8 p.h9 p.h14 p.h17 p.h18 p.h20 p.h23 p.h25 p.h28 p.h31 ll.2.2.1 a41 a42 a43 a44 a45 a46 bad))
        (fun a45 => Or.elim (uj8 d)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok14 1 p.h1 p.h3 p.h4 p.h8 p.h11 p.h21 p.h23 p.h29 a40 a41 a45 a46)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok14 2 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h25 p.h28 p.h31 ll.2.2.1 a40 a43 a44 a46 bad)))
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok14 3 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h14 p.h16 p.h18 p.h21 p.h24 p.h28 p.h33 ll.2.2.1 a40 a42 a44 bad))))
    (fun a41 => Or.elim (u3E tt)
     (fun a42 => Or.elim (udm ff)
      (fun a43 => Or.elim (udm d)
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok14 4 p.h1 p.h3 p.h4 p.h8 p.h9 p.h11 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a40 a42 a43 a44)
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (u3D tt)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok14 5 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h21 p.h23 p.h32 p.h33 ll.1 ll.2.2.1 a40 a43 a45 a46 bad)
         (fun a46 => Or.elim (udm gg)
          (fun a47 => Or.elim (uoF w)
           (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok14 6 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h28 p.h32 p.h33 ll.1 ll.2.2.1 a42 a44 a45 a48 bad)
           (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok14 7 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a41 a45 a46 a47 a48 bad))
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok14 8 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h16 p.h21 p.h23 p.h24 p.h32 p.h33 ll.2.2.1 a40 a42 a43 a45 a47 bad)))
        (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok14 9 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 ll.2.2.1 a40 a42 a43 a45 bad)))
      (fun a43 => Or.elim (u3C tt)
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok14 10 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a44 bad)
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (uoF w)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok14 11 p.h2 p.h3 p.h4 p.h9 p.h11 p.h13 p.h17 p.h22 p.h33 ll.1 ll.2.2.1 ll.2.2.2.1 a43 a45 a47 bad)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok15 0 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a43 a44 a45 a46 a47 bad))
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok15 1 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h24 p.h32 p.h33 ll.2.2.1 a40 a42 a45 a46 bad))
        (fun a45 => Or.elim (u3D tt)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok15 2 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a45 a46 bad)
         (fun a46 => Or.elim (uj8 aa)
          (fun a47 => Or.elim (udm gg)
           (fun a48 => Or.elim (uoF w)
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok15 3 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h17 p.h18 p.h32 p.h33 ll.1 ll.2.2.1 a42 a45 a49 bad)
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok15 4 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a43 a46 a47 a48 a49 bad))
           (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok15 5 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h16 p.h18 p.h21 p.h24 p.h32 p.h33 ll.2.2.1 a40 a42 a45 a48 bad))
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok15 6 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a42 a47 bad))))))
     (fun a42 => Or.elim (udm aa)
      (fun a43 => Or.elim (udm gg)
       (fun a44 => Or.elim (uj8 w)
        (fun a45 => Or.elim (udm i)
         (fun a46 => Or.elim (udm e)
          (fun a47 => Or.elim (ure tt)
           (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok15 7 p.h2 p.h3 p.h9 p.h11 p.h13 p.h17 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a43 a46 a47 a48 bad)
           (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok15 8 p.h2 p.h3 p.h5 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.1 a40 a43 a44 a46 a47 a48 bad))
          (fun a47 => Or.elim (udm w)
           (fun a48 => Or.elim (uit q)
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok15 9 p.h2 p.h3 p.h5 p.h8 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a41 a42 a43 a44 a46 a48 a49 bad)
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok15 10 p.h0 p.h2 p.h3 p.h13 p.h17 p.h20 p.h22 p.h25 p.h31 ll.2.2.1 a41 a42 a43 a44 a47 a48 a49 bad))
           (fun a48 => Or.elim (udm d)
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok15 11 p.h2 p.h3 p.h8 p.h11 p.h17 p.h21 p.h25 p.h29 p.h31 ll.2.2.1 a40 a42 a43 a44 a46 a48 a49 bad)
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok16 0 p.h2 p.h3 p.h11 p.h17 p.h22 p.h25 p.h28 p.h31 ll.2.2.1 a41 a42 a43 a44 a45 a46 a47 a49 bad))))
         (fun a46 => Or.elim (uit q)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok16 1 p.h2 p.h3 p.h4 p.h5 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a41 a42 a43 a44 a47 bad)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok16 2 p.h2 p.h3 p.h13 p.h17 p.h20 p.h22 p.h25 p.h31 ll.2.2.1 ll.2.2.2.1 a41 a42 a43 a44 a45 a46 a47 bad)))
        (fun a45 => Or.elim (udm d)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok16 3 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h25 p.h29 p.h31 ll.2.2.1 a40 a42 a43 a44 a45 a46 bad)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok16 4 p.h2 p.h3 p.h4 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 p.h31 ll.2.2.1 ll.2.2.2.1 a40 a41 a42 a43 a44 a46 bad)))
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok16 5 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h22 p.h24 p.h33 ll.2.2.1 a40 a41 a43 a44 bad))
      (fun a43 => Or.elim (ure tt)
       (fun a44 => Or.elim (udm ff)
        (fun a45 => Or.elim (udm d)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok16 6 p.h1 p.h3 p.h4 p.h8 p.h11 p.h18 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a40 a43 a44 a45 a46)
         (fun a46 => Or.elim (uj8 aa)
          (fun a47 => Or.elim (udm gg)
           (fun a48 => Or.elim (uoF w)
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok16 7 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h28 p.h32 p.h33 ll.1 ll.2.2.1 a43 a44 a46 a49 bad)
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok16 8 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a41 a42 a47 a48 a49 bad))
           (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok16 9 p.h2 p.h3 p.h4 p.h8 p.h11 p.h16 p.h18 p.h21 p.h23 p.h24 p.h32 p.h33 ll.2.2.1 a40 a43 a44 a45 a48 bad))
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok16 10 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 ll.2.2.1 a40 a44 a45 a47 bad)))
        (fun a45 => Or.elim (uoF aa)
         (fun a46 => Or.elim (udm gg)
          (fun a47 => Or.elim (uoF w)
           (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok16 11 p.h2 p.h3 p.h4 p.h11 p.h13 p.h17 p.h18 p.h22 p.h33 ll.1 ll.2.2.1 ll.2.2.2.1 a45 a48 bad)
           (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok17 0 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a42 a45 a46 a47 a48 bad))
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok17 1 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h16 p.h18 p.h21 p.h24 p.h32 p.h33 ll.2.2.1 a40 a43 a44 a47 bad))
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok17 2 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a44 a46 bad)))
       (fun a44 => Or.elim (uj8 aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (uj8 w)
          (fun a47 => Or.elim (udm i)
           (fun a48 => Or.elim (udm e)
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok17 3 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 ll.2.2.1 a40 a43 a48 a49 bad)
            (fun a49 => Or.elim (udm w)
             (fun a50 => Or.elim (uit q)
              (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok17 4 p.h2 p.h3 p.h5 p.h8 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a41 a44 a45 a46 a48 a50 a51 bad)
              (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok17 5 p.h0 p.h2 p.h3 p.h13 p.h17 p.h20 p.h22 p.h25 p.h31 ll.2.2.1 a41 a44 a45 a46 a49 a50 a51 bad))
             (fun a50 => Or.elim (udm d)
              (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok17 6 p.h2 p.h3 p.h8 p.h11 p.h17 p.h21 p.h25 p.h29 p.h31 ll.2.2.1 a40 a44 a45 a46 a48 a50 a51 bad)
              (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok17 7 p.h2 p.h3 p.h11 p.h17 p.h22 p.h25 p.h28 p.h31 ll.2.2.1 a41 a44 a45 a46 a47 a48 a49 a51 bad))))
           (fun a48 => Or.elim (uit q)
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok17 8 p.h2 p.h3 p.h4 p.h5 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a41 a44 a45 a46 a49 bad)
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok17 9 p.h2 p.h3 p.h13 p.h17 p.h20 p.h22 p.h25 p.h31 ll.2.2.1 ll.2.2.2.1 a41 a44 a45 a46 a47 a48 a49 bad)))
          (fun a47 => Or.elim (udm d)
           (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok17 10 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h25 p.h29 p.h31 ll.2.2.1 a40 a44 a45 a46 a47 a48 bad)
           (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok17 11 p.h2 p.h3 p.h4 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 p.h31 ll.2.2.1 ll.2.2.2.1 a40 a41 a44 a45 a46 a48 bad)))
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok18 0 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h16 p.h18 p.h21 p.h22 p.h24 p.h33 ll.2.2.1 a40 a41 a46 bad))
        (fun a45 => Or.elim (uDdL tt)
         (fun a46 => Or.elim (udm ff)
          (fun a47 => Or.elim (udm d)
           (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok18 1 p.h1 p.h3 p.h4 p.h8 p.h11 p.h18 p.h21 p.h23 p.h29 p.h32 p.h33 ll.1 a40 a45 a46 a47 a48)
           (fun a48 => Or.elim (udm gg)
            (fun a49 => Or.elim (uoF w)
             (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok18 2 p.h2 p.h3 p.h4 p.h11 p.h17 p.h18 p.h22 p.h28 p.h32 p.h33 ll.1 ll.2.2.1 a41 a45 a46 a48 a50 bad)
             (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok18 3 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h25 p.h31 ll.2.2.1 a40 a44 a47 a49 a50 bad))
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok18 4 p.h2 p.h3 p.h4 p.h8 p.h11 p.h16 p.h18 p.h21 p.h23 p.h24 p.h32 p.h33 ll.2.2.1 a40 a45 a46 a47 a49 bad)))
          (fun a47 => Or.elim (uDdN aa)
           (fun a48 => Or.elim (udm gg)
            (fun a49 => Or.elim (uoF w)
             (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok18 5 p.h2 p.h3 p.h4 p.h11 p.h13 p.h17 p.h18 p.h22 p.h33 ll.1 ll.2.2.1 ll.2.2.2.1 a47 a50 bad)
             (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok18 6 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 ll.2.2.1 a40 a44 a47 a48 a49 a50 bad))
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok18 7 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h16 p.h18 p.h21 p.h24 p.h32 p.h33 ll.2.2.1 a40 a45 a46 a49 bad))
           (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok18 8 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 ll.2.2.1 a40 a46 a48 bad)))
         (fun a46 => Or.elim (udm gg)
          (fun a47 => Or.elim (uj8 w)
           (fun a48 => Or.elim (uit q)
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok18 9 p.h2 p.h3 p.h4 p.h5 p.h8 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 ll.2.2.1 a49 bad)
            (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok18 10 p.h2 p.h3 p.h8 p.h11 p.h13 p.h14 p.h17 p.h18 p.h20 p.h25 p.h31 ll.2.2.1 a45 a46 a47 a48 a49 bad))
           (fun a48 => Or.elim (udm ff)
            (fun a49 => Or.elim (udm d)
             (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok18 11 p.h1 p.h3 p.h4 p.h8 p.h11 p.h21 p.h23 p.h29 a40 a48 a49 a50)
             (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok19 0 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h22 p.h25 p.h28 p.h31 ll.2.2.1 a40 a41 a46 a47 a50 bad))
            (fun a49 => Or.elim (uoF w)
             (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok19 1 p.h2 p.h3 p.h4 p.h11 p.h13 p.h17 p.h18 p.h22 p.h33 ll.1 ll.2.2.1 ll.2.2.2.1 a49 a50 bad)
             (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok19 2 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h25 p.h31 ll.2.2.1 a40 a46 a47 a50 bad))))
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok19 3 p.h2 p.h3 p.h4 p.h8 p.h11 p.h13 p.h16 p.h18 p.h21 p.h22 p.h24 p.h33 ll.2.2.1 a40 a41 a47 bad))))))))
   (fun a40 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok19 4 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h20 p.h33 ll.1 ll.2.2.1 ll.2.2.2.2.2 a40 bad)
 ·exact Or.elim (uoF q)
   (fun a44 => Or.elim (u3D d)
    (fun a45 => Or.elim (uit ff)
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok19 5 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad)
     (fun a46 => Or.elim (u3C d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok19 6 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a48 bad)
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok19 7 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 bad))
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok19 8 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 bad)))
    (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok19 9 p.h2 p.h3 p.h4 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h21 p.h28 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 bad))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok19 10 p.h2 p.h3 p.h4 p.h11 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 bad)
    (fun a45 => Or.elim (uACF q)
     (fun a46 => Or.elim (uoF z)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok19 11 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h18 p.h24 p.h27 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a47 bad)
      (fun a47 => Or.elim (uit ff)
       (fun a48 => Or.elim (uAPn q)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok20 0 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h26 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a49 bad)
        (fun a49 => Or.elim (uj8 gg)
         (fun a50 => Or.elim (uAPj d)
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok20 1 p.h3 p.h4 p.h8 p.h9 p.h23 p.h26 p.h29 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a47 a48 a51)
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok20 2 p.h2 p.h3 p.h4 p.h8 p.h14 p.h17 p.h18 p.h20 p.h23 p.h25 p.h28 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a48 a49 a50 a51 bad))
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok20 3 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h14 p.h16 p.h18 p.h21 p.h24 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a50 bad)))
       (fun a48 => Or.elim (uAPi d)
        (fun a49 => Or.elim (udm ff)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok20 4 p.h3 p.h4 p.h8 p.h9 p.h23 p.h26 p.h29 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a47 a49 a50)
         (fun a50 => Or.elim (uDdO d)
          (fun a51 => Or.elim (uj8 ff)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok20 5 p.h3 p.h4 p.h8 p.h9 p.h23 p.h26 p.h29 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a47 a51 a52)
           (fun a52 => Or.elim (uDdM d)
            (fun a53 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok20 6 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h26 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a47 a53 bad)
            (fun a53 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok20 7 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h22 p.h26 p.h28 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a47 a52 a53 bad)))
          (fun a51 => Or.elim (uj8 aa)
           (fun a52 => Or.elim (uj8 gg)
            (fun a53 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok20 8 p.h2 p.h3 p.h4 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 a46 a50 a51 a52 a53 bad)
            (fun a53 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok20 9 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h16 p.h18 p.h21 p.h24 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a49 a53 bad))
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok20 10 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h26 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a47 a49 a52 bad))))
        (fun a49 => Or.elim (ure tt)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok20 11 p.h32 hh.2.2.2.2.1 a49 a50)
         (fun a50 => Or.elim (uj8 aa)
          (fun a51 => Or.elim (uj8 gg)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok21 0 p.h2 p.h3 p.h4 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 p.h31 hh.2.2.1 hh.2.2.2.1 a46 a48 a49 a50 a51 a52 bad)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok21 1 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h16 p.h18 p.h21 p.h22 p.h24 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a46 a48 a52 bad))
          (fun a51 => Or.elim (uAPj d)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok21 2 p.h2 p.h3 p.h4 p.h8 p.h11 p.h17 p.h18 p.h21 p.h26 p.h29 p.h31 hh.2.2.1 hh.2.2.2.2.2.2.1 a46 a47 a50 a51 a52 bad)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok21 3 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h28 p.h31 hh.2.2.1 hh.2.2.2.2.2.2.1 a46 a50 a51 a52 bad)))))))
     (fun a46 => Or.elim (uj8 gg)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok21 4 p.h2 p.h3 p.h4 p.h11 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 a47 bad)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok21 5 p.h2 p.h3 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h24 p.h29 hh.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a47 bad))))
theorem PointEven74.cut2 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0≤t ∧ t%2=0 ∧ a+G-w-f≤t+1 ∧ (G=0 ∨ (r-f)/2-(r-f)/2%2≤t)):
 0 ≤ 100000000*i-56564734*b+100000000*v+44693814*k+26816288*r-24520084*e-34081441*w+7161387*c-1245188*j-10197310*G+10404842*f+10404842*t-20809684*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply uBkB
private theorem uBkC {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0 ≤ 100000000*i-48680213*b-51524029*v+28583737*k+16544327*r-5464633*e-20516770*w+6511679*c-10506138*G+10572848*f+10572848*t-11700076*aa:=by
 by_contra! bad
 rcases p.br with zz|ll|hh
 ·exact Or.elim (uit gg)
   (fun a42 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok21 6 p.h15 p.h17 p.h25 a42)
   (fun a42 => Or.elim (udm aa)
    (fun a43 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok21 7 p.h0 p.h2 p.h3 p.h6 p.h7 p.h11 p.h12 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 bad)
    (fun a43 => Or.elim (udm q)
     (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok21 8 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h15 p.h18 p.h21 p.h24 p.h33 zz.1.2.2.2.2.2.2.2 a42 a43 a44 bad)
     (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok21 9 p.h0 p.h2 p.h4 p.h11 p.h13 p.h14 p.h18 p.h20 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.2 a42 a44 bad)))
 ·exact Or.elim (udm q)
   (fun a40 => Or.elim (uit ff)
    (fun a41 => Or.elim (udm d)
     (fun a42 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok21 10 p.h6 p.h8 p.h23 p.h29 a41 a42)
     (fun a42 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok21 11 p.h2 p.h3 p.h8 p.h9 p.h11 p.h12 p.h17 p.h18 p.h21 p.h23 p.h28 p.h33 ll.1 a40 a41 a42 bad))
    (fun a41 => Or.elim (u3E tt)
     (fun a42 => Or.elim (udm ff)
      (fun a43 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok22 0 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a40 a42 a43 bad)
      (fun a43 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok22 1 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 a40 a43 bad))
     (fun a42 => Or.elim (udm e)
      (fun a43 => Or.elim (ure tt)
       (fun a44 => Or.elim (udm ff)
        (fun a45 => Or.elim (udm d)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok22 2 p.h3 p.h9 p.h23 p.h29 p.h32 p.h33 ll.1 ll.2.2.2.1 ll.2.2.2.2.2 a43 a44 a45 a46)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok22 3 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 p.h31 p.h33 ll.1 a40 a41 a42 a46 bad))
        (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok22 4 p.h0 p.h2 p.h3 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a40 a42 a45 bad))
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok22 5 p.h0 p.h2 p.h5 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.2.1 a40 a43 a44 a45 a46 bad)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok22 6 p.h0 p.h2 p.h3 p.h5 p.h9 p.h11 p.h16 p.h21 p.h24 p.h33 a40 a43 a45 a46 bad))
        (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok22 7 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a40 a43 a45 bad)))
      (fun a43 => Or.elim (udm aa)
       (fun a44 => Or.elim (udm gg)
        (fun a45 => Or.elim (udm w)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok22 8 p.h0 p.h2 p.h3 p.h11 p.h13 p.h17 p.h22 p.h25 p.h31 a41 a42 a43 a44 a45 a46 bad)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok22 9 p.h0 p.h2 p.h3 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 a40 a41 a42 a43 a44 a45 a46 bad))
        (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok22 10 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h22 p.h24 p.h33 a40 a41 a44 a45 bad))
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok22 11 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 a40 a41 a44 bad)))))
   (fun a40 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok23 0 p.h0 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 bad)
 ·exact Or.elim (uoF q)
   (fun a44 => Or.elim (uit ff)
    (fun a45 => Or.elim (u3D d)
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok23 1 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad)
     (fun a46 => Or.elim (udm gg)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok23 2 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h25 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a45 a46 a47 bad)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok23 3 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47)))
    (fun a45 => Or.elim (u3C d)
     (fun a46 => Or.elim (udm ff)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok23 4 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 bad)
      (fun a47 => Or.elim (uAPh d)
       (fun a48 => Or.elim (uj8 ff)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok23 5 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 a49 bad)
        (fun a49 => Or.elim (u5a d)
         (fun a50 => Or.elim (uoF ff)
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok23 6 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a50 a51 bad)
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok23 7 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a51 bad))
         (fun a50 => Or.elim (udm aa)
          (fun a51 => Or.elim (udm gg)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok23 8 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 hh.2.2.2.2.1 a44 a49 a50 a51 a52 bad)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok23 9 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a52))
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok23 10 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 a51 bad))))
       (fun a48 => Or.elim (uAPm tt)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok23 11 p.h32 hh.2.2.2.2.1 a48 a49)
        (fun a49 => Or.elim (udm aa)
         (fun a50 => Or.elim (udm gg)
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok24 0 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h21 p.h22 p.h25 p.h28 p.h31 a44 a47 a48 a49 a50 a51 bad)
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok24 1 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a51))
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok24 2 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 p.h31 hh.1 hh.2.2.2.2.2.2.1 a44 a46 a47 a49 a50 bad)))))
     (fun a46 => Or.elim (udm aa)
      (fun a47 => Or.elim (udm gg)
       (fun a48 => Or.elim (uAPk w)
        (fun a49 => Or.elim (uj8 q)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok24 3 p.h1 p.h3 p.h4 p.h9 p.h11 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a50)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok24 4 p.h0 p.h2 p.h11 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 a45 a46 a47 a48 a49 a50 bad))
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok24 5 p.h1 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a47 a48 a49))
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok24 6 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48))
      (fun a47 => Or.elim (udm e)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok24 7 p.h3 p.h14 p.h18 p.h23 hh.2.2.2.1 a47 a48 a49)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok24 8 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad))
       (fun a48 => Or.elim (uj8 aa)
        (fun a49 => Or.elim (udm gg)
         (fun a50 => Or.elim (uAPl w)
          (fun a51 => Or.elim (uj8 q)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok24 9 p.h1 p.h3 p.h4 p.h11 p.h18 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a52)
           (fun a52 => Or.elim p.vt
            (fun a53 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok24 10 p.h0 p.h2 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.2.1 a45 a46 a48 a49 a50 a51 a52 a53 bad)
            (fun a53 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok24 11 p.h18 a47 a53.2.2.2.1)))
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok25 0 p.h2 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a48 a49 a50 a51 bad))
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok25 1 p.h1 p.h3 p.h4 p.h11 p.h16 p.h18 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a50))
        (fun a49 => Or.elim (udm ff)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok25 2 p.h2 p.h3 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 bad)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok25 3 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a48 a50 bad)))))))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => Or.elim p.vt
     (fun a46 => Or.elim (u5a d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok25 4 p.h2 p.h3 p.h4 p.h8 p.h17 p.h18 p.h20 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a47 a48 bad)
       (fun a48 => Or.elim (uBOE d)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok25 5 p.h2 p.h7 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a49 bad)
        (fun a49 => Or.elim (uAmP tt)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok25 6 p.h32 hh.2.2.2.2.1 a49 a50)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok25 7 p.h2 p.h7 p.h17 p.h18 p.h20 p.h22 p.h25 p.h29 p.h31 hh.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 a48 a50 bad))))
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok25 8 p.h2 p.h7 p.h14 p.h17 p.h18 p.h20 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad))
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok25 9 p.h0 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a45 a46.1 a46.2.2.2.1 bad))
    (fun a45 => Or.elim (uit ff)
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok25 10 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 bad)
     (fun a46 => Or.elim (uACF q)
      (fun a47 => Or.elim (uoF z)
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok25 11 p.h0 p.h2 p.h3 p.h7 p.h11 p.h18 p.h22 p.h24 p.h27 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a46 a48 bad)
       (fun a48 => Or.elim (uAPi d)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok26 0 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h26 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a48 a49 bad)
        (fun a49 => Or.elim (ure tt)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok26 1 p.h32 hh.2.2.2.2.1 a49 a50)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok26 2 p.h0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h26 p.h31 hh.2.2.2.2.2.2.1 a46 a47 a48 a50 bad))))
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok26 3 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h20 p.h22 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 a47 bad))))
theorem PointEven74.cut3 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0≤t ∧ t%2=0 ∧ a+G-w-f≤t+1 ∧ (G=0 ∨ (r-f)/2-(r-f)/2%2≤t)):
 0 ≤ 100000000*i-48680213*b-51524029*v+28583737*k+16544327*r-5464633*e-20516770*w+6511679*c-10506138*G+10572848*f+10572848*t-11700076*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply uBkC
private theorem uBkD {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0 ≤ 100000000*i-49922026*b-65455925*v+30137944*k+17252157*r-8740360*e-22102794*w+6493428*c-9592586*G+9649489*f+9649489*t-11859514*aa:=by
 by_contra! bad
 rcases p.br with zz|ll|hh
 ·exact Or.elim p.vt
   (fun a42 => Or.elim (uit gg)
    (fun a43 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok26 4 p.h15 p.h17 p.h25 a43)
    (fun a43 => Or.elim (udm aa)
     (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok26 5 p.h0 p.h2 p.h5 p.h6 p.h11 p.h12 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a44 bad)
     (fun a44 => Or.elim (udm q)
      (fun a45 => Or.elim (udm e)
       (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok26 6 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h15 p.h18 p.h21 p.h24 p.h33 a43 a44 a45 a46 bad)
       (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok26 7 p.h0 p.h2 p.h5 p.h11 p.h15 p.h18 p.h24 p.h33 zz.1.2.2.2.2.2.2.2 a42 a43 a44 a46 bad))
      (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok26 8 p.h2 p.h11 p.h13 p.h14 p.h18 p.h20 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a45 bad))))
   (fun a42 => Or.elim zz.2.2.1
    (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok26 9 a42.1 a48)
    (fun a48 => Or.elim (uit gg)
     (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok26 10 p.h15 p.h17 p.h25 a51)
     (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok26 11 p.h0 p.h2 p.h15 p.h18 p.h24 p.h33 a42.2.1 a42.2.2.1 a42.2.2.2.2.1 a48.1 a48.2.1 a48.2.2 a51 bad)))
 ·exact Or.elim p.vt
   (fun a40 => Or.elim (uit ff)
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (udm d)
      (fun a43 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok27 0 p.h6 p.h8 p.h23 p.h29 a41 a43)
      (fun a43 => Or.elim (ure tt)
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok27 1 p.h2 p.h3 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a41 a42 a44 bad)
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok27 2 p.h2 p.h3 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h28 p.h31 p.h33 a41 a42 a43 a44 bad)))
     (fun a42 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok27 3 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h23 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a41 a42 bad))
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (u3E tt)
      (fun a43 => Or.elim (udm ff)
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok27 4 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a43 a44 bad)
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok27 5 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 a42 a44 bad))
      (fun a43 => Or.elim (udm e)
       (fun a44 => Or.elim (ure tt)
        (fun a45 => Or.elim (udm ff)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok27 6 p.h0 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a44 a45 a46 bad)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok27 7 p.h0 p.h2 p.h3 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a42 a43 a46 bad))
        (fun a45 => Or.elim (udm aa)
         (fun a46 => Or.elim (udm gg)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok27 8 p.h2 p.h5 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.2.1 a40 a42 a44 a45 a46 a47 bad)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok27 9 p.h0 p.h2 p.h5 p.h9 p.h11 p.h16 p.h21 p.h24 p.h33 a40 a42 a44 a46 a47 bad))
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok27 10 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a42 a44 a46 bad)))
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (udm w)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok27 11 p.h0 p.h2 p.h5 p.h13 p.h17 p.h22 p.h25 p.h31 a40 a41 a43 a44 a45 a46 a47 bad)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok28 0 p.h0 p.h2 p.h3 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 a41 a42 a43 a44 a45 a46 a47 bad))
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok28 1 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h22 p.h24 p.h33 a41 a42 a45 a46 bad))
        (fun a45 => Or.elim (ure tt)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok28 2 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 a42 a45 a46 bad)
         (fun a46 => Or.elim (uj8 aa)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok28 3 p.h0 p.h2 p.h3 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 a41 a42 a44 a46 a47 bad)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok28 4 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a42 a47 bad))))))
     (fun a42 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok28 5 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a42 bad)))
   (fun a40 => Or.elim (udm q)
    (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok28 6 p.h0 p.h2 p.h8 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 a40.1 a40.2.2.1 a40.2.2.2.2.2 a46 bad)
    (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok28 7 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40.2.1 a40.2.2.2.1 a46 bad))
 ·exact Or.elim (uoF q)
   (fun a44 => Or.elim (uit ff)
    (fun a45 => Or.elim (u3D d)
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok28 8 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad)
     (fun a46 => Or.elim (udm gg)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok28 9 p.h2 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a45 a46 a47 bad)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok28 10 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47)))
    (fun a45 => Or.elim (u3C d)
     (fun a46 => Or.elim (udm ff)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok28 11 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 bad)
      (fun a47 => Or.elim (uAPh d)
       (fun a48 => Or.elim (uj8 ff)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok29 0 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 a49 bad)
        (fun a49 => Or.elim (u5a d)
         (fun a50 => Or.elim (uoF ff)
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok29 1 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a50 a51 bad)
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok29 2 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a51 bad))
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok29 3 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 bad)))
       (fun a48 => Or.elim (uAPm tt)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok29 4 p.h32 hh.2.2.2.2.1 a48 a49)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok29 5 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 p.h31 hh.1 hh.2.2.2.2.2.2.1 a44 a47 a48 a49 bad))))
     (fun a46 => Or.elim (udm aa)
      (fun a47 => Or.elim (udm gg)
       (fun a48 => Or.elim (uAPk w)
        (fun a49 => Or.elim (uj8 q)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok29 6 p.h1 p.h3 p.h4 p.h9 p.h11 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a50)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok29 7 p.h0 p.h2 p.h11 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 a45 a46 a47 a48 a49 a50 bad))
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok29 8 p.h1 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a47 a48 a49))
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok29 9 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48))
      (fun a47 => Or.elim (udm e)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok29 10 p.h3 p.h14 p.h18 p.h23 hh.2.2.2.1 a47 a48 a49)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok29 11 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad))
       (fun a48 => Or.elim (uj8 aa)
        (fun a49 => Or.elim (udm gg)
         (fun a50 => Or.elim (uAPl w)
          (fun a51 => Or.elim p.vt
           (fun a52 => Or.elim (uj8 q)
            (fun a53 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok30 0 p.h1 p.h3 p.h4 p.h11 p.h18 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a53)
            (fun a53 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok30 1 p.h0 p.h2 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.2.1 a45 a46 a48 a49 a50 a51 a52 a53 bad))
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok30 2 p.h18 a47 a52.2.2.2.1))
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok30 3 p.h2 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a48 a49 a50 a51 bad))
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok30 4 p.h1 p.h3 p.h4 p.h11 p.h16 p.h18 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a50))
        (fun a49 => Or.elim (udm ff)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok30 5 p.h2 p.h3 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 bad)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok30 6 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a48 a50 bad)))))))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => Or.elim p.vt
     (fun a46 => Or.elim (u5a d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok30 7 p.h2 p.h3 p.h4 p.h8 p.h17 p.h18 p.h20 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a47 a48 bad)
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok30 8 p.h2 p.h7 p.h17 p.h18 p.h20 p.h22 p.h25 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 a48 bad))
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok30 9 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad))
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok30 10 p.h0 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a45 a46.1 a46.2.2.2.1 bad))
    (fun a45 => Or.elim (uit ff)
     (fun a46 => Or.elim (uAPn q)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok30 11 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h18 p.h21 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 a47 bad)
      (fun a47 => Or.elim (uj8 gg)
       (fun a48 => Or.elim (uAPj d)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok31 0 p.h2 p.h3 p.h4 p.h8 p.h14 p.h18 p.h20 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 a47 a49 bad)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok31 1 p.h2 p.h4 p.h8 p.h12 p.h14 p.h17 p.h18 p.h20 p.h23 p.h25 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a46 a47 a48 a49 bad))
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok31 2 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a48 bad)))
     (fun a46 => Or.elim (uAPi d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok31 3 p.h0 p.h2 p.h8 p.h9 p.h11 p.h18 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a47 a48 bad)
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok31 4 p.h0 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h22 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a48 bad))
      (fun a47 => Or.elim (uACF q)
       (fun a48 => Or.elim (uoF z)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok31 5 p.h0 p.h2 p.h4 p.h8 p.h11 p.h14 p.h18 p.h20 p.h24 p.h27 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a47 a49 bad)
        (fun a49 => Or.elim (ure tt)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok31 6 p.h32 hh.2.2.2.2.1 a47 a50)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok31 7 p.h0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h26 p.h31 hh.2.2.2.2.2.2.1 a46 a48 a49 a50 bad)))
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok31 8 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h20 p.h22 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 a48 bad)))))
theorem PointEven74.cut4 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0≤t ∧ t%2=0 ∧ a+G-w-f≤t+1 ∧ (G=0 ∨ (r-f)/2-(r-f)/2%2≤t)):
 0 ≤ 100000000*i-49922026*b-65455925*v+30137944*k+17252157*r-8740360*e-22102794*w+6493428*c-9592586*G+9649489*f+9649489*t-11859514*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply uBkD
private theorem uBkE {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0 ≤ 100000000*i-51768206*b-64728014*v+29585629*k+17102110*r-7497531*e-21547848*w+6517487*c-10079672*G+10099577*f+10099577*t-10653042*aa:=by
 by_contra! bad
 rcases p.br with zz|ll|hh
 ·exact Or.elim p.vt
   (fun a42 => Or.elim (uit gg)
    (fun a43 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok31 9 p.h15 p.h17 p.h25 a43)
    (fun a43 => Or.elim (udm aa)
     (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok31 10 p.h0 p.h2 p.h5 p.h6 p.h11 p.h12 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a44 bad)
     (fun a44 => Or.elim (udm q)
      (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok31 11 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h15 p.h18 p.h21 p.h24 p.h33 zz.1.2.2.2.2.2.2.2 a43 a44 a45 bad)
      (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok32 0 p.h2 p.h11 p.h13 p.h14 p.h18 p.h20 p.h24 p.h30 zz.1.2.1 zz.1.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.1 zz.1.2.2.2.2.2.2.2 a42 a43 a45 bad))))
   (fun a42 => Or.elim zz.2.2.1
    (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok32 1 a42.1 a48)
    (fun a48 => Or.elim (uit gg)
     (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok32 2 p.h15 p.h17 p.h25 a51)
     (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok32 3 p.h0 p.h2 p.h11 p.h14 p.h18 p.h24 p.h30 zz.1.2.1 a42.2.1 a42.2.2.2.1 a48.1 a48.2.1 a48.2.2 a51 bad)))
 ·exact Or.elim p.vt
   (fun a40 => Or.elim (uit ff)
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (udm d)
      (fun a43 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok32 4 p.h6 p.h8 p.h23 p.h29 a41 a43)
      (fun a43 => Or.elim (ure tt)
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok32 5 p.h2 p.h3 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a41 a42 a44 bad)
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok32 6 p.h2 p.h3 p.h8 p.h9 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h28 p.h31 p.h33 a41 a42 a43 a44 bad)))
     (fun a42 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok32 7 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h23 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a41 a42 bad))
    (fun a41 => Or.elim (udm q)
     (fun a42 => Or.elim (u3E tt)
      (fun a43 => Or.elim (udm ff)
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok32 8 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h32 p.h33 ll.1 a42 a43 a44 bad)
       (fun a44 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok32 9 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h33 ll.1 a42 a44 bad))
      (fun a43 => Or.elim (udm e)
       (fun a44 => Or.elim (ure tt)
        (fun a45 => Or.elim (udm ff)
         (fun a46 => Or.elim (udm d)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok32 10 p.h3 p.h9 p.h23 p.h29 p.h32 p.h33 ll.1 ll.2.2.2.1 ll.2.2.2.2.2 a44 a45 a46 a47)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok32 11 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 p.h31 p.h33 ll.1 a41 a42 a43 a47 bad))
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok33 0 p.h0 p.h2 p.h3 p.h7 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a42 a43 a46 bad))
        (fun a45 => Or.elim (udm aa)
         (fun a46 => Or.elim (udm gg)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok33 1 p.h2 p.h5 p.h11 p.h12 p.h17 p.h21 p.h25 p.h31 ll.2.2.2.1 a40 a42 a44 a45 a46 a47 bad)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok33 2 p.h0 p.h2 p.h5 p.h9 p.h11 p.h16 p.h21 p.h24 p.h33 a40 a42 a44 a46 a47 bad))
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok33 3 p.h0 p.h2 p.h3 p.h11 p.h13 p.h14 p.h17 p.h18 p.h21 p.h33 ll.1 a42 a44 a46 bad)))
       (fun a44 => Or.elim (udm aa)
        (fun a45 => Or.elim (udm gg)
         (fun a46 => Or.elim (udm w)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok33 4 p.h0 p.h2 p.h5 p.h13 p.h17 p.h22 p.h25 p.h31 a40 a41 a43 a44 a45 a46 a47 bad)
          (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok33 5 p.h0 p.h2 p.h3 p.h11 p.h17 p.h21 p.h22 p.h25 p.h31 a41 a42 a43 a44 a45 a46 a47 bad))
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok33 6 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h13 p.h16 p.h21 p.h22 p.h24 p.h33 a41 a42 a45 a46 bad))
        (fun a45 => Or.elim (ure tt)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok33 7 p.h0 p.h2 p.h3 p.h8 p.h11 p.h13 p.h17 p.h18 p.h21 p.h32 p.h33 ll.1 a42 a45 a46 bad)
         (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok33 8 p.h0 p.h2 p.h3 p.h11 p.h13 p.h17 p.h18 p.h21 p.h22 p.h31 p.h33 ll.1 a41 a42 a44 a46 bad)))))
     (fun a42 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok33 9 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.1 ll.2.2.2.2.1 ll.2.2.2.2.2 a40 a42 bad)))
   (fun a40 => Or.elim (udm q)
    (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok33 10 p.h0 p.h2 p.h8 p.h11 p.h17 p.h18 p.h21 p.h33 ll.1 a40.1 a40.2.2.1 a40.2.2.2.2.2 a46 bad)
    (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok33 11 p.h2 p.h4 p.h8 p.h11 p.h14 p.h17 p.h18 p.h20 p.h29 p.h33 ll.2.2.2.2.1 ll.2.2.2.2.2 a40.2.1 a40.2.2.2.1 a46 bad))
 ·exact Or.elim (uoF q)
   (fun a44 => Or.elim (uit ff)
    (fun a45 => Or.elim (u3D d)
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok34 0 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a45 a46 bad)
     (fun a46 => Or.elim (udm gg)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok34 1 p.h2 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a45 a46 a47 bad)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok34 2 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47)))
    (fun a45 => Or.elim (u3C d)
     (fun a46 => Or.elim (udm ff)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok34 3 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a47 bad)
      (fun a47 => Or.elim (uAPh d)
       (fun a48 => Or.elim (uj8 ff)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok34 4 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48 a49 bad)
        (fun a49 => Or.elim (u5a d)
         (fun a50 => Or.elim (uoF ff)
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok34 5 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a50 a51 bad)
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok34 6 p.h0 p.h2 p.h3 p.h8 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a51 bad))
         (fun a50 => Or.elim (udm aa)
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok34 7 p.h0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h21 p.h22 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 a51 bad)
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok34 8 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 a51 bad))))
       (fun a48 => Or.elim (uAPm tt)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok34 9 p.h32 hh.2.2.2.2.1 a48 a49)
        (fun a49 => Or.elim (udm aa)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok34 10 p.h0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h21 p.h22 p.h28 p.h31 hh.2.2.2.2.2.2.1 a44 a47 a48 a49 a50 bad)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok34 11 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h29 p.h31 hh.1 hh.2.2.2.2.2.2.1 a44 a46 a47 a49 a50 bad)))))
     (fun a46 => Or.elim (udm aa)
      (fun a47 => Or.elim (udm gg)
       (fun a48 => Or.elim (uAPk w)
        (fun a49 => Or.elim (uj8 q)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok35 0 p.h1 p.h3 p.h4 p.h9 p.h11 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a50)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok35 1 p.h0 p.h2 p.h11 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 a45 a46 a47 a48 a49 a50 bad))
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok35 2 p.h1 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a47 a48 a49))
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok35 3 p.h1 p.h3 p.h4 p.h9 p.h11 p.h16 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a48))
      (fun a47 => Or.elim (udm e)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok35 4 p.h3 p.h14 p.h18 p.h23 hh.2.2.2.1 a47 a48 a49)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok35 5 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a49 bad))
       (fun a48 => Or.elim (uj8 aa)
        (fun a49 => Or.elim (udm gg)
         (fun a50 => Or.elim (uAPl w)
          (fun a51 => Or.elim p.vt
           (fun a52 => Or.elim (uj8 q)
            (fun a53 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok35 6 p.h1 p.h3 p.h4 p.h11 p.h18 p.h21 hh.1 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a47 a53)
            (fun a53 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok35 7 p.h0 p.h2 p.h17 p.h20 p.h22 p.h25 p.h28 hh.2.2.2.2.1 a45 a46 a48 a49 a50 a51 a52 a53 bad))
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok35 8 p.h18 a47 a52.2.2.2.1))
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok35 9 p.h2 p.h3 p.h11 p.h17 p.h19 p.h21 p.h22 p.h25 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a46 a48 a49 a50 a51 bad))
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok35 10 p.h1 p.h3 p.h4 p.h11 p.h16 p.h18 p.h21 p.h24 hh.2.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a47 a50))
        (fun a49 => Or.elim (udm ff)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok35 11 p.h2 p.h3 p.h8 p.h11 p.h14 p.h17 p.h18 p.h21 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a49 a50 bad)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok36 0 p.h0 p.h2 p.h3 p.h11 p.h17 p.h18 p.h21 p.h22 p.h28 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 a44 a46 a48 a50 bad)))))))
   (fun a44 => Or.elim (udm gg)
    (fun a45 => Or.elim p.vt
     (fun a46 => Or.elim (u5a d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok36 1 p.h2 p.h3 p.h4 p.h8 p.h17 p.h18 p.h20 p.h23 p.h29 hh.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a47 a48 bad)
       (fun a48 => Or.elim (uBOE d)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok36 2 p.h2 p.h7 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a49 bad)
        (fun a49 => Or.elim (uAmP tt)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok36 3 p.h32 hh.2.2.2.2.1 a49 a50)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok36 4 p.h2 p.h7 p.h17 p.h18 p.h20 p.h22 p.h25 p.h29 p.h31 hh.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 a48 a50 bad))))
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok36 5 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h28 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a44 a45 a46 a47 bad))
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok36 6 p.h0 p.h2 p.h8 p.h14 p.h17 p.h18 p.h20 p.h25 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a44 a45 a46.1 a46.2.2.2.1 bad))
    (fun a45 => Or.elim (uit ff)
     (fun a46 => Or.elim (uAPn q)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok36 7 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h18 p.h21 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 a47 bad)
      (fun a47 => Or.elim (uj8 gg)
       (fun a48 => Or.elim (uAPj d)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok36 8 p.h2 p.h3 p.h4 p.h8 p.h14 p.h18 p.h20 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a45 a46 a47 a49 bad)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok36 9 p.h2 p.h4 p.h8 p.h12 p.h14 p.h17 p.h18 p.h20 p.h23 p.h25 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a46 a47 a48 a49 bad))
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok36 10 p.h2 p.h3 p.h8 p.h11 p.h12 p.h14 p.h17 p.h18 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 a46 a48 bad)))
     (fun a46 => Or.elim (uAPi d)
      (fun a47 => Or.elim (udm ff)
       (fun a48 => Or.elim (uAPn q)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok36 11 p.h0 p.h2 p.h3 p.h9 p.h11 p.h18 p.h21 p.h22 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a46 a49 bad)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok37 0 p.h2 p.h3 p.h4 p.h8 p.h18 p.h20 p.h23 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a47 a48 a49 bad))
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok37 1 p.h0 p.h2 p.h3 p.h9 p.h11 p.h17 p.h18 p.h22 p.h24 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a45 a48 bad))
      (fun a47 => Or.elim (uACF q)
       (fun a48 => Or.elim (uoF z)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok37 2 p.h0 p.h2 p.h4 p.h8 p.h11 p.h14 p.h18 p.h20 p.h24 p.h27 p.h28 hh.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 a44 a45 a47 a49 bad)
        (fun a49 => Or.elim (ure tt)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok37 3 p.h32 hh.2.2.2.2.1 a47 a50)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok37 4 p.h0 p.h2 p.h3 p.h7 p.h9 p.h11 p.h17 p.h18 p.h21 p.h22 p.h26 p.h31 hh.2.2.2.2.2.2.1 a46 a48 a49 a50 bad)))
       (fun a48 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok37 5 p.h0 p.h2 p.h3 p.h7 p.h11 p.h17 p.h18 p.h20 p.h22 p.h29 hh.2.2.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.2.2 a46 a48 bad)))))
theorem PointEven74.cut5 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:0≤t ∧ t%2=0 ∧ a+G-w-f≤t+1 ∧ (G=0 ∨ (r-f)/2-(r-f)/2%2≤t)):
 0 ≤ 100000000*i-51768206*b-64728014*v+29585629*k+17102110*r-7497531*e-21547848*w+6517487*c-10079672*G+10099577*f+10099577*t-10653042*(a/2):=by
 have pp:=p.uAA1 h
 clear p h
 revert pp
 apply uBkE
private theorem uBkF {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ} (p:HullFlat74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0 ≤ 100000000*i-67076932*b-65015083*v+27532732*k+16636448*r+5830820*e-22467268*w+7146023*c-100000000*j+8536639*G-38338361*t+23323278*aa:=by
 by_contra! bad
 rcases p.br with zz|ll|hh
 ·exact Or.elim p.vt
   (fun a44 => Or.elim (udm q)
    (fun a45 => Or.elim (uit gg)
     (fun a46 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok37 6 p.h15 p.h17 p.h25 a46)
     (fun a46 => Or.elim (uit aa)
      (fun a47 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok37 7 p.h9 p.h19 a47)
      (fun a47 => Or.elim (udm u)
       (fun a48 => Or.elim (udm ff)
        (fun a49 => Or.elim (udm d)
         (fun a50 => Or.elim (udm i)
          (fun a51 => Or.elim (uit q)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok37 8 p.h5 p.h8 p.h9 p.h21 p.h23 p.h29 p.h31 zz.1.2.2.2.2.2.1 a48 a49 a50 a52)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok37 9 p.h2 p.h10 p.h15 p.h20 p.h23 p.h24 p.h29 p.h31 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.2.2.2 a44 a46 a47 a48 a49 a50 a51 a52 bad))
          (fun a51 => Or.elim (udm w)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok37 10 p.h2 p.h5 p.h15 p.h23 p.h24 p.h29 p.h31 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a44 a46 a47 a48 a49 a50 a51 a52 bad)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok37 11 p.h3 p.h11 p.h15 p.h21 p.h23 p.h24 p.h29 p.h31 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.2.1 a45 a46 a47 a48 a49 a50 a51 a52 bad)))
         (fun a50 => Or.elim (uit q)
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok38 0 p.h2 p.h4 p.h5 p.h7 p.h11 p.h15 p.h19 p.h21 p.h24 p.h35 zz.1.2.2.2.1 a44 a46 a47 a51 bad)
          (fun a51 => Or.elim (uit ff)
           (fun a52 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok38 1 p.h12 p.h23 zz.1.2.2.2.2.2.1 a52)
           (fun a52 => Or.elim (udm tt)
            (fun a53 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok38 2 p.h28 p.h33 a50 a53)
            (fun a53 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok38 3 p.h2 p.h4 p.h7 p.h14 p.h15 p.h19 p.h20 p.h22 p.h24 p.h32 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.1 a44 a46 a51 a52 a53 bad)))))
        (fun a49 => Or.elim (uit q)
         (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok38 4 p.h2 p.h4 p.h5 p.h7 p.h11 p.h15 p.h19 p.h21 p.h24 p.h35 zz.1.2.2.2.1 a44 a46 a47 a50 bad)
         (fun a50 => Or.elim (udm aa)
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok38 5 p.h2 p.h4 p.h7 p.h13 p.h15 p.h19 p.h20 p.h22 p.h24 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.1 a44 a46 a49 a50 a51 bad)
          (fun a51 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok38 6 p.h2 p.h3 p.h4 p.h7 p.h11 p.h13 p.h15 p.h19 p.h21 p.h22 p.h24 p.h35 zz.1.2.2.2.1 a45 a46 a49 a51 bad))))
       (fun a48 => Or.elim (uit q)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok38 7 p.h2 p.h4 p.h5 p.h7 p.h15 p.h19 p.h21 p.h24 p.h30 p.h35 zz.1.2.2.2.1 a44 a46 a47 a48 a49 bad)
        (fun a49 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok38 8 p.h2 p.h4 p.h6 p.h7 p.h13 p.h14 p.h15 p.h19 p.h20 p.h24 p.h30 p.h35 zz.1.2.2.2.1 a44 a46 a48 a49 bad)))))
    (fun a45 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok38 9 p.h2 p.h4 p.h6 p.h7 p.h15 p.h17 p.h19 p.h20 p.h35 zz.1.2.2.2.1 zz.1.2.2.2.2.1 zz.1.2.2.2.2.2.2.1 a44 a45 bad))
   (fun a44 => Or.elim zz.2.2.1
    (fun a50 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok38 10 a44.1 a50)
    (fun a50 => Or.elim (uit gg)
     (fun a53 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok38 11 p.h15 p.h17 p.h25 a53)
     (fun a53 => Or.elim (udm tt)
      (fun a54 => Or.elim (uit u)
       (fun a55 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok39 0 p.h0 p.h2 p.h7 p.h15 p.h19 p.h24 p.h31 p.h35 zz.1.2.2.2.1 a44.2.1 a44.2.2.1 a44.2.2.2.2.1 a50.2.2 a53 a55 bad)
       (fun a55 => Or.elim zz.2.2.2
        (fun a56 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok39 1 a44.1 a56)
        (fun yz => Or.elim yz (fun a56 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok39 2 p.h30 a44.2.2.2.1 a50.2.1 a55 a56) (fun a56 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok39 3 p.h0 p.h2 p.h7 p.h15 p.h19 p.h24 p.h30 p.h35 zz.1.2.2.2.1 a44.2.1 a44.2.2.2.1 a50.2.1 a53 a55 a56 bad))))
      (fun a54 => ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok39 4 p.h0 p.h2 p.h7 p.h14 p.h15 p.h19 p.h24 p.h32 p.h35 zz.1.2.2.2.1 a44.2.1 a44.2.2.1 a44.2.2.2.2.1 a50.2.2 a53 a54 bad))))
 ·exact ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok39 5 p.h0 p.h2 p.h4 p.h6 p.h8 p.h9 p.h11 p.h17 p.h19 p.h35 ll.1 ll.2.2.1 ll.2.2.2.2 bad
 ·exact ub4 i b v k r e w a c j G f t q aa gg ff d tt u z ok39 6 p.h2 p.h3 p.h4 p.h8 p.h9 p.h11 p.h17 p.h19 p.h35 hh.1 hh.2.2.1 hh.2.2.2.2.2.2.1 hh.2.2.2.2.2.2.2.1 bad
theorem PointEven74.cut6 {i b v k r e w a c j G f t:ℤ} (p:PointEven74 i b v k r e w a c j G f)
 (h:(a-w-r)%2=0 ∧ (r-f)%4=0 ∧ t=a%2):
 0 ≤ 100000000*i-67076932*b-65015083*v+27532732*k+16636448*r+5830820*e-22467268*w+7146023*c-100000000*j+8536639*G-38338361*t+23323278*(a/2):=by
 have pp:=p.uCN5 h
 clear p h
 revert pp
 apply uBkF
end ProximityPrize.SubmissionBinaryLower.T60
