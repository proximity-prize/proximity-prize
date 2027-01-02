import ProximityPrize.Benchmark.BinaryTargetLower
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Jet80
def pick(t n m v b z i J:ℤ):ℕ:=
 if 7*t+30*n+8*m-7*v+8*b+1*z<=2196758 then 2600
 else if 19*t+99*n+44*m-20*v+55*b+100*z+43*i<=6166258 then 5
 else if -2*t-20*n-3*m+2*v+3*b-15*z-6*J<=-675613 then 2
 else if -6*t-40*n-10*m+7*v+17*b-10*z-9*i-11*J<=-1907831 then 2
 else if -3*t-20*n-4*m+4*v+8*b-6*z-7*i-8*J<=-956474 then 2
 else if 4*t+2*n+4*m-6*v-29*b-40*z+16*i-10*J<=1085447 then 1800
 else if -1*m-5*b-5*z+1*i<=-18045 then 2600
 else 5
inductive Cell (t n m v b z i J:ℤ):ℕ->Prop where
 | pick0:((7*t+30*n+8*m-7*v+8*b+1*z<=2196758))->Cell t n m v b z i J 2600
 | pick1:(¬(7*t+30*n+8*m-7*v+8*b+1*z<=2196758))->((19*t+99*n+44*m-20*v+55*b+100*z+43*i<=6166258))->Cell t n m v b z i J 5
 | pick2:((-2*t-20*n-3*m+2*v+3*b-15*z-6*J<=-675613))->Cell t n m v b z i J 2
 | pick3:((-6*t-40*n-10*m+7*v+17*b-10*z-9*i-11*J<=-1907831))->Cell t n m v b z i J 2
 | pick4:((-3*t-20*n-4*m+4*v+8*b-6*z-7*i-8*J<=-956474))->Cell t n m v b z i J 2
 | pick5:(¬(19*t+99*n+44*m-20*v+55*b+100*z+43*i<=6166258))->(¬(-2*t-20*n-3*m+2*v+3*b-15*z-6*J<=-675613))->(¬(-6*t-40*n-10*m+7*v+17*b-10*z-9*i-11*J<=-1907831))->((4*t+2*n+4*m-6*v-29*b-40*z+16*i-10*J<=1085447))->Cell t n m v b z i J 1800
 | pick6:(¬(-6*t-40*n-10*m+7*v+17*b-10*z-9*i-11*J<=-1907831))->(¬(4*t+2*n+4*m-6*v-29*b-40*z+16*i-10*J<=1085447))->((-1*m-5*b-5*z+1*i<=-18045))->Cell t n m v b z i J 2600
 | pick7:(¬(7*t+30*n+8*m-7*v+8*b+1*z<=2196758))->(¬(-6*t-40*n-10*m+7*v+17*b-10*z-9*i-11*J<=-1907831))->(¬(-3*t-20*n-4*m+4*v+8*b-6*z-7*i-8*J<=-956474))->(¬(-1*m-5*b-5*z+1*i<=-18045))->Cell t n m v b z i J 5
lemma tF(t n m v b z i J:ℤ):Cell t n m v b z i J (pick t n m v b z i J):=by
 unfold pick
 by_cases c:7*t+30*n+8*m-7*v+8*b+1*z<=2196758
 ·rw[if_pos c];exact .pick0 c
 rw[if_neg c]
 by_cases d:19*t+99*n+44*m-20*v+55*b+100*z+43*i<=6166258
 ·rw[if_pos d];exact .pick1 c d
 rw[if_neg d]
 by_cases e:-2*t-20*n-3*m+2*v+3*b-15*z-6*J<=-675613
 ·rw[if_pos e];exact .pick2 e
 rw[if_neg e]
 by_cases a:-6*t-40*n-10*m+7*v+17*b-10*z-9*i-11*J<=-1907831
 ·rw[if_pos a];exact .pick3 a
 rw[if_neg a]
 by_cases f:-3*t-20*n-4*m+4*v+8*b-6*z-7*i-8*J<=-956474
 ·rw[if_pos f];exact .pick4 f
 rw[if_neg f]
 by_cases g:4*t+2*n+4*m-6*v-29*b-40*z+16*i-10*J<=1085447
 ·rw[if_pos g];exact .pick5 d e a g
 rw[if_neg g]
 by_cases h:-1*m-5*b-5*z+1*i<=-18045
 ·rw[if_pos h];exact .pick6 a g h
 rw[if_neg h]
 exact .pick7 c a f h
def PI(w:ℕ):ℕ:=if w<=5 then 1642 else 1970
def rate(w:ℕ):ℕ:=if w<=5 then (if w=5 then 2200 else if w=4 then 1700 else if w=3 then 1500 else 250) else w
def DJ(w:ℕ)(l c b:ℤ):ℤ:=
 5580*l+5*(PI w:ℤ)*b-4*PI w*c
def lift(w:ℕ)(l c b:ℤ):ℤ:=
 DJ w l c b+2*rate w*(b-c)
def alY(o:ℕ):ℕ:=
 (703262048713937476+(o+3)*(2*(o+3)+1)*43000000000)/110460000+1
def alZ(o:ℕ):ℕ:=
 (62750296429500000+(o+3)*(2*(o+3)+1)*430140000)/110460000+1
def pay(w:ℕ)(t n m v b z i J B:ℤ):Prop:=
 if w<=5 then
  31962990000000+121346493*v+(if w=5 then 13085184844+633423583*b else if w=4 then 10058396844+596796102*b else if w=3 then 9064961644+584774437*b else 5668933922+543679045*b) <
   100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+91946*B
 else
  32141548177890+121385446*v+alY w+alZ w*b <
   100000000*t+140283578*n+122905371*m+313944603*J+257564763*z+283527684*i+84346*B
def ready(w:ℕ)(t n m v b z i J:ℤ):Prop:=
 if w<=5 then pay w t n m v b z i J (69000000-8800*z)/\pay w t n m v b z i J (5580*n+10710*b+5520000)
 else pay w t n m v b z i J (97800000-10800*z)
