import ProximityPrize.SubmissionBinaryLower.Place53Defs
import ProximityPrize.SubmissionBinaryLower.FlatPoint74
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.RatioBill69
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Choose
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 6500000
set_option maxRecDepth 19000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower
namespace Site77
open ucl T60 ube.ubf
theorem pairCase0 (D a b e g i k r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 16)=0))
 (h14:(g>=0))
 (h16:((z % 16)=0))
 (h17:((8*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h26:((g=0)->(((2*w)-(2*i))<=a)))
 (h29:(g=0))
 (h30:(w<=(r+i)))
 (h32:((v=1)->((r>=2)/\(w<=0)/\((w < 0)->((1-w)<=k)))))
 : 0<=(((((((((((0+(49*i))+((-53)*v))+(27*k))+(16*r))+((-42)*e))+((-22)*w))+(5*(a-(a % 2))))+(7*(g-(g % 32))))+((-4)*g))+(46*0))+(32*D)):=by
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h16 h17 h26 h29 h30 h32
  omega
 have ht0:((((k-r)+w)<=(-8))\/(((k-r)+w)>=0)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h26 h29 h30 h32
  omega
 have ht1:((((k-r)+w)<=0)\/(((k-r)+w)>=8)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h26 h29 h30 h32
  omega
 have hd0:((((k-r)+w) ≠ 0)\/(D>=0)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h26 h29 h30 h32
  omega
 have hrp:(r>=e):=by
  clear h0 h2 h3 h4 h9 h10 h11 h13 h14 h16 h17 h18 h26 h29 h30 h32
  omega
 by_cases split0:v<=0
 ·by_cases split1:g / 32<=-1
  ·omega
  ·by_cases split2:(u / 2)-1*(z / 16)<=-1
   ·omega
   ·by_cases split3:w<=0
    ·by_cases split4:a / 2<=-1
     ·omega
     ·omega
    ·by_cases split4:(r-e) / 2<=0
     ·by_cases split5:i<=0
      ·omega
      ·by_cases split6:w<=1
       ·by_cases split7:a / 2<=-1
        ·omega
        ·omega
       ·omega
     ·omega
 ·by_cases split1:g / 32<=-1
  ·omega
  ·by_cases split2:e<=0
   ·omega
   ·by_cases split3:(u / 2)-1*(z / 16)<=-1
    ·omega
    ·by_cases split4:(r-e) / 2<=0
     ·omega
     ·omega
theorem pairCase1 (D a b e g i k r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 16)=0))
 (h14:(g>=0))
 (h17:((8*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h24:((g > 0)->((i+v)<=e)))
 (h27:((g > 0)->((w<=(r+i))\/((w=(((2*g)+a)-r))/\(w<=(((2*r)+i)-(4*v)))/\((5*w)<=(((((4*g)+(4*r))-(2*e))+(5*i))+2))))))
 (h29:(g>=4))
 (h30:(z=0))
 (h32:(g<=r))
 : 0<=(((((((((((0+(49*i))+((-53)*v))+(27*k))+(16*r))+((-42)*e))+((-22)*w))+(5*(a-(a % 2))))+(7*(g-(g % 32))))+((-4)*g))+(46*e))+(32*D)):=by
 have hfloor:(g>=16):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h14 h17 h18 h24 h27 h30 h32
  omega
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h17 h24 h27 h29 h30 h32
  omega
 have hc0:((g-(g % 32))>=(g-16)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h17 h18 h24 h27 h30 h32
  omega
 have hc1:((g=16)\/(g>=32)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h17 h18 h24 h27 h30 h32
  omega
 have hc2:((g ≠ 32)\/((g-(g % 32))=g)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h17 h18 h24 h27 h30 h32
  omega
 by_cases split0:u<=2
 ·omega
 ·by_cases split1:v<=0
  ·omega
  ·by_cases split2:a / 2<=4
   ·omega
   ·omega
theorem pairCase2 (D a b e g i k n r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 16)=0))
 (h14:(g>=0))
 (h17:((8*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h29:(g>=4))
 (h30:(z=0))
 (h33:((n-(n % 2))<=D))
 (h35:(u=0))
 (h37:(((((a+(2*g))-w)-r)<=(8*n))\/((((2*g)-r)-i)<=(16*n))))
 : 0<=(((((((((((0+(49*i))+((-53)*v))+(27*k))+(16*r))+((-42)*e))+((-22)*w))+(5*(a-(a % 2))))+(7*(g-(g % 32))))+((-4)*g))+(46*e))+(32*D)):=by
 have hfloor:(g>=16):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h14 h17 h18 h30 h33 h35 h37
  omega
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h17 h29 h30 h33 h35 h37
  omega
 have hc0:((g-(g % 32))>=(g-16)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h17 h18 h30 h33 h35 h37
  omega
 have hc1:((g=16)\/(g>=32)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h17 h18 h30 h33 h35 h37
  omega
 have hc2:((g ≠ 32)\/((g-(g % 32))=g)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h17 h18 h30 h33 h35 h37
  omega
 by_cases split0:a / 2<=-1
 ·omega
 ·by_cases split1:n / 2<=0
  ·omega
  ·omega
theorem pairCase3 (D a b e g i k r u v w z:ℤ)
 (h0:(i>=0))
 (h1:(b<=i))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h12:((v=1)->(a=1)))
 (h13:((g % 16)=0))
 (h14:(g>=0))
 (h17:((8*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h29:(g>=4))
 (h30:(z=0))
 (h32:(w=(((2*g)+a)-r)))
 (h33:(w<=(((2*r)+i)-(4*v))))
 (h34:((5*w)<=(((((4*g)+(4*r))-(2*e))+(5*i))+2)))
 : 0<=(((((((((((0+(49*i))+((-53)*v))+(27*k))+(16*r))+((-42)*e))+((-22)*w))+(5*(a-(a % 2))))+(7*(g-(g % 32))))+((-4)*g))+(46*e))+(32*D)):=by
 have hfloor:(g>=16):=by
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h14 h17 h18 h30 h32 h33 h34
  omega
 have hlod:(D>=(-1)):=by
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h17 h29 h30 h32 h33 h34
  omega
 have hc0:((g-(g % 32))>=(g-16)):=by
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h17 h18 h30 h32 h33 h34
  omega
 have hc1:((g=16)\/(g>=32)):=by
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h17 h18 h30 h32 h33 h34
  omega
 have hc2:((g ≠ 32)\/((g-(g % 32))=g)):=by
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h17 h18 h30 h32 h33 h34
  omega
 have hgd:((g=16)\/(g>=32)):=by
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h17 h18 h30 h32 h33 h34
  omega
 by_cases split0:v<=0
 ·by_cases split1:g / 32<=0
  ·by_cases split2:u<=2
   ·by_cases split3:u / 2<=0
    ·omega
    ·by_cases split4:(r-e) / 2<=6
     ·by_cases split5:i<=0
      ·by_cases split6:a / 2<=-1
       ·omega
       ·by_cases split7:k<=9
        ·omega
        ·omega
      ·by_cases split6:e<=0
       ·omega
       ·by_cases split7:a / 2<=-1
        ·omega
        ·by_cases split8:(r-e) / 2<=5
         ·omega
         ·by_cases split9:a / 2<=0
          ·omega
          ·omega
     ·by_cases split5:e<=0
      ·by_cases split6:a / 2<=0
       ·omega
       ·omega
      ·omega
   ·by_cases split3:e<=0
    ·by_cases split4:a / 2<=3
     ·by_cases split5:w<=24
      ·by_cases split6:a / 2<=2
       ·by_cases split7:(r-e) / 2<=6
        ·by_cases split8:a / 2<=0
         ·by_cases split9:(r-e) / 2<=5
          ·omega
          ·omega
         ·by_cases split9:(r-e) / 2<=5
          ·omega
          ·by_cases split10:w<=22
           ·omega
           ·by_cases split11:i<=0
            ·omega
            ·by_cases split12:a / 2<=1
             ·omega
             ·omega
        ·omega
       ·omega
      ·by_cases split6:i<=0
       ·omega
       ·by_cases split7:(r-e) / 2<=6
        ·omega
        ·omega
     ·omega
    ·by_cases split4:a / 2<=2
     ·by_cases split5:(r-e) / 2<=5
      ·by_cases split6:a / 2<=0
       ·by_cases split7:i<=0
        ·by_cases split8:w<=21
         ·by_cases split9:a / 2<=-1
          ·omega
          ·omega
         ·omega
        ·by_cases split8:a / 2<=-1
         ·omega
         ·by_cases split9:(r-e) / 2<=4
          ·omega
          ·omega
       ·omega
      ·by_cases split6:a / 2<=1
       ·omega
       ·by_cases split7:(r-e) / 2<=6
        ·by_cases split8:w<=23
         ·omega
         ·by_cases split9:i<=0
          ·omega
          ·omega
        ·omega
     ·omega
  ·by_cases split2:u<=7
   ·by_cases split3:g / 16<=2
    ·omega
    ·omega
   ·by_cases split3:u / 2<=3
    ·omega
    ·by_cases split4:i<=0
     ·by_cases split5:g / 32<=1
      ·by_cases split6:u<=8
       ·by_cases split7:a / 2<=-1
        ·omega
        ·omega
       ·omega
      ·omega
     ·by_cases split5:g / 32<=1
      ·omega
      ·omega
 ·by_cases split1:u<=7
  ·by_cases split2:g / 32<=0
   ·by_cases split3:u<=2
    ·by_cases split4:u / 2<=0
     ·omega
     ·omega
    ·omega
   ·omega
  ·omega
def pairInputs (D a b e g i k n r u v w z:ℤ):Prop:=
 (i>=0)/\
 (b<=i)/\
 (b>=0)/\
 (v>=0)/\
 ((i+v)<=1)/\
 (e>=0)/\
 (e<=1)/\
 (((r-e) % 2)=0)/\
 (r>=0)/\
 (k>=(-i))/\
 ((((4*v)-(3*i))+b)<=((2*k)-w))/\
 (a>=0)/\
 ((v=1)->(a=1))/\
 ((g % 16)=0)/\
 (g>=0)/\
 ((z % 16)=0)/\
 ((8*u)=(((z+k)-r)+w))/\
 ((-(u % 2))<=D)/\
 ((g > 0)->((i+v)<=e))/\
 ((g=0)->(((2*w)-(2*i))<=a))/\
 ((g > 0)->((w<=(r+i))\/((w=(((2*g)+a)-r))/\(w<=(((2*r)+i)-(4*v)))/\((5*w)<=(((((4*g)+(4*r))-(2*e))+(5*i))+2)))))/\
 (((g=0)/\(w<=(r+i))/\((v=1)->((r>=2)/\(w<=0)/\((w < 0)->((1-w)<=k)))))\/
  ((g>=4)/\(z=0)/\(g<=r))\/
  ((g>=4)/\(z=0)/\((n-(n % 2))<=D)/\(u=0)/\(((((a+(2*g))-w)-r)<=(8*n))\/((((2*g)-r)-i)<=(16*n))))\/
  ((g>=4)/\(z=0)/\(w=(((2*g)+a)-r))/\(w<=(((2*r)+i)-(4*v)))/\((5*w)<=(((((4*g)+(4*r))-(2*e))+(5*i))+2))))
theorem pairSite (D a b e g i k n r u v w z:ℤ) (h:pairInputs D a b e g i k n r u v w z) :
 0<=(((((((((((0+(49*i))+((-53)*v))+(27*k))+(16*r))+((-42)*e))+((-22)*w))+(5*(a-(a % 2))))+(7*(g-(g % 32))))+((-4)*g))+(46*(if (g > 0) then e else 0)))+(32*D)):=by
 rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h16,h17,h18,h24,h26,h27,cases0⟩
 rcases cases0 with h|h|h|h
 ·obtain ⟨h29,h30,h32⟩:=h
  rw [if_neg (show ¬ g > 0 by omega)]
  exact pairCase0 D a b e g i k r u v w z h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h16 h17 h18 h26 h29 h30 h32
 ·obtain ⟨h29,h30,h32⟩:=h
  rw [if_pos (show g > 0 by omega)]
  exact pairCase1 D a b e g i k r u v w z h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h17 h18 h24 h27 h29 h30 h32
 ·obtain ⟨h29,h30,h33,h35,h37⟩:=h
  rw [if_pos (show g > 0 by omega)]
  exact pairCase2 D a b e g i k n r u v w z h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h17 h18 h29 h30 h33 h35 h37
 ·obtain ⟨h29,h30,h32,h33,h34⟩:=h
  rw [if_pos (show g > 0 by omega)]
  exact pairCase3 D a b e g i k r u v w z h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h17 h18 h29 h30 h32 h33 h34
theorem upperCase0 (D a b e g i k r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 16)=0))
 (h14:(g>=0))
 (h16:((z % 16)=0))
 (h17:((8*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h26:((g=0)->(((2*w)-(2*i))<=a)))
 (h29:(g=0))
 (h30:(w<=(r+i)))
 : 0<=(((((((((0+(6*i))+((-6)*v))+(3*k))+(2*r))+((-4)*e))+((-3)*w))+(1*(a-(a % 2))))+(1*(g-(g % 32))))+(5*0)):=by
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h16 h17 h26 h29 h30
  omega
 have ht0:((((k-r)+w)<=(-8))\/(((k-r)+w)>=0)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h26 h29 h30
  omega
 have ht1:((((k-r)+w)<=0)\/(((k-r)+w)>=8)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h26 h29 h30
  omega
 have hd0:((((k-r)+w) ≠ 0)\/(D>=0)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h26 h29 h30
  omega
 have hrp:(r>=e):=by
  clear h0 h2 h3 h4 h9 h10 h11 h13 h14 h16 h17 h18 h26 h29 h30
  omega
 by_cases split0:g / 32<=-1
 ·omega
 ·by_cases split1:a / 2<=-1
  ·omega
  ·by_cases split2:e<=0
   ·omega
   ·by_cases split3:k<=1
    ·by_cases split4:v<=0
     ·by_cases split5:k<=0
      ·by_cases split6:i<=0
       ·omega
       ·by_cases split7:b<=0
        ·by_cases split8:w<=1
         ·omega
         ·by_cases split9:a / 2<=0
          ·omega
          ·omega
        ·by_cases split8:k<=-1
         ·omega
         ·omega
      ·omega
     ·omega
    ·omega
theorem upperCase1 (D a b e g i k r u v w:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 16)=0))
 (h14:(g>=0))
 (h18:((-(u % 2))<=D))
 (h27:((g > 0)->((w<=(r+i))\/((w=(((2*g)+a)-r))/\(w<=(((2*r)+i)-(4*v)))/\((5*w)<=(((((4*g)+(4*r))-(2*e))+(5*i))+2))))))
 (h29:(g>=4))
 (h32:(g<=r))
 : 0<=(((((((((0+(6*i))+((-6)*v))+(3*k))+(2*r))+((-4)*e))+((-3)*w))+(1*(a-(a % 2))))+(1*(g-(g % 32))))+(5*e)):=by
 have hfloor:(g>=16):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h14 h18 h27 h32
  omega
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h27 h29 h32
  omega
 have hc0:((g-(g % 32))>=(g-16)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h18 h27 h32
  omega
 have hc1:((g=16)\/(g>=32)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h18 h27 h32
  omega
 have hc2:((g ≠ 32)\/((g-(g % 32))=g)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h18 h27 h32
  omega
 omega
theorem upperCase2 (D a b e g i k r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 16)=0))
 (h14:(g>=0))
 (h15:(z>=0))
 (h17:((8*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h29:(g>=4))
 (h35:(u=0))
 : 0<=(((((((((0+(6*i))+((-6)*v))+(3*k))+(2*r))+((-4)*e))+((-3)*w))+(1*(a-(a % 2))))+(1*(g-(g % 32))))+(5*e)):=by
 have hfloor:(g>=16):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h14 h15 h17 h18 h35
  omega
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h15 h17 h29 h35
  omega
 have hc0:((g-(g % 32))>=(g-16)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h15 h17 h18 h35
  omega
 have hc1:((g=16)\/(g>=32)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h15 h17 h18 h35
  omega
 have hc2:((g ≠ 32)\/((g-(g % 32))=g)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h15 h17 h18 h35
  omega
 by_cases split0:a / 2<=-1
 ·omega
 ·omega
theorem upperCase3 (D a b e g i k r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 16)=0))
 (h14:(g>=0))
 (h17:((8*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h29:(g>=4))
 (h30:(z=0))
 (h32:(w=(((2*g)+a)-r)))
 (h33:(w<=(((2*r)+i)-(4*v))))
 (h34:((5*w)<=(((((4*g)+(4*r))-(2*e))+(5*i))+2)))
 (h35:((v=1)->(a=1)))
 : 0<=(((((((((0+(6*i))+((-6)*v))+(3*k))+(2*r))+((-4)*e))+((-3)*w))+(1*(a-(a % 2))))+(1*(g-(g % 32))))+(5*e)):=by
 have hfloor:(g>=16):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h14 h17 h18 h30 h32 h33 h34 h35
  omega
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h29 h30 h32 h33 h34 h35
  omega
 have hc0:((g-(g % 32))>=(g-16)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h17 h18 h30 h32 h33 h34 h35
  omega
 have hc1:((g=16)\/(g>=32)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h17 h18 h30 h32 h33 h34 h35
  omega
 have hc2:((g ≠ 32)\/((g-(g % 32))=g)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h17 h18 h30 h32 h33 h34 h35
  omega
 have hgd:((g=16)\/(g>=32)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h17 h18 h30 h32 h33 h34 h35
  omega
 by_cases split0:v<=0
 ·by_cases split1:g / 32<=0
  ·by_cases split2:u<=2
   ·by_cases split3:u / 2<=0
    ·omega
    ·by_cases split4:b<=0
     ·by_cases split5:(r-e) / 2<=6
      ·by_cases split6:e<=0
       ·omega
       ·by_cases split7:i<=0
        ·by_cases split8:a / 2<=-1
         ·omega
         ·by_cases split9:k<=9
          ·omega
          ·omega
        ·by_cases split8:a / 2<=-1
         ·omega
         ·by_cases split9:(r-e) / 2<=5
          ·omega
          ·by_cases split10:a / 2<=0
           ·omega
           ·omega
      ·by_cases split6:a / 2<=0
       ·omega
       ·omega
     ·by_cases split5:(r-e) / 2<=6
      ·by_cases split6:e<=0
       ·omega
       ·by_cases split7:a / 2<=-1
        ·omega
        ·omega
      ·omega
   ·by_cases split3:u / 2<=1
    ·by_cases split4:a / 2<=-1
     ·omega
     ·by_cases split5:(r-e) / 2<=5
      ·by_cases split6:i<=0
       ·by_cases split7:w<=21
        ·omega
        ·omega
       ·by_cases split7:e<=0
        ·omega
        ·by_cases split8:(r-e) / 2<=4
         ·omega
         ·by_cases split9:b<=5
          ·by_cases split10:a / 2<=0
           ·omega
           ·omega
          ·omega
      ·by_cases split6:b<=4
       ·by_cases split7:a / 2<=0
        ·omega
        ·by_cases split8:b<=3
         ·by_cases split9:i<=0
          ·by_cases split10:w<=22
           ·omega
           ·by_cases split11:e<=0
            ·by_cases split12:a / 2<=1
             ·omega
             ·omega
            ·omega
          ·by_cases split10:a / 2<=1
           ·omega
           ·omega
         ·by_cases split9:a / 2<=1
          ·by_cases split10:i<=0
           ·by_cases split11:w<=22
            ·omega
            ·omega
           ·omega
          ·omega
       ·omega
    ·omega
  ·by_cases split2:a / 2<=-1
   ·omega
   ·omega
 ·by_cases split1:b<=3
  ·by_cases split2:u<=2
   ·omega
   ·omega
  ·omega
def upperInputs (D a b e g i k r u v w z:ℤ):Prop:=
 (i>=0)/\
 (b>=0)/\
 (v>=0)/\
 ((i+v)<=1)/\
 (e>=0)/\
 (e<=1)/\
 (((r-e) % 2)=0)/\
 (r>=0)/\
 (k>=(-i))/\
 ((((4*v)-(3*i))+b)<=((2*k)-w))/\
 (a>=0)/\
 ((g % 16)=0)/\
 (g>=0)/\
 (z>=0)/\
 ((z % 16)=0)/\
 ((8*u)=(((z+k)-r)+w))/\
 ((-(u % 2))<=D)/\
 ((g=0)->(((2*w)-(2*i))<=a))/\
 ((g > 0)->((w<=(r+i))\/((w=(((2*g)+a)-r))/\(w<=(((2*r)+i)-(4*v)))/\((5*w)<=(((((4*g)+(4*r))-(2*e))+(5*i))+2)))))/\
 (((g=0)/\(w<=(r+i)))\/
  ((g>=4)/\(g<=r))\/
  ((g>=4)/\(u=0))\/
  ((g>=4)/\(z=0)/\(w=(((2*g)+a)-r))/\(w<=(((2*r)+i)-(4*v)))/\((5*w)<=(((((4*g)+(4*r))-(2*e))+(5*i))+2))/\((v=1)->(a=1))))
theorem upperSite (D a b e g i k r u v w z:ℤ) (h:upperInputs D a b e g i k r u v w z) :
 0<=(((((((((0+(6*i))+((-6)*v))+(3*k))+(2*r))+((-4)*e))+((-3)*w))+(1*(a-(a % 2))))+(1*(g-(g % 32))))+(5*(if (g > 0) then e else 0))):=by
 rcases h with ⟨h0,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h13,h14,h15,h16,h17,h18,h26,h27,cases0⟩
 rcases cases0 with h|h|h|h
 ·obtain ⟨h29,h30⟩:=h
  rw [if_neg (show ¬ g > 0 by omega)]
  exact upperCase0 D a b e g i k r u v w z h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h16 h17 h18 h26 h29 h30
 ·obtain ⟨h29,h32⟩:=h
  rw [if_pos (show g > 0 by omega)]
  exact upperCase1 D a b e g i k r u v w h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h18 h27 h29 h32
 ·obtain ⟨h29,h35⟩:=h
  rw [if_pos (show g > 0 by omega)]
  exact upperCase2 D a b e g i k r u v w z h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h15 h17 h18 h29 h35
 ·obtain ⟨h29,h30,h32,h33,h34,h35⟩:=h
  rw [if_pos (show g > 0 by omega)]
  exact upperCase3 D a b e g i k r u v w z h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h18 h29 h30 h32 h33 h34 h35
theorem edgeCase0 (D a b e g i k r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 16)=0))
 (h14:(g>=0))
 (h16:((z % 16)=0))
 (h17:((4*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h33:(g=0))
 (h34:(w<=(r+i)))
 (h35:((w < 0)->((-w)<=k)))
 (h36:((v=1)->((r>=2)/\(w<=0)/\((w < 0)->((1-w)<=k)))))
 (h37:(((-((k-r)+w))<=(4*D))\/(((k-r)+w)<=(4*D))))
 : 0<=(((((((((0+(9*i))+((-9)*v))+(3*k))+(4*r))+((-6)*e))+((-1)*w))+(2*(g-(g % 32))))+((-3)*g))+(8*D)):=by
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h16 h17 h33 h34 h35 h36 h37
  omega
 have ht0:((((k-r)+w)<=(-4))\/(((k-r)+w)>=0)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h33 h34 h35 h36 h37
  omega
 have ht1:((((k-r)+w)<=0)\/(((k-r)+w)>=4)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h33 h34 h35 h36 h37
  omega
 have hd0:((((k-r)+w) ≠ 0)\/(D>=0)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h33 h34 h35 h36 h37
  omega
 have hrp:(r>=e):=by
  clear h0 h2 h3 h4 h9 h10 h11 h13 h14 h16 h17 h18 h33 h34 h35 h36 h37
  omega
 omega
theorem edgeCase1 (D a b e g i k r u v w:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 16)=0))
 (h14:(g>=0))
 (h18:((-(u % 2))<=D))
 (h28:((g > 0)->((i+v)<=e)))
 (h33:(g>=4))
 (h36:(g<=r))
 (h37:(((2*g)<=(w+r))\/(((2*g)-i)<=r)))
 : 0<=(((((((((0+(9*i))+((-9)*v))+(3*k))+(4*r))+((-6)*e))+((-1)*w))+(2*(g-(g % 32))))+((-3)*g))+(8*D)):=by
 have hfloor:(g>=16):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h14 h18 h28 h36 h37
  omega
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h28 h33 h36 h37
  omega
 have hc0:((g-(g % 32))>=(g-16)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h18 h28 h36 h37
  omega
 have hc1:((g=16)\/(g>=32)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h18 h28 h36 h37
  omega
 have hc2:((g ≠ 32)\/((g-(g % 32))=g)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h18 h28 h36 h37
  omega
 omega
theorem edgeCase2 (D a b e g i k n r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 16)=0))
 (h14:(g>=0))
 (h17:((4*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h22:(((g=16)/\(u=0)/\(n > 0))->((D>=2)/\((n>=4)->(D>=6)))))
 (h33:(g>=4))
 (h34:(z=0))
 (h35:((v=1)->(e=1)))
 (h37:((g-(4*D))<=(r+i)))
 (h38:((v=1)->(r>=2)))
 (h39:(u=0))
 (h41:(((((a+(2*g))-w)-r)<=(4*n))\/((((2*g)-r)-i)<=(8*n))))
 : 0<=(((((((((0+(9*i))+((-9)*v))+(3*k))+(4*r))+((-6)*e))+((-1)*w))+(2*(g-(g % 32))))+((-3)*g))+(8*D)):=by
 have hfloor:(g>=16):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h14 h17 h18 h22 h34 h35 h37 h38 h39 h41
  omega
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h22 h33 h34 h35 h37 h38 h39 h41
  omega
 have hc0:((g-(g % 32))>=(g-16)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h17 h18 h22 h34 h35 h37 h38 h39 h41
  omega
 have hc1:((g=16)\/(g>=32)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h17 h18 h22 h34 h35 h37 h38 h39 h41
  omega
 have hc2:((g ≠ 32)\/((g-(g % 32))=g)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h17 h18 h22 h34 h35 h37 h38 h39 h41
  omega
 by_cases split0:(r-e) / 2<=-1
 ·omega
 ·by_cases split1:(r-e) / 2<=0
  ·by_cases split2:b<=0
   ·by_cases split3:w<=0
    ·omega
    ·by_cases split4:g / 32<=0
     ·omega
     ·omega
   ·by_cases split3:g / 32<=0
    ·omega
    ·omega
  ·by_cases split2:(r-e) / 2<=3
   ·by_cases split3:w<=5
    ·by_cases split4:g / 32<=0
     ·omega
     ·omega
    ·omega
   ·by_cases split3:v<=0
    ·omega
    ·by_cases split4:w<=4
     ·omega
     ·omega
theorem edgeCase3 (D a b e g i k r u v w z:ℤ)
 (h0:(i>=0))
 (h1:(b<=i))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 16)=0))
 (h14:(g>=0))
 (h17:((4*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h33:(g>=4))
 (h34:(z=0))
 (h35:((v=1)->(e=1)))
 (h36:(w=(((2*g)+a)-r)))
 (h37:(w<=(((2*r)+i)-(4*v))))
 : 0<=(((((((((0+(9*i))+((-9)*v))+(3*k))+(4*r))+((-6)*e))+((-1)*w))+(2*(g-(g % 32))))+((-3)*g))+(8*D)):=by
 have hfloor:(g>=16):=by
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h14 h17 h18 h34 h35 h36 h37
  omega
 have hlod:(D>=(-1)):=by
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h33 h34 h35 h36 h37
  omega
 have hc0:((g-(g % 32))>=(g-16)):=by
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h17 h18 h34 h35 h36 h37
  omega
 have hc1:((g=16)\/(g>=32)):=by
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h17 h18 h34 h35 h36 h37
  omega
 have hc2:((g ≠ 32)\/((g-(g % 32))=g)):=by
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h17 h18 h34 h35 h36 h37
  omega
 have hgd:((g=16)\/(g>=32)):=by
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h17 h18 h34 h35 h36 h37
  omega
 by_cases split0:v<=0
 ·by_cases split1:u<=5
  ·by_cases split2:g / 32<=0
   ·by_cases split3:(r-e) / 2<=5
    ·by_cases split4:i<=0
     ·omega
     ·by_cases split5:w<=21
      ·by_cases split6:u<=4
       ·omega
       ·omega
      ·omega
    ·omega
   ·omega
  ·by_cases split2:u / 2<=2
   ·omega
   ·omega
 ·by_cases split1:u<=3
  ·omega
  ·by_cases split2:u / 2<=1
   ·omega
   ·by_cases split3:(r-e) / 2<=5
    ·omega
    ·by_cases split4:u<=5
     ·by_cases split5:w<=20
      ·by_cases split6:u<=4
       ·omega
       ·omega
      ·omega
     ·omega
def edgeInputs (D a b e g i k n r u v w z:ℤ):Prop:=
 (i>=0)/\
 (b<=i)/\
 (b>=0)/\
 (v>=0)/\
 ((i+v)<=1)/\
 (e>=0)/\
 (e<=1)/\
 (((r-e) % 2)=0)/\
 (r>=0)/\
 (k>=(-i))/\
 ((((4*v)-(3*i))+b)<=((2*k)-w))/\
 (a>=0)/\
 ((g % 16)=0)/\
 (g>=0)/\
 ((z % 16)=0)/\
 ((4*u)=(((z+k)-r)+w))/\
 ((-(u % 2))<=D)/\
 (((g=16)/\(u=0)/\(n > 0))->((D>=2)/\((n>=4)->(D>=6))))/\
 ((g > 0)->((i+v)<=e))/\
 (((g=0)/\(w<=(r+i))/\((w < 0)->((-w)<=k))/\((v=1)->((r>=2)/\(w<=0)/\((w < 0)->((1-w)<=k))))/\(((-((k-r)+w))<=(4*D))\/(((k-r)+w)<=(4*D))))\/
  ((g>=4)/\(g<=r)/\(((2*g)<=(w+r))\/(((2*g)-i)<=r)))\/
  ((g>=4)/\(z=0)/\((v=1)->(e=1))/\((g-(4*D))<=(r+i))/\((v=1)->(r>=2))/\(u=0)/\(((((a+(2*g))-w)-r)<=(4*n))\/((((2*g)-r)-i)<=(8*n))))\/
  ((g>=4)/\(z=0)/\((v=1)->(e=1))/\(w=(((2*g)+a)-r))/\(w<=(((2*r)+i)-(4*v)))))
theorem edgeSite (D a b e g i k n r u v w z:ℤ) (h:edgeInputs D a b e g i k n r u v w z) :
 0<=(((((((((0+(9*i))+((-9)*v))+(3*k))+(4*r))+((-6)*e))+((-1)*w))+(2*(g-(g % 32))))+((-3)*g))+(8*D)):=by
 rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h13,h14,h16,h17,h18,h22,h28,cases0⟩
 rcases cases0 with h|h|h|h
 ·obtain ⟨h33,h34,h35,h36,h37⟩:=h
  exact edgeCase0 D a b e g i k r u v w z h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h16 h17 h18 h33 h34 h35 h36 h37
 ·obtain ⟨h33,h36,h37⟩:=h
  exact edgeCase1 D a b e g i k r u v w h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h18 h28 h33 h36 h37
 ·obtain ⟨h33,h34,h35,h37,h38,h39,h41⟩:=h
  exact edgeCase2 D a b e g i k n r u v w z h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h18 h22 h33 h34 h35 h37 h38 h39 h41
 ·obtain ⟨h33,h34,h35,h36,h37⟩:=h
  exact edgeCase3 D a b e g i k r u v w z h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h18 h33 h34 h35 h36 h37
theorem rangeCase0 (D a b e g i k r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 32)=0))
 (h14:(g>=0))
 (h16:((z % 32)=0))
 (h17:((4*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h19:((((a+(2*g))-(2*w))<=k)\/((r-(2*w))<=(2*k))))
 (h20:(((g=0)/\(v=1))->((k=(1-(2*w)))\/(((2+r)-(2*w))<=(2*k)))))
 (h29:(g=0))
 (h30:(w<=(r+i)))
 (h32:((v=1)->((r>=2)/\(w<=0)/\((w < 0)->((1-w)<=k)))))
 (h33:(((-((k-r)+w))<=(4*D))\/(((k-r)+w)<=(4*D))))
 : 0<=((((((((0+(6*i))+((-20)*v))+(5*k))+(5*r))+(2*e))+((-1)*w))+((-5)*g))+(20*D)):=by
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h16 h17 h19 h20 h29 h30 h32 h33
  omega
 have ht0:((((k-r)+w)<=(-4))\/(((k-r)+w)>=0)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h19 h20 h29 h30 h32 h33
  omega
 have ht1:((((k-r)+w)<=0)\/(((k-r)+w)>=4)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h19 h20 h29 h30 h32 h33
  omega
 have hd0:((((k-r)+w) ≠ 0)\/(D>=0)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h19 h20 h29 h30 h32 h33
  omega
 have hrp:(r>=e):=by
  clear h0 h2 h3 h4 h9 h10 h11 h13 h14 h16 h17 h18 h19 h20 h29 h30 h32 h33
  omega
 by_cases split0:b<=0
 ·by_cases split1:v<=0
  ·by_cases split2:(r-e) / 2<=1
   ·omega
   ·omega
  ·by_cases split2:(r-e) / 2<=2
   ·omega
   ·omega
 ·omega
theorem rangeCase1 (D a b e g i k r u v w:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 32)=0))
 (h14:(g>=0))
 (h18:((-(u % 2))<=D))
 (h29:(g>=4))
 (h32:(g<=r))
 (h33:(((2*g)<=(w+r))\/(((2*g)-i)<=r)))
 : 0<=((((((((0+(6*i))+((-20)*v))+(5*k))+(5*r))+(2*e))+((-1)*w))+((-5)*g))+(20*D)):=by
 have hfloor:(g>=32):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h14 h18 h32 h33
  omega
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h29 h32 h33
  omega
 omega
theorem rangeCase2 (D a b e g i k r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 32)=0))
 (h14:(g>=0))
 (h17:((4*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h24:((g > 0)->((i+v)<=e)))
 (h29:(g>=4))
 (h30:(z=0))
 (h33:((g-(4*D))<=(r+i)))
 (h34:((v=1)->(r>=2)))
 (h35:(u=0))
 : 0<=((((((((0+(6*i))+((-20)*v))+(5*k))+(5*r))+(2*e))+((-1)*w))+((-5)*g))+(20*D)):=by
 have hfloor:(g>=32):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h14 h17 h18 h24 h30 h33 h34 h35
  omega
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h24 h29 h30 h33 h34 h35
  omega
 by_cases split0:v<=0
 ·by_cases split1:i<=0
  ·omega
  ·by_cases split2:(D)-8*(g / 32)<=-1
   ·omega
   ·omega
 ·by_cases split1:(D)-8*(g / 32)<=-1
  ·by_cases split2:(r-e) / 2<=1
   ·omega
   ·by_cases split3:(D)-8*(g / 32)<=-2
    ·by_cases split4:(r-e) / 2<=3
     ·omega
     ·by_cases split5:(D)-8*(g / 32)<=-3
      ·omega
      ·omega
    ·omega
  ·omega
theorem rangeCase3 (D a b e g i k r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 32)=0))
 (h14:(g>=0))
 (h17:((4*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h29:(g>=4))
 (h30:(z=0))
 (h32:(w=(((2*g)+a)-r)))
 (h34:((5*w)<=(((((4*g)+(4*r))-(2*e))+(5*i))+2)))
 (h35:((v=1)->(a=1)))
 : 0<=((((((((0+(6*i))+((-20)*v))+(5*k))+(5*r))+(2*e))+((-1)*w))+((-5)*g))+(20*D)):=by
 have hfloor:(g>=32):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h14 h17 h18 h30 h32 h34 h35
  omega
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h29 h30 h32 h34 h35
  omega
 have hgd:((g=32)\/(g>=64)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h17 h18 h30 h32 h34 h35
  omega
 by_cases split0:u<=21
 ·by_cases split1:u<=11
  ·by_cases split2:v<=0
   ·by_cases split3:(r-e) / 2<=10
    ·by_cases split4:w<=43
     ·by_cases split5:i<=0
      ·omega
      ·by_cases split6:u<=10
       ·omega
       ·omega
     ·omega
    ·by_cases split4:u<=10
     ·by_cases split5:u / 2<=4
      ·by_cases split6:(r-e) / 2<=11
       ·omega
       ·by_cases split7:u<=8
        ·omega
        ·omega
      ·omega
     ·by_cases split5:w<=43
      ·omega
      ·by_cases split6:i<=0
       ·omega
       ·by_cases split7:e<=0
        ·by_cases split8:(r-e) / 2<=11
         ·by_cases split9:w<=44
          ·omega
          ·omega
         ·omega
        ·omega
   ·by_cases split3:(r-e) / 2<=10
    ·omega
    ·by_cases split4:e<=0
     ·by_cases split5:(r-e) / 2<=11
      ·omega
      ·by_cases split6:u<=10
       ·by_cases split7:u / 2<=4
        ·by_cases split8:(r-e) / 2<=12
         ·omega
         ·by_cases split9:u<=8
          ·omega
          ·omega
        ·omega
       ·omega
     ·by_cases split5:u<=9
      ·by_cases split6:(r-e) / 2<=12
       ·omega
       ·omega
      ·by_cases split6:u / 2<=4
       ·omega
       ·omega
  ·by_cases split2:e<=0
   ·by_cases split3:b<=6
    ·by_cases split4:u / 2<=5
     ·omega
     ·omega
    ·omega
   ·omega
 ·by_cases split1:i<=0
  ·by_cases split2:v<=0
   ·omega
   ·by_cases split3:g / 32<=2
    ·by_cases split4:e<=0
     ·by_cases split5:u / 2<=10
      ·omega
      ·omega
     ·omega
    ·omega
  ·by_cases split2:u<=23
   ·by_cases split3:g / 32<=2
    ·omega
    ·omega
   ·omega
def rangeInputs (D a b e g i k r u v w z:ℤ):Prop:=
 (i>=0)/\
 (b>=0)/\
 (v>=0)/\
 ((i+v)<=1)/\
 (e>=0)/\
 (e<=1)/\
 (((r-e) % 2)=0)/\
 (r>=0)/\
 (k>=(-i))/\
 ((((4*v)-(3*i))+b)<=((2*k)-w))/\
 (a>=0)/\
 ((g % 32)=0)/\
 (g>=0)/\
 ((z % 32)=0)/\
 ((4*u)=(((z+k)-r)+w))/\
 ((-(u % 2))<=D)/\
 ((((a+(2*g))-(2*w))<=k)\/((r-(2*w))<=(2*k)))/\
 (((g=0)/\(v=1))->((k=(1-(2*w)))\/(((2+r)-(2*w))<=(2*k))))/\
 ((g > 0)->((i+v)<=e))/\
 (((g=0)/\(w<=(r+i))/\((v=1)->((r>=2)/\(w<=0)/\((w < 0)->((1-w)<=k))))/\(((-((k-r)+w))<=(4*D))\/(((k-r)+w)<=(4*D))))\/
  ((g>=4)/\(g<=r)/\(((2*g)<=(w+r))\/(((2*g)-i)<=r)))\/
  ((g>=4)/\(z=0)/\((g-(4*D))<=(r+i))/\((v=1)->(r>=2))/\(u=0))\/
  ((g>=4)/\(z=0)/\(w=(((2*g)+a)-r))/\((5*w)<=(((((4*g)+(4*r))-(2*e))+(5*i))+2))/\((v=1)->(a=1))))
theorem rangeSite (D a b e g i k r u v w z:ℤ) (h:rangeInputs D a b e g i k r u v w z) :
 0<=((((((((0+(6*i))+((-20)*v))+(5*k))+(5*r))+(2*e))+((-1)*w))+((-5)*g))+(20*D)):=by
 rcases h with ⟨h0,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h13,h14,h16,h17,h18,h19,h20,h24,cases0⟩
 rcases cases0 with h|h|h|h
 ·obtain ⟨h29,h30,h32,h33⟩:=h
  exact rangeCase0 D a b e g i k r u v w z h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h16 h17 h18 h19 h20 h29 h30 h32 h33
 ·obtain ⟨h29,h32,h33⟩:=h
  exact rangeCase1 D a b e g i k r u v w h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h18 h29 h32 h33
 ·obtain ⟨h29,h30,h33,h34,h35⟩:=h
  exact rangeCase2 D a b e g i k r u v w z h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h18 h24 h29 h30 h33 h34 h35
 ·obtain ⟨h29,h30,h32,h34,h35⟩:=h
  exact rangeCase3 D a b e g i k r u v w z h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h18 h29 h30 h32 h34 h35
theorem lowCase0 (D a b e g i k r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 16)=0))
 (h14:(g>=0))
 (h16:((z % 16)=0))
 (h17:((2*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h29:(g=0))
 (h30:(w<=(r+i)))
 (h31:((w < 0)->((-w)<=k)))
 : 0<=((((((((0+(10*i))+(3*k))+(2*r))+((-3)*e))+((-1)*w))+((-2)*g))+(4*D))+(2*0)):=by
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h16 h17 h29 h30 h31
  omega
 have ht0:((((k-r)+w)<=(-2))\/(((k-r)+w)>=0)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h29 h30 h31
  omega
 have ht1:((((k-r)+w)<=0)\/(((k-r)+w)>=2)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h29 h30 h31
  omega
 have hd0:((((k-r)+w) ≠ 0)\/(D>=0)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h29 h30 h31
  omega
 have hrp:(r>=e):=by
  clear h0 h2 h3 h4 h9 h10 h11 h13 h14 h16 h17 h18 h29 h30 h31
  omega
 by_cases split0:i<=0
 ·by_cases split1:(r-e) / 2<=0
  ·omega
  ·by_cases split2:(u)-8*(z / 16)<=-2
   ·omega
   ·omega
 ·omega
theorem lowCase1 (D a b e g i k r u v w:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 16)=0))
 (h14:(g>=0))
 (h18:((-(u % 2))<=D))
 (h22:((w<=(r+i))\/(((2*w)+e)<=((r+(2*g))+(2*i)))\/(((10*w)+(4*e))<=((((8*r)+(8*g))+(10*i))+4))))
 (h29:(g>=4))
 (h32:(g<=r))
 : 0<=((((((((0+(10*i))+(3*k))+(2*r))+((-3)*e))+((-1)*w))+((-2)*g))+(4*D))+(2*(if (((((2*r)-w)+(2*i))-(4*v))<=0) then 0 else ((((2*r)-w)+(2*i))-(4*v))))):=by
 have hfloor:(g>=16):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h14 h18 h22 h32
  omega
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h22 h29 h32
  omega
 omega
theorem lowCase2 (D a b e g i k r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 16)=0))
 (h14:(g>=0))
 (h17:((2*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h29:(g>=4))
 (h30:(z=0))
 (h33:((g-(2*D))<=(r+i)))
 (h35:(u=0))
 : 0<=((((((((0+(10*i))+(3*k))+(2*r))+((-3)*e))+((-1)*w))+((-2)*g))+(4*D))+(2*(if (((((2*r)-w)+(2*i))-(4*v))<=0) then 0 else ((((2*r)-w)+(2*i))-(4*v))))):=by
 have hfloor:(g>=16):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h14 h17 h18 h30 h33 h35
  omega
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h29 h30 h33 h35
  omega
 by_cases split0:v<=0
 ·by_cases split1:(r-e) / 2<=-1
  ·omega
  ·omega
 ·omega
theorem lowCase3 (D a b e g i k r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 16)=0))
 (h14:(g>=0))
 (h17:((2*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h29:(g>=4))
 (h30:(z=0))
 (h32:(w=(((2*g)+a)-r)))
 (h34:((5*w)<=(((((4*g)+(4*r))-(2*e))+(5*i))+2)))
 : 0<=((((((((0+(10*i))+(3*k))+(2*r))+((-3)*e))+((-1)*w))+((-2)*g))+(4*D))+(2*(if (((((2*r)-w)+(2*i))-(4*v))<=0) then 0 else ((((2*r)-w)+(2*i))-(4*v))))):=by
 have hfloor:(g>=16):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h14 h17 h18 h30 h32 h34
  omega
 have hlod:(D>=(-1)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h29 h30 h32 h34
  omega
 have hgd:((g=16)\/(g>=32)):=by
  clear h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h17 h18 h30 h32 h34
  omega
 by_cases split0:v<=0
 ·by_cases split1:3*(u / 2)-1*g<=-2
  ·by_cases split2:3*((r-e) / 2)-1*g<=0
   ·by_cases split3:e<=0
    ·omega
    ·by_cases split4:3*(r)-2*g<=1
     ·by_cases split5:k-r<=-1
      ·by_cases split6:3*(u / 2)-1*g<=-3
       ·omega
       ·omega
      ·omega
     ·by_cases split5:3*((r-e) / 2)-1*g<=-1
      ·omega
      ·by_cases split6:i<=0
       ·by_cases split7:3*(w)-4*g<=0
        ·by_cases split8:3*(u / 2)-1*g<=-3
         ·omega
         ·omega
        ·omega
       ·omega
   ·omega
  ·by_cases split2:3*(r)-2*g<=2
   ·by_cases split3:3*((r-e) / 2)-1*g<=-1
    ·by_cases split4:3*(u)-2*g<=-1
     ·by_cases split5:k-r<=-1
      ·omega
      ·omega
     ·by_cases split5:3*(r)-2*g<=0
      ·by_cases split6:e<=0
       ·omega
       ·by_cases split7:3*((r-e) / 2)-1*g<=-2
        ·omega
        ·omega
      ·omega
    ·by_cases split4:3*(r)-2*g<=0
     ·by_cases split5:(r-e) / 2<=10
      ·by_cases split6:(r-e) / 2<=5
       ·omega
       ·omega
      ·by_cases split6:D<=-1
       ·by_cases split7:k-r<=0
        ·by_cases split8:i<=0
         ·omega
         ·omega
        ·by_cases split8:3*(u / 2)-1*g<=-1
         ·omega
         ·omega
       ·omega
     ·by_cases split5:3*(u / 2)-1*g<=-1
      ·by_cases split6:3*((r-e) / 2)-1*g<=0
       ·omega
       ·omega
      ·omega
   ·by_cases split3:3*(u)-2*g<=0
    ·omega
    ·omega
 ·by_cases split1:3*((r-e) / 2)-1*g<=-2
  ·omega
  ·omega
def lowInputs (D a b e g i k r u v w z:ℤ):Prop:=
 (i>=0)/\
 (b>=0)/\
 (v>=0)/\
 ((i+v)<=1)/\
 (e>=0)/\
 (e<=1)/\
 (((r-e) % 2)=0)/\
 (r>=0)/\
 (k>=(-i))/\
 ((((4*v)-(3*i))+b)<=((2*k)-w))/\
 (a>=0)/\
 ((g % 16)=0)/\
 (g>=0)/\
 ((z % 16)=0)/\
 ((2*u)=(((z+k)-r)+w))/\
 ((-(u % 2))<=D)/\
 ((w<=(r+i))\/(((2*w)+e)<=((r+(2*g))+(2*i)))\/(((10*w)+(4*e))<=((((8*r)+(8*g))+(10*i))+4)))/\
 (((g=0)/\(w<=(r+i))/\((w < 0)->((-w)<=k)))\/
  ((g>=4)/\(g<=r))\/
  ((g>=4)/\(z=0)/\((g-(2*D))<=(r+i))/\(u=0))\/
  ((g>=4)/\(z=0)/\(w=(((2*g)+a)-r))/\((5*w)<=(((((4*g)+(4*r))-(2*e))+(5*i))+2))))
theorem lowSite (D a b e g i k r u v w z:ℤ) (h:lowInputs D a b e g i k r u v w z) :
 0<=((((((((0+(10*i))+(3*k))+(2*r))+((-3)*e))+((-1)*w))+((-2)*g))+(4*D))+(2*(if (g=0) then 0 else (if (((((2*r)-w)+(2*i))-(4*v))<=0) then 0 else ((((2*r)-w)+(2*i))-(4*v)))))):=by
 rcases h with ⟨h0,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h13,h14,h16,h17,h18,h22,cases0⟩
 rcases cases0 with h|h|h|h
 ·obtain ⟨h29,h30,h31⟩:=h
  rw [if_pos (show g=0 by omega)]
  exact lowCase0 D a b e g i k r u v w z h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h16 h17 h18 h29 h30 h31
 ·obtain ⟨h29,h32⟩:=h
  rw [if_neg (show ¬ g=0 by omega)]
  exact lowCase1 D a b e g i k r u v w h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h18 h22 h29 h32
 ·obtain ⟨h29,h30,h33,h35⟩:=h
  rw [if_neg (show ¬ g=0 by omega)]
  exact lowCase2 D a b e g i k r u v w z h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h18 h29 h30 h33 h35
 ·obtain ⟨h29,h30,h32,h34⟩:=h
  rw [if_neg (show ¬ g=0 by omega)]
  exact lowCase3 D a b e g i k r u v w z h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h18 h29 h30 h32 h34
theorem volumeCase0 (C D H a b chi d2 e g i k r u v w y z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 32)=0))
 (h14:(g>=0))
 (h16:((z % 32)=0))
 (h17:((1*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h19:((((a+(2*g))-(2*w))<=k)\/((r-(2*w))<=(2*k))))
 (h26:((g=0)->(((2*w)-(2*i))<=a)))
 (h30:(((e+u) % 8)<=1))
 (h32:(((-2)*((e+u) % 8))<=d2))
 (h33:(((a-y)+(4*C))=((2*r)-H)))
 (h34:(C>=0))
 (h35:((2*C)<=(r+i)))
 (h36:(y>=0))
 (h37:(y<=1))
 (h38:((chi % 2)=0))
 (h39:(((-C)-1)<=chi))
 (h41:((((D+u)=(chi+g))/\((D+u)<=(((((((z+a)+(2*g))-w)-r)+(4*C))-e)-y)))\/(((chi+g)=(((((((z+a)+(2*g))-w)-r)+(4*C))-e)-y))/\((chi+g)<=(D+u)))\/(((D+u)=(((((((z+a)+(2*g))-w)-r)+(4*C))-e)-y))/\((D+u)<=(chi+g)))))
 (h42:(H>=(-i)))
 (h43:(((H-w) % 2)=0))
 (h44:(g=0))
 : 0<=((((((((((0+(2*i))+(2*k))+(2*r))+((-1)*w))+(1*(g-(g % 64))))+((-1)*g))+(1*0))+(1*d2))+(1*chi))+((-1)*H)):=by
 lia
theorem volumeCase1 (C D H a b chi d2 e g i k r u v w y z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 32)=0))
 (h14:(g>=0))
 (h17:((1*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h30:(((e+u) % 8)<=1))
 (h32:(((-2)*((e+u) % 8))<=d2))
 (h33:(((a-y)+(4*C))=((2*r)-H)))
 (h34:(C>=0))
 (h37:(y<=1))
 (h39:(((-C)-1)<=chi))
 (h41:((((D+u)=(chi+g))/\((D+u)<=(((((((z+a)+(2*g))-w)-r)+(4*C))-e)-y)))\/(((chi+g)=(((((((z+a)+(2*g))-w)-r)+(4*C))-e)-y))/\((chi+g)<=(D+u)))\/(((D+u)=(((((((z+a)+(2*g))-w)-r)+(4*C))-e)-y))/\((D+u)<=(chi+g)))))
 (h44:(g>=4))
 (h45:(z=0))
 (h47:(g<=r))
 : 0<=((((((((((0+(2*i))+(2*k))+(2*r))+((-1)*w))+(1*(g-(g % 64))))+((-1)*g))+(1*(if (((((2*r)-w)+(2*i))-(4*v))<=0) then 0 else ((((2*r)-w)+(2*i))-(4*v)))))+(1*d2))+(1*chi))+((-1)*H)):=by
 lia
theorem volumeCase2 (C D H a b chi d2 e g i k n r u v w y z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 32)=0))
 (h14:(g>=0))
 (h17:((1*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h24:((g > 0)->((i+v)<=e)))
 (h31:(((g > 0)/\(u=0)/\(n > 0))->((((D+e)<=0)\/(((D+(2*e)) % 8)=0))/\(((n+e) % 8)<=1)/\(((8*(((n+e) / 8)-(((n+e) / 8) % 2)))-(2*e))<=d2))))
 (h33:(((a-y)+(4*C))=((2*r)-H)))
 (h34:(C>=0))
 (h37:(y<=1))
 (h38:((chi % 2)=0))
 (h39:(((-C)-1)<=chi))
 (h43:(((H-w) % 2)=0))
 (h44:(g>=4))
 (h45:(z=0))
 (h50:(u=0))
 (h51:(n > 0))
 (h52:(((((a+(2*g))-w)-r)<=(1*n))\/((((2*g)-r)-i)<=(2*n))))
 : 0<=((((((((((0+(2*i))+(2*k))+(2*r))+((-1)*w))+(1*(g-(g % 64))))+((-1)*g))+(1*(if (((((2*r)-w)+(2*i))-(4*v))<=0) then 0 else ((((2*r)-w)+(2*i))-(4*v)))))+(1*d2))+(1*chi))+((-1)*H)):=by
 lia
theorem volumeCase3 (C D H a b chi d2 e g i k r u v w y z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 32)=0))
 (h14:(g>=0))
 (h17:((1*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h30:(((e+u) % 8)<=1))
 (h32:(((-2)*((e+u) % 8))<=d2))
 (h33:(((a-y)+(4*C))=((2*r)-H)))
 (h36:(y>=0))
 (h37:(y<=1))
 (h39:(((-C)-1)<=chi))
 (h40:(((C > 0)/\(C < g)/\((C % 2)=1))->(chi=((-C)-1))))
 (h41:((((D+u)=(chi+g))/\((D+u)<=(((((((z+a)+(2*g))-w)-r)+(4*C))-e)-y)))\/(((chi+g)=(((((((z+a)+(2*g))-w)-r)+(4*C))-e)-y))/\((chi+g)<=(D+u)))\/(((D+u)=(((((((z+a)+(2*g))-w)-r)+(4*C))-e)-y))/\((D+u)<=(chi+g)))))
 (h43:(((H-w) % 2)=0))
 (h44:(g>=4))
 (h45:(z=0))
 (h47:(w=(((2*g)+a)-r)))
 (h48:(w<=(((2*r)+i)-(4*v))))
 : 0<=((((((((((0+(2*i))+(2*k))+(2*r))+((-1)*w))+(1*(g-(g % 64))))+((-1)*g))+(1*(if (((((2*r)-w)+(2*i))-(4*v))<=0) then 0 else ((((2*r)-w)+(2*i))-(4*v)))))+(1*d2))+(1*chi))+((-1)*H)):=by
 lia
def volumeInputs (C D H a b chi d2 e g i k n r u v w y z:ℤ):Prop:=
 (i>=0)/\
 (b>=0)/\
 (v>=0)/\
 ((i+v)<=1)/\
 (e>=0)/\
 (e<=1)/\
 (((r-e) % 2)=0)/\
 (r>=0)/\
 (k>=(-i))/\
 ((((4*v)-(3*i))+b)<=((2*k)-w))/\
 (a>=0)/\
 ((g % 32)=0)/\
 (g>=0)/\
 ((z % 32)=0)/\
 ((1*u)=(((z+k)-r)+w))/\
 ((-(u % 2))<=D)/\
 ((((a+(2*g))-(2*w))<=k)\/((r-(2*w))<=(2*k)))/\
 ((g > 0)->((i+v)<=e))/\
 ((g=0)->(((2*w)-(2*i))<=a))/\
 (((e+u) % 8)<=1)/\
 (((g > 0)/\(u=0)/\(n > 0))->((((D+e)<=0)\/(((D+(2*e)) % 8)=0))/\(((n+e) % 8)<=1)/\(((8*(((n+e) / 8)-(((n+e) / 8) % 2)))-(2*e))<=d2)))/\
 (((-2)*((e+u) % 8))<=d2)/\
 (((a-y)+(4*C))=((2*r)-H))/\
 (C>=0)/\
 ((2*C)<=(r+i))/\
 (y>=0)/\
 (y<=1)/\
 ((chi % 2)=0)/\
 (((-C)-1)<=chi)/\
 (((C > 0)/\(C < g)/\((C % 2)=1))->(chi=((-C)-1)))/\
 ((((D+u)=(chi+g))/\((D+u)<=(((((((z+a)+(2*g))-w)-r)+(4*C))-e)-y)))\/(((chi+g)=(((((((z+a)+(2*g))-w)-r)+(4*C))-e)-y))/\((chi+g)<=(D+u)))\/(((D+u)=(((((((z+a)+(2*g))-w)-r)+(4*C))-e)-y))/\((D+u)<=(chi+g))))/\
 (H>=(-i))/\
 (((H-w) % 2)=0)/\
 (((g=0))\/
  ((g>=4)/\(z=0)/\(g<=r))\/
  ((g>=4)/\(z=0)/\(u=0)/\(n > 0)/\(((((a+(2*g))-w)-r)<=(1*n))\/((((2*g)-r)-i)<=(2*n))))\/
  ((g>=4)/\(z=0)/\(w=(((2*g)+a)-r))/\(w<=(((2*r)+i)-(4*v)))))
theorem volumeSite (C D H a b chi d2 e g i k n r u v w y z:ℤ) (h:volumeInputs C D H a b chi d2 e g i k n r u v w y z) :
 0<=((((((((((0+(2*i))+(2*k))+(2*r))+((-1)*w))+(1*(g-(g % 64))))+((-1)*g))+(1*(if (g=0) then 0 else (if (((((2*r)-w)+(2*i))-(4*v))<=0) then 0 else ((((2*r)-w)+(2*i))-(4*v))))))+(1*d2))+(1*chi))+((-1)*H)):=by
 rcases h with ⟨h0,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h13,h14,h16,h17,h18,h19,h24,h26,h30,h31,h32,h33,h34,h35,h36,h37,h38,h39,h40,h41,h42,h43,cases0⟩
 rcases cases0 with h|h|h|h
 ·rw [if_pos h]
  exact volumeCase0 C D H a b chi d2 e g i k r u v w y z h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h16 h17 h18 h19 h26 h30 h32 h33 h34 h35 h36 h37 h38 h39 h41 h42 h43 h
 ·obtain ⟨h44,h45,h47⟩:=h
  rw [if_neg (show ¬ g=0 by omega)]
  exact volumeCase1 C D H a b chi d2 e g i k r u v w y z h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h17 h18 h30 h32 h33 h34 h37 h39 h41 h44 h45 h47
 ·obtain ⟨h44,h45,h50,h51,h52⟩:=h
  rw [if_neg (show ¬ g=0 by omega)]
  exact volumeCase2 C D H a b chi d2 e g i k n r u v w y z h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h18 h24 h31 h33 h34 h37 h38 h39 h43 h44 h45 h50 h51 h52
 ·obtain ⟨h44,h45,h47,h48⟩:=h
  rw [if_neg (show ¬ g=0 by omega)]
  exact volumeCase3 C D H a b chi d2 e g i k r u v w y z h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h17 h18 h30 h32 h33 h36 h37 h39 h40 h41 h43 h44 h45 h47 h48
theorem changeCase0 (D a b d2 e g i k r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 32)=0))
 (h14:(g>=0))
 (h16:((z % 32)=0))
 (h17:((1*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h19:((((a+(2*g))-(2*w))<=k)\/((r-(2*w))<=(2*k))))
 (h23:((g=0)->((((i+v)=1)->(e=0))/\((e=1)->(w < r)))))
 (h25:(a<=(((2*r)+i)+1)))
 (h30:(((e+u) % 8)<=1))
 (h32:(((-2)*((e+u) % 8))<=d2))
 (h33:(g=0))
 (h34:(w<=(r+i)))
 (h36:((v=1)->((r>=2)/\(w<=0)/\((w < 0)->((1-w)<=k)))))
 : 0<=((((((((((0+(45*i))+((-59)*v))+(16*k))+(23*r))+((-17)*e))+((-11)*w))+((-11)*g))+(6*D))+((-6)*0))+(5*d2)):=by
 lia
theorem changeCase1 (D a b d2 e g i k r u v w:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 32)=0))
 (h14:(g>=0))
 (h18:((-(u % 2))<=D))
 (h32:(((-2)*((e+u) % 8))<=d2))
 (h33:(g>=4))
 (h36:(g<=r))
 (h37:(((2*g)<=(w+r))\/(((2*g)-i)<=r)))
 (h40:(w<=((2*r)+i)))
 : 0<=((((((((((0+(45*i))+((-59)*v))+(16*k))+(23*r))+((-17)*e))+((-11)*w))+((-11)*g))+(6*D))+((-6)*(if (((((2*r)-w)+(2*i))-(4*v))<=0) then 0 else ((((2*r)-w)+(2*i))-(4*v)))))+(5*d2)):=by
 lia
theorem changeCase2 (D a b d2 e g i k n r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h7:(((r-e) % 2)=0))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h13:((g % 32)=0))
 (h14:(g>=0))
 (h17:((1*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h24:((g > 0)->((i+v)<=e)))
 (h31:(((g > 0)/\(u=0)/\(n > 0))->((((D+e)<=0)\/(((D+(2*e)) % 8)=0))/\(((n+e) % 8)<=1)/\(((8*(((n+e) / 8)-(((n+e) / 8) % 2)))-(2*e))<=d2))))
 (h33:(g>=4))
 (h34:(z=0))
 (h37:((g-(1*D))<=(r+i)))
 (h38:((v=1)->(r>=2)))
 (h39:(u=0))
 (h40:(n > 0))
 (h41:(((((a+(2*g))-w)-r)<=(1*n))\/((((2*g)-r)-i)<=(2*n))))
 : 0<=((((((((((0+(45*i))+((-59)*v))+(16*k))+(23*r))+((-17)*e))+((-11)*w))+((-11)*g))+(6*D))+((-6)*(if (((((2*r)-w)+(2*i))-(4*v))<=0) then 0 else ((((2*r)-w)+(2*i))-(4*v)))))+(5*d2)):=by
 lia
theorem changeCase3 (D a b d2 e g i k r u v w z:ℤ)
 (h0:(i>=0))
 (h2:(b>=0))
 (h3:(v>=0))
 (h4:((i+v)<=1))
 (h5:(e>=0))
 (h6:(e<=1))
 (h8:(r>=0))
 (h9:(k>=(-i)))
 (h10:((((4*v)-(3*i))+b)<=((2*k)-w)))
 (h11:(a>=0))
 (h12:((v=1)->(a=1)))
 (h13:((g % 32)=0))
 (h14:(g>=0))
 (h17:((1*u)=(((z+k)-r)+w)))
 (h18:((-(u % 2))<=D))
 (h29:(((e+u) % 4)<=1))
 (h30:(((e+u) % 8)<=1))
 (h32:(((-2)*((e+u) % 8))<=d2))
 (h33:(g>=4))
 (h34:(z=0))
 (h36:(w=(((2*g)+a)-r)))
 (h37:(w<=(((2*r)+i)-(4*v))))
 : 0<=((((((((((0+(45*i))+((-59)*v))+(16*k))+(23*r))+((-17)*e))+((-11)*w))+((-11)*g))+(6*D))+((-6)*(if (((((2*r)-w)+(2*i))-(4*v))<=0) then 0 else ((((2*r)-w)+(2*i))-(4*v)))))+(5*d2)):=by
 clear h29
 have toll : -27<=-17*e+6*D+5*d2:=by
  clear h0 h2 h3 h4 h8 h9 h10 h11 h12 h13 h14 h17 h33 h34 h36 h37
  lia
 have high:g=32\/g=64\/96<=g:=by
  clear h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h12 h14 h17 h18 h30 h32 h34 h36 h37 toll
  omega
 by_cases base:27<=9*i-3*v+3*a+8*r-5*g
 ·clear h12 h13 h17 h18 h30 h32 high
  omega
 have few :
  (g=32/\r=21/\i=1/\v=0/\a=0)\/
  (g=32/\r=22/\i=0/\v=0/\a=0)\/
  (g=32/\r=22/\i=0/\v=0/\a=1)\/
  (g=32/\r=22/\i=0/\v=0/\a=2)\/
  (g=32/\r=22/\i=1/\v=0/\a=0)\/
  (g=32/\r=23/\i=0/\v=0/\a=0)\/
  (g=32/\r=23/\i=0/\v=1/\a=1)\/
  (g=64/\r=43/\i=0/\v=0/\a=0):=by
  clear h2 h5 h6 h8 h9 h10 h13 h14 h17 h18 h30 h32 h33 h34 toll
  rcases high with h|h|h
  ·subst g
   have:r=21\/r=22\/r=23:=by omega
   rcases this with h|h|h <;> subst r <;> by_cases he:i=1 <;> by_cases hv:v=1 <;> omega
  ·omega
  ·omega
 clear high h13 h14 h33 h12 base
 rcases few with h|h|h|h|h|h|h|h <;>
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩:=h <;> subst z <;> subst w <;> omega
def changeInputs (D a b d2 e g i k n r u v w z:ℤ):Prop:=
 (i>=0)/\
 (b>=0)/\
 (v>=0)/\
 ((i+v)<=1)/\
 (e>=0)/\
 (e<=1)/\
 (((r-e) % 2)=0)/\
 (r>=0)/\
 (k>=(-i))/\
 ((((4*v)-(3*i))+b)<=((2*k)-w))/\
 (a>=0)/\
 ((v=1)->(a=1))/\
 ((g % 32)=0)/\
 (g>=0)/\
 ((z % 32)=0)/\
 ((1*u)=(((z+k)-r)+w))/\
 ((-(u % 2))<=D)/\
 ((((a+(2*g))-(2*w))<=k)\/((r-(2*w))<=(2*k)))/\
 ((g=0)->((((i+v)=1)->(e=0))/\((e=1)->(w < r))))/\
 ((g > 0)->((i+v)<=e))/\
 (a<=(((2*r)+i)+1))/\
 (((e+u) % 4)<=1)/\
 (((e+u) % 8)<=1)/\
 (((g > 0)/\(u=0)/\(n > 0))->((((D+e)<=0)\/(((D+(2*e)) % 8)=0))/\(((n+e) % 8)<=1)/\(((8*(((n+e) / 8)-(((n+e) / 8) % 2)))-(2*e))<=d2)))/\
 (((-2)*((e+u) % 8))<=d2)/\
 (((g=0)/\(w<=(r+i))/\((v=1)->((r>=2)/\(w<=0)/\((w < 0)->((1-w)<=k)))))\/
  ((g>=4)/\(g<=r)/\(((2*g)<=(w+r))\/(((2*g)-i)<=r))/\(w<=((2*r)+i)))\/
  ((g>=4)/\(z=0)/\((g-(1*D))<=(r+i))/\((v=1)->(r>=2))/\(u=0)/\(n > 0)/\(((((a+(2*g))-w)-r)<=(1*n))\/((((2*g)-r)-i)<=(2*n))))\/
  ((g>=4)/\(z=0)/\(w=(((2*g)+a)-r))/\(w<=(((2*r)+i)-(4*v)))))
theorem changeSite (D a b d2 e g i k n r u v w z:ℤ) (h:changeInputs D a b d2 e g i k n r u v w z) :
 0<=((((((((((0+(45*i))+((-59)*v))+(16*k))+(23*r))+((-17)*e))+((-11)*w))+((-11)*g))+(6*D))+((-6)*(if (g=0) then 0 else (if (((((2*r)-w)+(2*i))-(4*v))<=0) then 0 else ((((2*r)-w)+(2*i))-(4*v))))))+(5*d2)):=by
 rcases h with ⟨h0,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h16,h17,h18,h19,h23,h24,h25,h29,h30,h31,h32,cases0⟩
 rcases cases0 with h|h|h|h
 ·obtain ⟨h33,h34,h36⟩:=h
  rw [if_pos (show g=0 by omega)]
  exact changeCase0 D a b d2 e g i k r u v w z h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h16 h17 h18 h19 h23 h25 h30 h32 h33 h34 h36
 ·obtain ⟨h33,h36,h37,h40⟩:=h
  rw [if_neg (show ¬ g=0 by omega)]
  exact changeCase1 D a b d2 e g i k r u v w h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h13 h14 h18 h32 h33 h36 h37 h40
 ·obtain ⟨h33,h34,h37,h38,h39,h40,h41⟩:=h
  rw [if_neg (show ¬ g=0 by omega)]
  exact changeCase2 D a b d2 e g i k n r u v w z h0 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h13 h14 h17 h18 h24 h31 h33 h34 h37 h38 h39 h40 h41
 ·obtain ⟨h33,h34,h36,h37⟩:=h
  rw [if_neg (show ¬ g=0 by omega)]
  exact changeCase3 D a b d2 e g i k r u v w z h0 h2 h3 h4 h5 h6 h8 h9 h10 h11 h12 h13 h14 h17 h18 h29 h30 h32 h33 h34 h36 h37
structure PairData where
 D:ℤ
 a:ℤ
 b:ℤ
 e:ℤ
 g:ℤ
 i:ℤ
 k:ℤ
 n:ℤ
 r:ℤ
 u:ℤ
 v:ℤ
 w:ℤ
 z:ℤ
def pairSupply (x:ℕ->ℚ) (z:ℚ):Prop:=
 ∃ (ι : Type) (S:Finset ι) (p : ι->PairData),
 (∀ t ∈ S,pairInputs (p t).D (p t).a (p t).b (p t).e (p t).g (p t).i (p t).k (p t).n (p t).r (p t).u (p t).v (p t).w (p t).z)/\
 ((↑(∑ t ∈ S,(p t).i):ℚ)<=x 4+x 5)/\
 ((↑(∑ t ∈ S,(p t).v):ℚ)=x 6)/\
 ((↑(∑ t ∈ S,(p t).k):ℚ)=x 10/2)/\
 ((↑(∑ t ∈ S,(p t).r):ℚ)=x 17+x 15-x 19)/\
 ((↑(∑ t ∈ S,(p t).e):ℚ)=x 15-2*x 19)/\
 ((↑(∑ t ∈ S,(p t).w):ℚ)=524288+(x 18-x 19)/2-x 14)/\
 ((↑(∑ t ∈ S,((p t).a-((p t).a % 2))):ℚ)=x 8-z)/\
 ((↑(∑ t ∈ S,((p t).g-((p t).g % 32))):ℚ)<=(x 18-x 19)/2+(x 15-2*x 19)/4)/\
 ((↑(∑ t ∈ S,(p t).g):ℚ)=524288+(x 18-x 19)/2)/\
 ((↑(∑ t ∈ S,(if ((p t).g > 0) then (p t).e else 0)):ℚ)<=(2097152+2131*(x 15-2*x 19))/4096)/\
 ((↑(∑ t ∈ S,(p t).D):ℚ)<=-1)
theorem pairTotal {x:ℕ->ℚ} {z:ℚ} (h:pairSupply x z) :
 27869118464+108544*x 6-100352*x 5-100352*x 4+651*x 15-32768*x 17-27648*x 10-53526*x 19+19456*x 18-45056*x 14-10240*x 8+10240*z<=0:=by
 obtain ⟨ι,S,p,hh,hi,hv,hk,hr,he,hw,hA,hc,hg,hM,hD⟩:=h
 have raw:0<=∑ t ∈ S,(((((((((((0+(49*(p t).i))+((-53)*(p t).v))+(27*(p t).k))+(16*(p t).r))+((-42)*(p t).e))+((-22)*(p t).w))+(5*((p t).a-((p t).a % 2))))+(7*((p t).g-((p t).g % 32))))+((-4)*(p t).g))+(46*(if ((p t).g > 0) then (p t).e else 0)))+(32*(p t).D)):=Finset.sum_nonneg fun t ht =>
  pairSite (p t).D (p t).a (p t).b (p t).e (p t).g (p t).i (p t).k (p t).n (p t).r (p t).u (p t).v (p t).w (p t).z (hh t ht)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const_zero] at raw
 have hs:=Int.cast_nonneg (R:=ℚ) raw
 simp only [Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_zero,Int.cast_ofNat] at hs
 linear_combination 2048*hs+100352*hi-108544*hv+55296*hk+32768*hr-86016*he-45056*hw+10240*hA+14336*hc-8192*hg+94208*hM+65536*hD
structure UpperData where
 D:ℤ
 a:ℤ
 b:ℤ
 e:ℤ
 g:ℤ
 i:ℤ
 k:ℤ
 r:ℤ
 u:ℤ
 v:ℤ
 w:ℤ
 z:ℤ
def upperSupply (x:ℕ->ℚ) (z:ℚ):Prop:=
 ∃ (ι : Type) (S:Finset ι) (p : ι->UpperData),
 (∀ t ∈ S,upperInputs (p t).D (p t).a (p t).b (p t).e (p t).g (p t).i (p t).k (p t).r (p t).u (p t).v (p t).w (p t).z)/\
 ((↑(∑ t ∈ S,(p t).i):ℚ)<=x 4+x 5)/\
 ((↑(∑ t ∈ S,(p t).v):ℚ)=x 6)/\
 ((↑(∑ t ∈ S,(p t).k):ℚ)=x 10/2)/\
 ((↑(∑ t ∈ S,(p t).r):ℚ)=x 17+x 15-x 19)/\
 ((↑(∑ t ∈ S,(p t).e):ℚ)=x 15-2*x 19)/\
 ((↑(∑ t ∈ S,(p t).w):ℚ)=524288+(x 18-x 19)/2-x 14)/\
 ((↑(∑ t ∈ S,((p t).a-((p t).a % 2))):ℚ)=x 8-z)/\
 ((↑(∑ t ∈ S,((p t).g-((p t).g % 32))):ℚ)<=(x 18-x 19)/2+(x 15-2*x 19)/4)/\
 ((↑(∑ t ∈ S,(if ((p t).g > 0) then (p t).e else 0)):ℚ)<=(2097152+265*(x 15-2*x 19))/576)
theorem upperTotal {x:ℕ->ℚ} {z:ℚ} (h:upperSupply x z) :
 895483904-576*x 8+576*z+3456*x 6-3456*x 5-3456*x 4-864*x 10-317*x 15+576*x 18-1094*x 19-1152*x 17-1728*x 14<=0:=by
 obtain ⟨ι,S,p,hh,hi,hv,hk,hr,he,hw,hA,hc,hM⟩:=h
 have raw:0<=∑ t ∈ S,(((((((((0+(6*(p t).i))+((-6)*(p t).v))+(3*(p t).k))+(2*(p t).r))+((-4)*(p t).e))+((-3)*(p t).w))+(1*((p t).a-((p t).a % 2))))+(1*((p t).g-((p t).g % 32))))+(5*(if ((p t).g > 0) then (p t).e else 0))):=Finset.sum_nonneg fun t ht =>
  upperSite (p t).D (p t).a (p t).b (p t).e (p t).g (p t).i (p t).k (p t).r (p t).u (p t).v (p t).w (p t).z (hh t ht)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const_zero] at raw
 have hs:=Int.cast_nonneg (R:=ℚ) raw
 simp only [Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_zero,Int.cast_ofNat] at hs
 linear_combination 576*hs+3456*hi-3456*hv+1728*hk+1152*hr-2304*he-1728*hw+576*hA+576*hc+2880*hM
structure EdgeData where
 D:ℤ
 a:ℤ
 b:ℤ
 e:ℤ
 g:ℤ
 i:ℤ
 k:ℤ
 n:ℤ
 r:ℤ
 u:ℤ
 v:ℤ
 w:ℤ
 z:ℤ
def edgeSupply (x:ℕ->ℚ) (z:ℚ):Prop:=
 ∃ (ι : Type) (S:Finset ι) (p : ι->EdgeData),
 (∀ t ∈ S,edgeInputs (p t).D (p t).a (p t).b (p t).e (p t).g (p t).i (p t).k (p t).n (p t).r (p t).u (p t).v (p t).w (p t).z)/\
 ((↑(∑ t ∈ S,(p t).i):ℚ)<=x 4+x 5)/\
 ((↑(∑ t ∈ S,(p t).v):ℚ)=x 6)/\
 ((↑(∑ t ∈ S,(p t).k):ℚ)=x 10/2)/\
 ((↑(∑ t ∈ S,(p t).r):ℚ)=x 17+x 15-x 19)/\
 ((↑(∑ t ∈ S,(p t).e):ℚ)=x 15-2*x 19)/\
 ((↑(∑ t ∈ S,(p t).w):ℚ)=524288+(x 18-x 19)/2-x 14)/\
 ((↑(∑ t ∈ S,((p t).g-((p t).g % 32))):ℚ)<=(x 18-x 19)/2+(x 15-2*x 19)/4)/\
 ((↑(∑ t ∈ S,(p t).g):ℚ)=524288+(x 18-x 19)/2)/\
 ((↑(∑ t ∈ S,(p t).D):ℚ)<=-1)
theorem edgeTotal {x:ℕ->ℚ} {z:ℚ} (h:edgeSupply x z) :
 4194320+18*x 6-18*x 5-18*x 4+2*x 18-16*x 19+3*x 15-8*x 17-3*x 10-2*x 14<=0:=by
 obtain ⟨ι,S,p,hh,hi,hv,hk,hr,he,hw,hc,hg,hD⟩:=h
 have raw:0<=∑ t ∈ S,(((((((((0+(9*(p t).i))+((-9)*(p t).v))+(3*(p t).k))+(4*(p t).r))+((-6)*(p t).e))+((-1)*(p t).w))+(2*((p t).g-((p t).g % 32))))+((-3)*(p t).g))+(8*(p t).D)):=Finset.sum_nonneg fun t ht =>
  edgeSite (p t).D (p t).a (p t).b (p t).e (p t).g (p t).i (p t).k (p t).n (p t).r (p t).u (p t).v (p t).w (p t).z (hh t ht)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const_zero] at raw
 have hs:=Int.cast_nonneg (R:=ℚ) raw
 simp only [Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_zero,Int.cast_ofNat] at hs
 linear_combination 2*hs+18*hi-18*hv+6*hk+8*hr-12*he-2*hw+4*hc-6*hg+16*hD
structure RangeData where
 D:ℤ
 a:ℤ
 b:ℤ
 e:ℤ
 g:ℤ
 i:ℤ
 k:ℤ
 r:ℤ
 u:ℤ
 v:ℤ
 w:ℤ
 z:ℤ
def rangeSupply (x:ℕ->ℚ) (z:ℚ):Prop:=
 ∃ (ι : Type) (S:Finset ι) (p : ι->RangeData),
 (∀ t ∈ S,rangeInputs (p t).D (p t).a (p t).b (p t).e (p t).g (p t).i (p t).k (p t).r (p t).u (p t).v (p t).w (p t).z)/\
 ((↑(∑ t ∈ S,(p t).i):ℚ)<=x 4+x 5)/\
 ((↑(∑ t ∈ S,(p t).v):ℚ)=x 6)/\
 ((↑(∑ t ∈ S,(p t).k):ℚ)=x 10/2)/\
 ((↑(∑ t ∈ S,(p t).r):ℚ)=x 17+x 15-x 19)/\
 ((↑(∑ t ∈ S,(p t).e):ℚ)=x 15-2*x 19)/\
 ((↑(∑ t ∈ S,(p t).w):ℚ)=524288+(x 18-x 19)/2-x 14)/\
 ((↑(∑ t ∈ S,(p t).g):ℚ)=524288+(x 18-x 19)/2)/\
 ((↑(∑ t ∈ S,(p t).D):ℚ)<=-1)
theorem rangeTotal {x:ℕ->ℚ} {z:ℚ} (h:rangeSupply x z) :
 6291496+40*x 6-12*x 5-12*x 4-2*x 14+6*x 18+12*x 19-14*x 15-10*x 17-5*x 10<=0:=by
 obtain ⟨ι,S,p,hh,hi,hv,hk,hr,he,hw,hg,hD⟩:=h
 have raw:0<=∑ t ∈ S,((((((((0+(6*(p t).i))+((-20)*(p t).v))+(5*(p t).k))+(5*(p t).r))+(2*(p t).e))+((-1)*(p t).w))+((-5)*(p t).g))+(20*(p t).D)):=Finset.sum_nonneg fun t ht =>
  rangeSite (p t).D (p t).a (p t).b (p t).e (p t).g (p t).i (p t).k (p t).r (p t).u (p t).v (p t).w (p t).z (hh t ht)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const_zero] at raw
 have hs:=Int.cast_nonneg (R:=ℚ) raw
 simp only [Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_zero,Int.cast_ofNat] at hs
 linear_combination 2*hs+12*hi-40*hv+10*hk+10*hr+4*he-2*hw-10*hg+40*hD
structure LowData where
 D:ℤ
 a:ℤ
 b:ℤ
 e:ℤ
 g:ℤ
 i:ℤ
 k:ℤ
 r:ℤ
 u:ℤ
 v:ℤ
 w:ℤ
 z:ℤ
def lowSupply (x:ℕ->ℚ) (z:ℚ):Prop:=
 ∃ (ι : Type) (S:Finset ι) (p : ι->LowData),
 (∀ t ∈ S,lowInputs (p t).D (p t).a (p t).b (p t).e (p t).g (p t).i (p t).k (p t).r (p t).u (p t).v (p t).w (p t).z)/\
 ((↑(∑ t ∈ S,(p t).i):ℚ)<=x 4+x 5)/\
 ((↑(∑ t ∈ S,(p t).k):ℚ)=x 10/2)/\
 ((↑(∑ t ∈ S,(p t).r):ℚ)=x 17+x 15-x 19)/\
 ((↑(∑ t ∈ S,(p t).e):ℚ)=x 15-2*x 19)/\
 ((↑(∑ t ∈ S,(p t).w):ℚ)=524288+(x 18-x 19)/2-x 14)/\
 ((↑(∑ t ∈ S,(p t).g):ℚ)=524288+(x 18-x 19)/2)/\
 ((↑(∑ t ∈ S,(p t).D):ℚ)<=-1)/\
 ((↑(∑ t ∈ S,(if ((p t).g=0) then 0 else (if (((((2*(p t).r)-(p t).w)+(2*(p t).i))-(4*(p t).v))<=0) then 0 else ((((2*(p t).r)-(p t).w)+(2*(p t).i))-(4*(p t).v))))):ℚ)=x 23)
theorem lowTotal {x:ℕ->ℚ} {z:ℚ} (h:lowSupply x z) :
 3145736-11*x 19+2*x 15-20*x 5-20*x 4-2*x 14+3*x 18-4*x 17-3*x 10-4*x 23<=0:=by
 obtain ⟨ι,S,p,hh,hi,hk,hr,he,hw,hg,hD,hsp⟩:=h
 have raw:0<=∑ t ∈ S,((((((((0+(10*(p t).i))+(3*(p t).k))+(2*(p t).r))+((-3)*(p t).e))+((-1)*(p t).w))+((-2)*(p t).g))+(4*(p t).D))+(2*(if ((p t).g=0) then 0 else (if (((((2*(p t).r)-(p t).w)+(2*(p t).i))-(4*(p t).v))<=0) then 0 else ((((2*(p t).r)-(p t).w)+(2*(p t).i))-(4*(p t).v)))))):=Finset.sum_nonneg fun t ht =>
  lowSite (p t).D (p t).a (p t).b (p t).e (p t).g (p t).i (p t).k (p t).r (p t).u (p t).v (p t).w (p t).z (hh t ht)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const_zero] at raw
 have hs:=Int.cast_nonneg (R:=ℚ) raw
 simp only [Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_zero,Int.cast_ofNat] at hs
 linear_combination 2*hs+20*hi+6*hk+4*hr-6*he-2*hw-4*hg+8*hD+4*hsp
structure ChangeData where
 D:ℤ
 a:ℤ
 b:ℤ
 d2:ℤ
 e:ℤ
 g:ℤ
 i:ℤ
 k:ℤ
 n:ℤ
 r:ℤ
 u:ℤ
 v:ℤ
 w:ℤ
 z:ℤ
def changeSupply (x:ℕ->ℚ) (z:ℚ):Prop:=
 ∃ (ι : Type) (S:Finset ι) (p : ι->ChangeData),
 (∀ t ∈ S,changeInputs (p t).D (p t).a (p t).b (p t).d2 (p t).e (p t).g (p t).i (p t).k (p t).n (p t).r (p t).u (p t).v (p t).w (p t).z)/\
 ((↑(∑ t ∈ S,(p t).i):ℚ)<=x 4+x 5)/\
 ((↑(∑ t ∈ S,(p t).v):ℚ)=x 6)/\
 ((↑(∑ t ∈ S,(p t).k):ℚ)=x 10/2)/\
 ((↑(∑ t ∈ S,(p t).r):ℚ)=x 17+x 15-x 19)/\
 ((↑(∑ t ∈ S,(p t).e):ℚ)=x 15-2*x 19)/\
 ((↑(∑ t ∈ S,(p t).w):ℚ)=524288+(x 18-x 19)/2-x 14)/\
 ((↑(∑ t ∈ S,(p t).g):ℚ)=524288+(x 18-x 19)/2)/\
 ((↑(∑ t ∈ S,(p t).D):ℚ)<=-1)/\
 ((↑(∑ t ∈ S,(if ((p t).g=0) then 0 else (if (((((2*(p t).r)-(p t).w)+(2*(p t).i))-(4*(p t).v))<=0) then 0 else ((((2*(p t).r)-(p t).w)+(2*(p t).i))-(4*(p t).v))))):ℚ)=x 23)/\
 ((↑(∑ t ∈ S,(p t).d2):ℚ)<=0)
theorem changeTotal {x:ℕ->ℚ} {z:ℚ} (h:changeSupply x z) :
 11534342+59*x 6-45*x 5-45*x 4-11*x 14+11*x 18-22*x 19-6*x 15-23*x 17-8*x 10+6*x 23<=0:=by
 obtain ⟨ι,S,p,hh,hi,hv,hk,hr,he,hw,hg,hD,hsp,hd2⟩:=h
 have raw:0<=∑ t ∈ S,((((((((((0+(45*(p t).i))+((-59)*(p t).v))+(16*(p t).k))+(23*(p t).r))+((-17)*(p t).e))+((-11)*(p t).w))+((-11)*(p t).g))+(6*(p t).D))+((-6)*(if ((p t).g=0) then 0 else (if (((((2*(p t).r)-(p t).w)+(2*(p t).i))-(4*(p t).v))<=0) then 0 else ((((2*(p t).r)-(p t).w)+(2*(p t).i))-(4*(p t).v))))))+(5*(p t).d2)):=Finset.sum_nonneg fun t ht =>
  changeSite (p t).D (p t).a (p t).b (p t).d2 (p t).e (p t).g (p t).i (p t).k (p t).n (p t).r (p t).u (p t).v (p t).w (p t).z (hh t ht)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const_zero] at raw
 have hs:=Int.cast_nonneg (R:=ℚ) raw
 simp only [Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_zero,Int.cast_ofNat] at hs
 linear_combination 1*hs+45*hi-59*hv+16*hk+23*hr-17*he-11*hw-11*hg+6*hD-6*hsp+5*hd2
structure VolumeData where
 C:ℤ
 D:ℤ
 H:ℤ
 a:ℤ
 b:ℤ
 chi:ℤ
 d2:ℤ
 e:ℤ
 g:ℤ
 i:ℤ
 k:ℤ
 n:ℤ
 r:ℤ
 u:ℤ
 v:ℤ
 w:ℤ
 y:ℤ
 z:ℤ
def volumeSupply (x:ℕ->ℚ) (z:ℚ):Prop:=
 ∃ (ι : Type) (S:Finset ι) (p : ι->VolumeData),
 (∀ t ∈ S,volumeInputs (p t).C (p t).D (p t).H (p t).a (p t).b (p t).chi (p t).d2 (p t).e (p t).g (p t).i (p t).k (p t).n (p t).r (p t).u (p t).v (p t).w (p t).y (p t).z)/\
 ((↑(∑ t ∈ S,(p t).i):ℚ)<=x 4+x 5)/\
 ((↑(∑ t ∈ S,(p t).k):ℚ)=x 10/2)/\
 ((↑(∑ t ∈ S,(p t).r):ℚ)=x 17+x 15-x 19)/\
 ((↑(∑ t ∈ S,(p t).w):ℚ)=524288+(x 18-x 19)/2-x 14)/\
 ((↑(∑ t ∈ S,((p t).g-((p t).g % 64))):ℚ)<=(x 18-x 19)/2+(x 15-2*x 19)/4)/\
 ((↑(∑ t ∈ S,(p t).g):ℚ)=524288+(x 18-x 19)/2)/\
 ((↑(∑ t ∈ S,(if ((p t).g=0) then 0 else (if (((((2*(p t).r)-(p t).w)+(2*(p t).i))-(4*(p t).v))<=0) then 0 else ((((2*(p t).r)-(p t).w)+(2*(p t).i))-(4*(p t).v))))):ℚ)=x 23)/\
 ((↑(∑ t ∈ S,(p t).d2):ℚ)<=0)/\
 ((↑(∑ t ∈ S,(p t).chi):ℚ)<=x 16-(x 17-x 19)/2-1)/\
 ((↑(∑ t ∈ S,(p t).H):ℚ)=x 9)
theorem volumeTotal {x:ℕ->ℚ} {z:ℚ} (h:volumeSupply x z) :
 4194308-8*x 5-8*x 4-4*x 14+2*x 18+6*x 19-9*x 15-6*x 17-4*x 10-4*x 23-4*x 16+4*x 9<=0:=by
 obtain ⟨ι,S,p,hh,hi,hk,hr,hw,hc,hg,hsp,hd2,hchi,hH⟩:=h
 have raw:0<=∑ t ∈ S,((((((((((0+(2*(p t).i))+(2*(p t).k))+(2*(p t).r))+((-1)*(p t).w))+(1*((p t).g-((p t).g % 64))))+((-1)*(p t).g))+(1*(if ((p t).g=0) then 0 else (if (((((2*(p t).r)-(p t).w)+(2*(p t).i))-(4*(p t).v))<=0) then 0 else ((((2*(p t).r)-(p t).w)+(2*(p t).i))-(4*(p t).v))))))+(1*(p t).d2))+(1*(p t).chi))+((-1)*(p t).H)):=Finset.sum_nonneg fun t ht =>
  volumeSite (p t).C (p t).D (p t).H (p t).a (p t).b (p t).chi (p t).d2 (p t).e (p t).g (p t).i (p t).k (p t).n (p t).r (p t).u (p t).v (p t).w (p t).y (p t).z (hh t ht)
 simp only [Finset.sum_add_distrib,<- Finset.mul_sum,Finset.sum_const_zero] at raw
 have hs:=Int.cast_nonneg (R:=ℚ) raw
 simp only [Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_zero,Int.cast_ofNat] at hs
 linear_combination 4*hs+8*hi+8*hk+8*hr-4*hw+4*hc-4*hg+4*hsp+4*hd2+4*hchi-4*hH
structure Place (i v k r e w g a : ℤ) : Prop where
 gn:0<=g
 three:v=1->a=1/\w+4<=2*k/\1<=r
 zero:g=0->Zero53 k r e w v i
 pos:0 < g->i+v<=e
 tight:g=0->2*w-2*i<=a
 peak:16<=g->r < w->(a+2*g-w-r<=0\/r+i < w)->
  w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2
structure Fees (g e u n D d2 : ℤ) : Prop where
 tw:(e+u)%8<=1
 nd:u=0->0 < n->0 < g->n-n%2<=D/\(D+e<=0\/8 ∣ D+2*e)
 pay2 : -2*((e+u)%8)<=d2
 near:u=0->0 < n->0 < g->(n+e)%8<=1/\8*((n+e)/8-((n+e)/8)%2)-2*e<=d2
theorem feeNear {g e u n D d2:ℤ} (fee:Fees g e u n D d2)
 (h:g>0/\u=0/\n>0) :
 (D+e<=0\/(D+2*e)%8=0)/\(n+e)%8<=1/\8*((n+e)/8-((n+e)/8)%2)-2*e<=d2:=by
 obtain ⟨hg,hu,hn⟩:=h
 exact ⟨(fee.nd hu hn hg).2.imp_right Int.dvd_iff_emod_eq_zero.mp,fee.near hu hn hg⟩
theorem positiveCases {i v k r e w g a:ℤ} (pl:Place i v k r e w g a)
 (ii:0<=i) (gd:g % 16=0) (hg:0 < g) :
 w<=r+i\/(w=2*g+a-r/\w<=2*r+i-4*v/\5*w<=4*g+4*r-2*e+5*i+2):=by
 rcases le_or_gt w (r+i) with hw|hw
 ·exact .inl hw
 exact .inr (pl.peak (by omega) (by omega) (.inr hw))
theorem sourceAtZero {i b v k r e w g a:ℤ} (pl:Place i v k r e w g a)
 (st:ugh.Site i b v k r e w) (hg:g=0) :
 (i+v=1->e=0)/\(e=1->w<r):=by
 refine ⟨?_,(pl.zero hg).gap⟩
 intro h
 have ii:=st.ii
 have vn:=st.vn
 rcases (show i=1\/v=1 by omega) with hi|hv
 ·exact (pl.zero hg).src hi
 exact ((pl.zero hg).hv hv).1
theorem uhdEq (i v r w g:ℤ) :
 (if g=0 then 0 else if 2*r-w+2*i-4*v<=0 then 0 else 2*r-w+2*i-4*v)=uhd i v r w g:=by
 unfold uhd
 split
 ·rfl
 split
 ·exact (max_eq_left (by assumption)).symm
 ·exact (max_eq_right (by omega)).symm
theorem middleParity {H w:ℤ} (sq : ∃ t:ℤ,H+(-w)=2*t):(H-w)%2=0:=by
 obtain ⟨t,ht⟩:=sq
 omega
theorem simplifyCharge16 (g:ℤ) (gd:16 ∣ g):g-16*((g/16)%2)=g-g%32:=by omega
theorem simplifyCharge32 (g:ℤ) (gd:32 ∣ g):g-32*((g/32)%2)=g-g%64:=by omega
theorem pairFromFrame {i b v k r e w g a z u n D:ℤ}
 (ft:EFrame false 4 3 i b v k r e w g a z u n D)
 (pl:Place i v k r e w g a)
 : pairInputs D a b e g i k n r u v w z:=by
 have gd:g % 16=0:=Int.dvd_iff_emod_eq_zero.mp ft.gd
 have zd:z % 16=0:=Int.dvd_iff_emod_eq_zero.mp ft.zd
 refine ⟨ft.st.ii,
  ft.st.bi,
  ft.st.bn,
  ft.st.vn,
  ft.st.iv,
  ft.st.en,
  ft.st.eu,
  ft.st.er,
  ft.st.rn,
  ft.st.k,
  ft.st.so,
  ft.an,
  fun hv => (pl.three hv).1,
  gd,
  pl.gn,
  zd,
  ft.ord,
  ft.lo,
  pl.pos,
  pl.tight,
  positiveCases pl ft.st.ii gd,
  ?_⟩
 rcases ft.cases with ⟨f0,f1,f2,f3,f4⟩ | ⟨f0,f1,f2,fb⟩
 ·exact .inl ⟨f0,f1,f3⟩
 rcases fb with ⟨f3,f4,f5,f6,f7⟩ | ⟨f3,f4,f5,f6,f7,f8⟩ | ⟨f3,f4,f5,f6⟩
 ·exact .inr (.inl ⟨f0,f1,f3⟩)
 ·exact .inr (.inr (.inl ⟨f0,f1,f4,f6,(by simpa only [show (2:ℤ)^3=8 by decide,<- mul_assoc,show (2:ℤ)*8=16 by decide] using f8)⟩))
 ·exact .inr (.inr (.inr (⟨f0,f1,f3,f4,f5⟩)))
theorem upperFromFrame {i b v k r e w g a z u n D:ℤ}
 (ft:EFrame false 4 3 i b v k r e w g a z u n D)
 (pl:Place i v k r e w g a)
 : upperInputs D a b e g i k r u v w z:=by
 have gd:g % 16=0:=Int.dvd_iff_emod_eq_zero.mp ft.gd
 have zd:z % 16=0:=Int.dvd_iff_emod_eq_zero.mp ft.zd
 refine ⟨ft.st.ii,
  ft.st.bn,
  ft.st.vn,
  ft.st.iv,
  ft.st.en,
  ft.st.eu,
  ft.st.er,
  ft.st.rn,
  ft.st.k,
  ft.st.so,
  ft.an,
  gd,
  pl.gn,
  ft.zn,
  zd,
  ft.ord,
  ft.lo,
  pl.tight,
  positiveCases pl ft.st.ii gd,
  ?_⟩
 rcases ft.cases with ⟨f0,f1,f2,f3,f4⟩ | ⟨f0,f1,f2,fb⟩
 ·exact .inl ⟨f0,f1⟩
 rcases fb with ⟨f3,f4,f5,f6,f7⟩ | ⟨f3,f4,f5,f6,f7,f8⟩ | ⟨f3,f4,f5,f6⟩
 ·exact .inr (.inl ⟨f0,f3⟩)
 ·exact .inr (.inr (.inl ⟨f0,f6⟩))
 ·exact .inr (.inr (.inr (⟨f0,f1,f3,f4,f5,f6⟩)))
theorem edgeFromFrame {i b v k r e w g a z u n D:ℤ}
 (ft:EFrame true 4 2 i b v k r e w g a z u n D)
 (pl:Place i v k r e w g a)
 (near:g=4*4->u=0->0 < n->2<=D/\(4<=n->6<=D))
 : edgeInputs D a b e g i k n r u v w z:=by
 have gd:g % 16=0:=Int.dvd_iff_emod_eq_zero.mp ft.gd
 have zd:z % 16=0:=Int.dvd_iff_emod_eq_zero.mp ft.zd
 refine ⟨ft.st.ii,
  ft.st.bi,
  ft.st.bn,
  ft.st.vn,
  ft.st.iv,
  ft.st.en,
  ft.st.eu,
  ft.st.er,
  ft.st.rn,
  ft.st.k,
  ft.st.so,
  ft.an,
  gd,
  pl.gn,
  zd,
  ft.ord,
  ft.lo,
  fun h => near h.1 h.2.1 h.2.2,
  pl.pos,
  ?_⟩
 rcases ft.cases with ⟨f0,f1,f2,f3,f4⟩ | ⟨f0,f1,f2,fb⟩
 ·exact .inl ⟨f0,f1,f2,f3,f4⟩
 rcases fb with ⟨f3,f4,f5,f6,f7⟩ | ⟨f3,f4,f5,f6,f7,f8⟩ | ⟨f3,f4,f5,f6⟩
 ·exact .inr (.inl ⟨f0,f3,f4⟩)
 ·exact .inr (.inr (.inl ⟨f0,f1,f2,f4,f5,f6,(by simpa only [show (2:ℤ)^2=4 by decide,<- mul_assoc,show (2:ℤ)*4=8 by decide] using f8)⟩))
 ·exact .inr (.inr (.inr (⟨f0,f1,f2,f3,f4⟩)))
theorem rangeFromFrame {j:ℕ} (hj:5<=j) {i b v k r e w g a z u n D:ℤ}
 (ft:EFrame true j 2 i b v k r e w g a z u n D)
 (pl:Place i v k r e w g a)
 (md:Middle69 i v k r e w g a)
 : rangeInputs D a b e g i k r u v w z:=by
 have dv:(32:ℤ) ∣ 2^j:=pow_dvd_pow 2 hj
 have gd:=Int.dvd_iff_emod_eq_zero.mp (dvd_trans dv ft.gd)
 have zd:=Int.dvd_iff_emod_eq_zero.mp (dvd_trans dv ft.zd)
 refine ⟨ft.st.ii,
  ft.st.bn,
  ft.st.vn,
  ft.st.iv,
  ft.st.en,
  ft.st.eu,
  ft.st.er,
  ft.st.rn,
  ft.st.k,
  ft.st.so,
  ft.an,
  gd,
  pl.gn,
  zd,
  ft.ord,
  ft.lo,
  md.shift,
  fun h => md.three h.1 h.2,
  pl.pos,
  ?_⟩
 rcases ft.cases with ⟨f0,f1,f2,f3,f4⟩ | ⟨f0,f1,f2,fb⟩
 ·exact .inl ⟨f0,f1,f3,f4⟩
 rcases fb with ⟨f3,f4,f5,f6,f7⟩ | ⟨f3,f4,f5,f6,f7,f8⟩ | ⟨f3,f4,f5,f6⟩
 ·exact .inr (.inl ⟨f0,f3,f4⟩)
 ·exact .inr (.inr (.inl ⟨f0,f1,f4,f5,f6⟩))
 ·exact .inr (.inr (.inr (⟨f0,f1,f3,f5,f6⟩)))
theorem lowFromFrame {j:ℕ} (hj:4<=j) {i b v k r e w g a z u n D:ℤ}
 (ft:EFrame true j 1 i b v k r e w g a z u n D)
 (pl:Place i v k r e w g a)
 (md:Middle69 i v k r e w g a)
 : lowInputs D a b e g i k r u v w z:=by
 have dv:(16:ℤ) ∣ 2^j:=pow_dvd_pow 2 hj
 have gd:=Int.dvd_iff_emod_eq_zero.mp (dvd_trans dv ft.gd)
 have zd:=Int.dvd_iff_emod_eq_zero.mp (dvd_trans dv ft.zd)
 refine ⟨ft.st.ii,
  ft.st.bn,
  ft.st.vn,
  ft.st.iv,
  ft.st.en,
  ft.st.eu,
  ft.st.er,
  ft.st.rn,
  ft.st.k,
  ft.st.so,
  ft.an,
  gd,
  pl.gn,
  zd,
  ft.ord,
  ft.lo,
  md.large,
  ?_⟩
 rcases ft.cases with ⟨f0,f1,f2,f3,f4⟩ | ⟨f0,f1,f2,fb⟩
 ·exact .inl ⟨f0,f1,f2⟩
 rcases fb with ⟨f3,f4,f5,f6,f7⟩ | ⟨f3,f4,f5,f6,f7,f8⟩ | ⟨f3,f4,f5,f6⟩
 ·exact .inr (.inl ⟨f0,f3⟩)
 ·exact .inr (.inr (.inl ⟨f0,f1,f4,f6⟩))
 ·exact .inr (.inr (.inr (⟨f0,f1,f3,f5⟩)))
theorem volumeFromFrame {i b v k r e w g a z u n D d2 chi H:ℤ}
 (ft:EFrame true 5 0 i b v k r e w g a z u n D)
 (pl:Place i v k r e w g a)
 (md:Middle69 i v k r e w g a)
 (fee:Fees g e u n D d2) (eq75:ush75 i r e w g a z u D chi H)
 (hmid : -i ≤ H) (hsq : ∃ t:ℤ,H+(-w)=2*t)
 : ∃ C y:ℤ,volumeInputs C D H a b chi d2 e g i k n r u v w y z:=by
 have gd:g % 32=0:=Int.dvd_iff_emod_eq_zero.mp ft.gd
 have zd:z % 32=0:=Int.dvd_iff_emod_eq_zero.mp ft.zd
 obtain ⟨C,y,bal,cn,cb,yn,yb,cp,cl,ce,tri⟩:=eq75
 refine ⟨C,y,?_⟩
 refine ⟨ft.st.ii,
  ft.st.bn,
  ft.st.vn,
  ft.st.iv,
  ft.st.en,
  ft.st.eu,
  ft.st.er,
  ft.st.rn,
  ft.st.k,
  ft.st.so,
  ft.an,
  gd,
  pl.gn,
  zd,
  ft.ord,
  ft.lo,
  md.shift,
  pl.pos,
  pl.tight,
  fee.tw,
  feeNear fee,
  fee.pay2,
  bal,
  cn,
  cb,
  yn,
  yb,
  cp,
  cl,
  fun h => ce h.1 h.2.1 h.2.2,
  ?_,
  hmid,
  middleParity hsq,
  ?_⟩
 ·dsimp only at tri
  rcases tri with ⟨he,hl⟩ | ⟨he,hl⟩ | ⟨he,hl⟩
  ·exact .inr (.inr ⟨he,hl⟩)
  ·exact .inl ⟨he.symm,hl⟩
  ·exact .inr (.inl ⟨he,he.symm ▸ hl⟩)
 rcases ft.cases with ⟨f0,f1,f2,f3,f4⟩ | ⟨f0,f1,f2,fb⟩
 ·exact .inl f0
 rcases fb with ⟨f3,f4,f5,f6,f7⟩ | ⟨f3,f4,f5,f6,f7,f8⟩ | ⟨f3,f4,f5,f6⟩
 ·exact .inr (.inl ⟨f0,f1,f3⟩)
 ·exact .inr (.inr (.inl ⟨f0,f1,f6,f7,(by simpa only [show (2:ℤ)^0=1 by decide,<- mul_assoc,show (2:ℤ)*1=2 by decide] using f8)⟩))
 ·exact .inr (.inr (.inr (⟨f0,f1,f3,f4⟩)))
theorem changeFromFrame {i b v k r e w g a z u n D d2 chi H:ℤ}
 (ft:EFrame true 5 0 i b v k r e w g a z u n D)
 (pl:Place i v k r e w g a)
 (md:Middle69 i v k r e w g a)
 (fee:Fees g e u n D d2) (eq75:ush75 i r e w g a z u D chi H)
 (hmid : -i ≤ H) (hsq : ∃ t:ℤ,H+(-w)=2*t)
 : changeInputs D a b d2 e g i k n r u v w z:=by
 have gd:g % 32=0:=Int.dvd_iff_emod_eq_zero.mp ft.gd
 have zd:z % 32=0:=Int.dvd_iff_emod_eq_zero.mp ft.zd
 obtain ⟨C,y,bal,cn,cb,yn,yb,cp,cl,ce,tri⟩:=eq75
 refine ⟨ft.st.ii,
  ft.st.bn,
  ft.st.vn,
  ft.st.iv,
  ft.st.en,
  ft.st.eu,
  ft.st.er,
  ft.st.rn,
  ft.st.k,
  ft.st.so,
  ft.an,
  fun hv => (pl.three hv).1,
  gd,
  pl.gn,
  zd,
  ft.ord,
  ft.lo,
  md.shift,
  sourceAtZero pl ft.st,
  pl.pos,
  by clear * - bal cn yb hmid;omega,
  by have h:=fee.tw;clear * - h;omega,
  fee.tw,
  feeNear fee,
  fee.pay2,
  ?_⟩
 rcases ft.cases with ⟨f0,f1,f2,f3,f4⟩ | ⟨f0,f1,f2,fb⟩
 ·exact .inl ⟨f0,f1,f3⟩
 rcases fb with ⟨f3,f4,f5,f6,f7⟩ | ⟨f3,f4,f5,f6,f7,f8⟩ | ⟨f3,f4,f5,f6⟩
 ·exact .inr (.inl ⟨f0,f3,f4,f7⟩)
 ·exact .inr (.inr (.inl ⟨f0,f1,f4,f5,f6,f7,(by simpa only [show (2:ℤ)^0=1 by decide,<- mul_assoc,show (2:ℤ)*1=2 by decide] using f8)⟩))
 ·exact .inr (.inr (.inr (⟨f0,f1,f3,f4⟩)))
theorem placeProjection {k r w a e G C v i b p T u:ℤ}
 (pl:Place53 k r w a e G C v i b p T u) (gn:0<=G) :
 Place i v k r e w G a:=
 ⟨gn,pl.three,pl.zero,fun hg => (pl.pos hg).1,fun hg => (pl.pay.tight hg).1,pl.peak⟩
theorem feeProjection {g z e u n D d1 d2:ℤ}
 (h:(e+u)%8<=1/\(u=0->0<n->0<g->n-n%2<=D/\(D+e<=0\/8 ∣ D+2*e))/\
  (g-z)/32-((g-z)/32)%2+2*(z/32)<=d1/\-2*((e+u)%8)<=d2/\
  (u=0->0<n->0<g->(n+e)%8<=1/\8*((n+e)/8-((n+e)/8)%2)-2*e<=d2)) :
 Fees g e u n D d2:=⟨h.1,h.2.1,h.2.2.2.1,h.2.2.2.2⟩
structure Point where
 i:ℤ
 b:ℤ
 v:ℤ
 k:ℤ
 t:ℤ
 e:ℤ
 R:ℤ
 g:ℤ
 a:ℤ
 z:ℤ
 u:ℤ
 n:ℤ
 D:ℤ
 H:ℤ
 chi:ℤ
 d2:ℤ
 c:ℤ
def Point.r (p:Point):=2*p.t+p.e
def Point.w (p:Point):=p.g-p.R
def Point.mass (p:Point):=if 0 < p.g then p.e else 0
def Point.sp (p:Point):=uhd p.i p.v p.r p.w p.g
def Point.frame (p:Point) (st:Bool) (j l:ℕ):=
 EFrame st j l p.i p.b p.v p.k p.r p.e p.w p.g p.a p.z p.u p.n p.D
def Point.place (p:Point):=Place p.i p.v p.k p.r p.e p.w p.g p.a
def Point.mid (p:Point):=Middle69 p.i p.v p.k p.r p.e p.w p.g p.a
def Point.fees (p:Point):=Fees p.g p.e p.u p.n p.D p.d2
def Point.pivot (p:Point):=ush75 p.i p.r p.e p.w p.g p.a p.z p.u p.D p.chi p.H
def Point.square (p:Point):=∃ t:ℤ,p.H+(-p.w)=2*t
def booked {ι : Type} (x:ℕ->ℚ) (z:ℚ) (S:Finset ι) (p : ι->Point):=
 Account x z (∑ t ∈ S,(p t).i) (∑ t ∈ S,(p t).b) (∑ t ∈ S,(p t).v)
  (∑ t ∈ S,(p t).k) (∑ t ∈ S,(p t).t) (∑ t ∈ S,(p t).e)
  (∑ t ∈ S,(p t).R) (∑ t ∈ S,(p t).g) (∑ t ∈ S,(p t).a)
  (∑ t ∈ S,(p t).a%2) (∑ t ∈ S,(p t).c)
variable {ι : Type} {x : ℕ → ℚ} {z : ℚ} {S : Finset ι} {p : ι → Point}
theorem orderK (ac:booked x z S p):((∑ t ∈ S,(p t).k:ℤ):ℚ)=x 10/2:=by
 linear_combination ac.ik / 2
theorem orderR (ac:booked x z S p):((∑ t ∈ S,(p t).r:ℤ):ℚ)=x 17+x 15-x 19:=by
 simp only [Point.r,Finset.sum_add_distrib,<- Finset.mul_sum,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
 exact ac.ir
theorem orderW (ac:booked x z S p):((∑ t ∈ S,(p t).w:ℤ):ℚ)=524288+(x 18-x 19)/2-x 14:=by
 simp only [Point.w,Finset.sum_sub_distrib,Int.cast_sub]
 exact congrArg₂ (· - ·) ac.ig ac.iw
theorem orderA (ac:booked x z S p):((∑ t ∈ S,((p t).a-(p t).a%2):ℤ):ℚ)=x 8-z:=by
 simp only [Finset.sum_sub_distrib,Int.cast_sub]
 exact congrArg₂ (· - ·) ac.ia ac.iz
theorem orderC (ac:booked x z S p) {m:ℤ} (hc : ∀ t,(p t).c=(p t).g-(p t).g%m) :
 ((∑ t ∈ S,((p t).g-(p t).g%m):ℤ):ℚ)<=(x 18-x 19)/2+(x 15-2*x 19)/4:=by
 rw [<- Finset.sum_congr (s₁:=S) (s₂:=S) rfl (fun t _ => hc t)]
 have hi:=ac.ic
 unfold yDegree at hi
 linear_combination hi / 4
theorem orderD (hd:(∑ t ∈ S,(p t).D:ℤ)<=-1) :
 ((∑ t ∈ S,(p t).D:ℤ):ℚ)<=-1:=by exact_mod_cast hd
theorem orderFee (hd:(∑ t ∈ S,(p t).d2:ℤ)<=0) :
 ((∑ t ∈ S,(p t).d2:ℤ):ℚ)<=0:=by exact_mod_cast hd
theorem orderSp (hs:((∑ t ∈ S,(p t).sp:ℤ):ℚ)=x 23) :
 (↑(∑ t ∈ S,(if (p t).g=0 then (0:ℤ) else
  if 2*(p t).r-(p t).w+2*(p t).i-4*(p t).v<=0 then 0
  else 2*(p t).r-(p t).w+2*(p t).i-4*(p t).v)):ℚ)=x 23:=by
 simp only [uhdEq]
 exact hs
def pair76 (yDeg M:ℤ):=
 17248<=yDeg\/yDeg < 4500\/4096*M<=2097152+2131*yDeg
def strict76 (yDeg M:ℤ):=
 36000<=yDeg\/320*M<=2097152+133*yDeg/\(yDeg < 17248\/576*M<=2097152+265*yDeg)
theorem pairMass {yDeg M:ℤ} (hy:(yDeg:ℚ)=yDegree x) (h:pair76 yDeg M)
 (lo:4500<=yDegree x) (hi:yDegree x < 17248) :
 (M:ℚ)<=(2097152+2131*yDegree x)/4096:=by
 rw [<- hy] at lo hi ⊢
 have a:(4500:ℤ)<=yDeg:=by exact_mod_cast lo
 have b:yDeg < (17248:ℤ):=by exact_mod_cast hi
 rcases h with h | h | h
 ·exact (not_le_of_gt b h).elim
 ·exact (not_lt_of_ge a h).elim
 have hh:=Int.cast_le (R:=ℚ) |>.mpr h
 push_cast at hh
 linear_combination hh / 4096
theorem upperMass {yDeg M:ℤ} (hy:(yDeg:ℚ)=yDegree x) (h:strict76 yDeg M)
 (lo:32000<=yDegree x) :
 36000<=yDegree x\/(M:ℚ)<=(2097152+265*yDegree x)/576:=by
 rw [<- hy] at lo ⊢
 have a:(32000:ℤ)<=yDeg:=by exact_mod_cast lo
 rcases h with h | ⟨_,h|h⟩
 ·left
  exact_mod_cast h
 ·omega
 right
 have hh:=Int.cast_le (R:=ℚ) |>.mpr h
 push_cast at hh
 linear_combination hh / 576
def pairBook (x:ℕ->ℚ) (z:ℚ):Prop:=
 ∃ (ι : Type) (S:Finset ι) (p : ι->Point),
 booked x z S p/\
 (∀ t,(p t).frame false 4 3/\(p t).place)/\
 (∀ t,(p t).c=(p t).g-(p t).g%32)/\
 ((∑ t ∈ S,(p t).D:ℤ)<=-1)/\
 pair76 (∑ t ∈ S,(p t).e) (∑ t ∈ S,(p t).mass)
theorem pairFromBook (h:pairBook x z) (lo:4500<=yDegree x) (hi:yDegree x < 17248) :
 pairSupply x z:=by
 obtain ⟨ι,S,p,ac,pt,hc,hd,hm⟩:=h
 have mass:=pairMass ac.ie hm lo hi
 refine ⟨ι,S,(fun t => ⟨(p t).D,(p t).a,(p t).b,(p t).e,(p t).g,(p t).i,(p t).k,(p t).n,(p t).r,(p t).u,(p t).v,(p t).w,(p t).z⟩),?_,
  ac.ii,ac.iv,orderK ac,orderR ac,ac.ie,orderW ac,orderA ac,orderC ac hc,ac.ig,mass,orderD hd⟩
 intro t ht
 obtain ⟨ft,pl⟩:=pt t
 exact pairFromFrame ft pl
def upperBook (x:ℕ->ℚ) (z:ℚ):Prop:=
 ∃ (ι : Type) (S:Finset ι) (p : ι->Point),
 booked x z S p/\
 (∀ t,(p t).frame false 4 3/\(p t).place)/\
 (∀ t,(p t).c=(p t).g-(p t).g%32)/\
 strict76 (∑ t ∈ S,(p t).e) (∑ t ∈ S,(p t).mass)
theorem upperFromBook (h:upperBook x z) (lo:32000<=yDegree x) :
 36000<=yDegree x\/upperSupply x z:=by
 obtain ⟨ι,S,p,ac,pt,hc,hm⟩:=h
 rcases upperMass ac.ie hm lo with hi|mass
 ·exact .inl hi
 right
 refine ⟨ι,S,(fun t => ⟨(p t).D,(p t).a,(p t).b,(p t).e,(p t).g,(p t).i,(p t).k,(p t).r,(p t).u,(p t).v,(p t).w,(p t).z⟩),?_,
  ac.ii,ac.iv,orderK ac,orderR ac,ac.ie,orderW ac,orderA ac,orderC ac hc,mass⟩
 intro t ht
 obtain ⟨ft,pl⟩:=pt t
 exact upperFromFrame ft pl
def edgeBook (x:ℕ->ℚ) (z:ℚ):Prop:=
 ∃ (ι : Type) (S:Finset ι) (p : ι->Point),
 booked x z S p/\
 (∀ t,(p t).frame true 4 2/\(p t).place/\((p t).g=4*4->(p t).u=0->0 < (p t).n->2 ≤ (p t).D/\(4 ≤ (p t).n->6 ≤ (p t).D)))/\
 (∀ t,(p t).c=(p t).g-(p t).g%32)/\
 ((∑ t ∈ S,(p t).D:ℤ)<=-1)
theorem edgeFromBook (h:edgeBook x z) :
 edgeSupply x z:=by
 obtain ⟨ι,S,p,ac,pt,hc,hd⟩:=h
 refine ⟨ι,S,(fun t => ⟨(p t).D,(p t).a,(p t).b,(p t).e,(p t).g,(p t).i,(p t).k,(p t).n,(p t).r,(p t).u,(p t).v,(p t).w,(p t).z⟩),?_,
  ac.ii,ac.iv,orderK ac,orderR ac,ac.ie,orderW ac,orderC ac hc,ac.ig,orderD hd⟩
 intro t ht
 obtain ⟨ft,pl,near⟩:=pt t
 exact edgeFromFrame ft pl near
def rangeBook (x:ℕ->ℚ) (z:ℚ):Prop:=
 ∃ j:ℕ,5 ≤ j/\∃ (ι : Type) (S:Finset ι) (p : ι->Point),
 booked x z S p/\
 (∀ t,(p t).frame true j 2/\(p t).place/\(p t).mid)/\
 ((∑ t ∈ S,(p t).D:ℤ)<=-1)
theorem rangeFromBook (h:rangeBook x z) :
 rangeSupply x z:=by
 obtain ⟨j,hj,ι,S,p,ac,pt,hd⟩:=h
 refine ⟨ι,S,(fun t => ⟨(p t).D,(p t).a,(p t).b,(p t).e,(p t).g,(p t).i,(p t).k,(p t).r,(p t).u,(p t).v,(p t).w,(p t).z⟩),?_,
  ac.ii,ac.iv,orderK ac,orderR ac,ac.ie,orderW ac,ac.ig,orderD hd⟩
 intro t ht
 obtain ⟨ft,pl,md⟩:=pt t
 exact rangeFromFrame hj ft pl md
def lowBook (x:ℕ->ℚ) (z:ℚ):Prop:=
 ∃ j:ℕ,4 ≤ j/\∃ (ι : Type) (S:Finset ι) (p : ι->Point),
 booked x z S p/\
 (∀ t,(p t).frame true j 1/\(p t).place/\(p t).mid)/\
 ((∑ t ∈ S,(p t).D:ℤ)<=-1)/\
 (((∑ t ∈ S,(p t).sp:ℤ):ℚ)=x 23)
theorem lowFromBook (h:lowBook x z) :
 lowSupply x z:=by
 obtain ⟨j,hj,ι,S,p,ac,pt,hd,hs⟩:=h
 refine ⟨ι,S,(fun t => ⟨(p t).D,(p t).a,(p t).b,(p t).e,(p t).g,(p t).i,(p t).k,(p t).r,(p t).u,(p t).v,(p t).w,(p t).z⟩),?_,
  ac.ii,orderK ac,orderR ac,ac.ie,orderW ac,ac.ig,orderD hd,orderSp hs⟩
 intro t ht
 obtain ⟨ft,pl,md⟩:=pt t
 exact lowFromFrame hj ft pl md
def ratioBook (x:ℕ->ℚ) (z:ℚ):Prop:=
 ∃ (ι : Type) (S:Finset ι) (p : ι->Point),
 booked x z S p/\
 (∀ t,(p t).frame true 5 0/\(p t).place/\(p t).mid/\(p t).fees/\(p t).pivot/\(-(p t).i ≤ (p t).H)/\(p t).square)/\
 (∀ t,(p t).c=(p t).g-(p t).g%64)/\
 ((∑ t ∈ S,(p t).D:ℤ)<=-1)/\
 (((∑ t ∈ S,(p t).sp:ℤ):ℚ)=x 23)/\
 ((∑ t ∈ S,(p t).d2:ℤ)<=0)/\
 (((∑ t ∈ S,(p t).chi:ℤ):ℚ)<=x 16-(x 17-x 19)/2-1)/\
 (((∑ t ∈ S,(p t).H:ℤ):ℚ)=x 9)
theorem ratioFromBook (h:ratioBook x z) :
 volumeSupply x z/\changeSupply x z:=by
 obtain ⟨ι,S,p,ac,pt,hc,hd,hs,hd2,hcq,hh⟩:=h
 constructor
 ·have per (t : ι) : ∃ C y:ℤ,volumeInputs C ((p t).D) ((p t).H) ((p t).a) ((p t).b) ((p t).chi) ((p t).d2) ((p t).e) ((p t).g) ((p t).i) ((p t).k) ((p t).n) ((p t).r) ((p t).u) ((p t).v) ((p t).w) y ((p t).z):=by
   obtain ⟨ft,pl,md,fee,pivot,hmid,sq⟩:=pt t
   exact volumeFromFrame ft pl md fee pivot hmid sq
  choose C y hV using per
  refine ⟨ι,S,(fun t => ⟨C t,(p t).D,(p t).H,(p t).a,(p t).b,(p t).chi,(p t).d2,(p t).e,(p t).g,(p t).i,(p t).k,(p t).n,(p t).r,(p t).u,(p t).v,(p t).w,y t,(p t).z⟩),?_,
   ac.ii,orderK ac,orderR ac,orderW ac,orderC ac hc,ac.ig,orderSp hs,orderFee hd2,hcq,hh⟩
  intro t ht
  exact hV t
 ·refine ⟨ι,S,(fun t => ⟨(p t).D,(p t).a,(p t).b,(p t).d2,(p t).e,(p t).g,(p t).i,(p t).k,(p t).n,(p t).r,(p t).u,(p t).v,(p t).w,(p t).z⟩),?_,
   ac.ii,ac.iv,orderK ac,orderR ac,ac.ie,orderW ac,ac.ig,orderD hd,orderSp hs,orderFee hd2⟩
  intro t ht
  obtain ⟨ft,pl,md,fee,pivot,hmid,sq⟩:=pt t
  exact changeFromFrame ft pl md fee pivot hmid sq
theorem degreeOfSource (ac:booked x z S p) {yDeg:ℕ} (umx:(yDeg:ℚ)=yDegree x) :
 (∑ t ∈ S,(p t).e)=(yDeg:ℤ):=by
 have he:=ac.ie.trans umx.symm
 exact_mod_cast he
theorem makePair (ac:booked x z S p) {yDeg:ℕ} (umx:(yDeg:ℚ)=yDegree x)
 (ft : ∀ t,(p t).frame false 4 3)
 (pl : ∀ t,(p t).place) (root : ∀ t,(p t).c=(p t).g-(p t).g%32)
 (log:(∑ t ∈ S,(p t).D)<=-1)
 (cap:17248<=(yDeg:ℤ)\/(yDeg:ℤ) < 4500\/
  4096*(∑ t ∈ S,if 0 < (p t).g then (p t).e else 0)<=2097152+2131*(yDeg:ℤ)) :
 pairBook x z:=by
 refine ⟨ι,S,p,ac,fun t => ⟨ft t,pl t⟩,
  root,log,?_⟩
 rw [degreeOfSource ac umx]
 exact cap
theorem makeUpper (ac:booked x z S p) {yDeg:ℕ} (umx:(yDeg:ℚ)=yDegree x)
 (ft : ∀ t,(p t).frame false 4 3)
 (pl : ∀ t,(p t).place) (root : ∀ t,(p t).c=(p t).g-(p t).g%32)
 (cap:36000<=(yDeg:ℤ)\/
  320*(∑ t ∈ S,if 0 < (p t).g then (p t).e else 0)<=2097152+133*(yDeg:ℤ)/\
  ((yDeg:ℤ) < 17248\/
   576*(∑ t ∈ S,if 0 < (p t).g then (p t).e else 0)<=2097152+265*(yDeg:ℤ))) :
 upperBook x z:=by
 refine ⟨ι,S,p,ac,fun t => ⟨ft t,pl t⟩,root,?_⟩
 rw [degreeOfSource ac umx]
 exact cap
theorem makeEdge (ac:booked x z S p) (ft : ∀ t,(p t).frame true 4 2)
 (pl : ∀ t,(p t).place) (root : ∀ t,(p t).c=(p t).g-(p t).g%32)
 (near : ∀ t,(p t).g=4*4->(p t).u=0->0 < (p t).n->
  2<=(p t).D/\(4<=(p t).n->6<=(p t).D))
 (dn:4*(∑ t ∈ S,(p t).D)<=-4):edgeBook x z:=by
 refine ⟨ι,S,p,ac,fun t => ⟨ft t,pl t,near t⟩,
  root,?_⟩
 omega
theorem makeRange (ac:booked x z S p) {j:ℕ} (lj:2+3<=j)
 (ft : ∀ t,(p t).frame true j 2) (pl : ∀ t,(p t).place)
 (md : ∀ t,(p t).mid)
 (bound : ∀ w:ℤ,w ≤ 2^2->2^2*(∑ t ∈ S,(p t).D) ≤ -w):rangeBook x z:=by
 refine ⟨j,lj,ι,S,p,ac,fun t => ⟨ft t,pl t,md t⟩,?_⟩
 have h:=bound 4 (by decide)
 norm_num at h
 omega
theorem rangeSixSite {j:ℕ} (hj:9<=j) {i b v k r e w g a z u n D:ℤ}
 (ft:EFrame true j 6 i b v k r e w g a z u n D)
 (pl:Place i v k r e w g a) (md:Middle69 i v k r e w g a) :
 0<=24*i-80*v+20*k+21*r+8*e-4*w-20*g+1280*D:=by
 have dv:(512:ℤ) ∣ 2^j:=pow_dvd_pow 2 hj
 have gd:=Int.dvd_iff_emod_eq_zero.mp (dvd_trans dv ft.gd)
 have zd:=Int.dvd_iff_emod_eq_zero.mp (dvd_trans dv ft.zd)
 have ord:64*u=z+k-r+w:=ft.ord
 have lo:=ft.lo
 have gn:=pl.gn
 have an:=ft.an
 have pos:=pl.pos
 have three:=md.three
 have shift:=md.shift
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,kl,so⟩:=ft.st
 rcases ft.cases with ⟨f0,f1,_,f3,f4⟩ | ⟨f0,f1,_,fb⟩
 ·have tr:=three f0
  change -(k-r+w)<=64*D\/k-r+w<=64*D at f4
  lia
 have pe:=pos (by omega)
 rcases fb with ⟨f3,f4,_,_,_⟩ | ⟨_,f4,f5,f6,_,_⟩ | ⟨f3,_,f5,f6⟩
 ·lia
 ·change g-64*D<=r+i at f4
  by_cases h:g<=64*D
  ·omega
  ·have h64:64*D+64<=g:=by omega
   omega
 ·lia
def rangeSix (x:ℕ->ℚ):Prop:=
 25168384+160*x 6-48*x 5-48*x 4-8*x 14+24*x 18+50*x 19-58*x 15-42*x 17-20*x 10<=0
theorem makeRangeSix {ι : Type} {x:ℕ->ℚ} {z:ℚ} {S:Finset ι} {p : ι->Point}
 (ac:booked x z S p) {j:ℕ} (hj:9<=j)
 (ft : ∀ t,(p t).frame true j 6) (pl : ∀ t,(p t).place) (md : ∀ t,(p t).mid)
 (bound:(2:ℤ)^6*(∑ t ∈ S,(p t).D)<=-64):rangeSix x:=by
 have hd:(∑ t ∈ S,(p t).D:ℤ)<=-1:=by norm_num at bound;omega
 have raw:0<=∑ t ∈ S,(24*(p t).i-80*(p t).v+20*(p t).k+21*(p t).r+8*(p t).e-
  4*(p t).w-20*(p t).g+1280*(p t).D):=
  Finset.sum_nonneg fun t _ => rangeSixSite hj (ft t) (pl t) (md t)
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,<- Finset.mul_sum] at raw
 have hs:=Int.cast_nonneg (R:=ℚ) raw
 simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at hs
 have he:=ac.ie
 have hg:=ac.ig
 unfold qDegree at hg
 unfold yDegree at he
 unfold rangeSix
 linear_combination 2*hs+48*ac.ii-160*ac.iv+40*orderK ac+42*orderR ac+16*he -
  8*orderW ac-40*hg+2560*orderD hd
theorem makeLow (ac:booked x z S p) {j:ℕ} (lj:1+3<=j)
 (ft : ∀ t,(p t).frame true j 1) (pl : ∀ t,(p t).place)
 (md : ∀ t,(p t).mid)
 (bound:(2:ℤ)^1*(∑ t ∈ S,(p t).D)<=-2)
 (coord:((∑ t ∈ S,(p t).sp:ℤ):ℚ)=x 23):lowBook x z:=by
 refine ⟨j,lj,ι,S,p,ac,fun t => ⟨ft t,pl t,md t⟩,?_,
  coord⟩
 rw [pow_one] at bound
 omega
def Point.feeRows (a:Point) (d1:ℤ):=
 (a.e+a.u)%8<=1/\
 (a.u=0->0<a.n->0<a.g->a.n-a.n%2<=a.D/\(a.D+a.e<=0\/8 ∣ a.D+2*a.e))/\
 (a.g-a.z)/32-((a.g-a.z)/32)%2+2*(a.z/32)<=d1/\-2*((a.e+a.u)%8)<=a.d2/\
 (a.u=0->0<a.n->0<a.g->(a.n+a.e)%8<=1/\8*((a.n+a.e)/8-((a.n+a.e)/8)%2)-2*a.e<=a.d2)
theorem makeRatio (ac:booked x z S p) (ft : ∀ t,(p t).frame true 5 0)
 (pl : ∀ t,(p t).place) (root : ∀ t,(p t).c=(p t).g-(p t).g%64)
 (md : ∀ t,(p t).mid) {d1 : ι->ℤ} (sites75 : ∀ t,(p t).feeRows (d1 t))
 (eq75 : ∀ t,(p t).pivot) (lower : ∀ t,-(p t).i ≤ (p t).H)
 {middle nd y : ι->ℤ} (me : ∀ t,(p t).H=middle t-nd t)
 (mo : ∀ t,2*y t=(middle t-nd t)+((p t).R-(p t).g))
 (log:(∑ t ∈ S,(p t).D)<=-1)
 (coord:((∑ t ∈ S,(p t).sp:ℤ):ℚ)=x 23)
 (hi2:(∑ t ∈ S,(p t).d2)<=0)
 (hχ : ((∑ t ∈ S,(p t).chi:ℤ):ℚ)<=x 16-(x 17-x 19)/2-1)
 (feeq:(((∑ t ∈ S,middle t)-(∑ t ∈ S,nd t):ℤ):ℚ)=x 9) :
 ratioBook x z:=by
 refine ⟨ι,S,p,ac,?_,root,log,
  coord,hi2,hχ,?_⟩
 ·intro t
  refine ⟨ft t,pl t,md t,feeProjection (sites75 t),eq75 t,lower t,y t,?_⟩
  rw [mo t,me t,Point.w,neg_sub]
 ·simp only [me,Finset.sum_sub_distrib]
  exact feeq
end Site77
namespace ucl
open Site77
def uwR (A0 A1 V D0 U F W AA C0 GG:ℤ) (x:ℕ->ℚ) (z cost:ℚ):Prop:=
 V*x 6-A0*(x 4+x 5)+A1*x 5<=D0*(x 10/2)+U*uDegree x-W*(qDegree x-x 14)-
  F*yDegree x+AA*(x 8-z)+C0*((qDegree x-524288)+yDegree x/4)+cost-GG*qDegree x
abbrev u9W (x:ℕ->ℚ) (z:ℚ):Prop:=
 uwR 202568 113359 84205 16375 54000 25000 44250 0 18125 0 x z 0\/
 (∃j:ℚ,(4500<=yDegree x/\100*j<=51200+53*yDegree x)/\
  uwR 10000000 (-1053452) 10851970 5807199 2961673 6306616 4192801 1080152 1289202 1114981 x z (7235792*j))\/
 (17248<=yDegree x/\uwR 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 x z
  (2886696*((2097152+265*yDegree x)/576)))\/
 (32000<=yDegree x/\uwR 3205167044 1602654522 1526070290 882150250 374611750 1063414000 471285750 48337000 90631875 229600750 x z 0)
def EvenPlus (x:ℕ->ℚ) (z:ℚ):Prop:=
 uwR 202568 113359 84205 16375 54000 25000 44250 0 18125 0 x z 0\/
 (∃j:ℚ,(4500<=yDegree x/\100*j<=51200+53*yDegree x)/\
  yDegree x < 17248/\pairBook x z/\uwR 10000000 (-1053452) 10851970 5807199 2961673 6306616 4192801 1080152 1289202 1114981 x z (7235792*j))\/
 (17248<=yDegree x/\uwR 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 x z
  (2886696*((2097152+265*yDegree x)/576)))\/
 (32000<=yDegree x/\upperBook x z/\uwR 3205167044 1602654522 1526070290 882150250 374611750 1063414000 471285750 48337000 90631875 229600750 x z 0)
variable {x : ℕ → ℚ} {z db dp dt cash : ℚ}
theorem evenErase (h:EvenPlus x z):u9W x z:=by
 rcases h with a|⟨j,cap,_,_,b⟩|c|⟨hy,_,d⟩
 ·exact .inl a
 ·exact .inr (.inl ⟨j,cap,b⟩)
 ·exact .inr (.inr (.inl c))
 ·exact .inr (.inr (.inr ⟨hy,d⟩))
end ucl
namespace T60
open ucl Site77
def Edge32Rows77 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 (5955*db+5243*dp<=712*(x 10/2)+4531*uDegree x+(-5237)*yDegree x+(-3066)*qDegree x+713*(x 4+x 5)+(-9999)*x 6-16360+712*((17408+yDegree x)/3)+1535*((x 18-x 19)/2+yDegree x/4)+357*((6*(x 18-x 19)+yDegree x)/8)+0*fund/\(5004*db+5003*dp<=1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3073)*qDegree x+4754*(x 4+x 5)+(-9999)*x 6-16392+4753*((17408+yDegree x)/3)+1538*((x 18-x 19)/2+yDegree x/4)+415*((6*(x 18-x 19)+yDegree x)/8)+105*fund/\((6*db+5*dp<=(x 10/2)+4*uDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)/\6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)/\6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))/\uBRL x db dp)))\/
 (5882*db+5182*dp<=700*(x 10/2)+4482*uDegree x+(-5174)*yDegree x+(-3011)*qDegree x+701*(x 4+x 5)+(-9999)*x 6-16064+1*(yDegree x)+1507*((x 18-x 19)/2+yDegree x/4)+350*((6*(x 18-x 19)+yDegree x)/8)+0*fund/\(891848*db+891847*dp<=1*(x 10/2)+891846*uDegree x+(-891843)*yDegree x+(-525550)*qDegree x+833787*(x 4+x 5)+(-999999)*x 6-2802936+1*(yDegree x)+262776*((x 18-x 19)/2+yDegree x/4)+70961*((6*(x 18-x 19)+yDegree x)/8)+17740*fund/\((6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)/\6*db+5*dp<=(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)/\30*db+30*dp<=30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund)/\uBRS x db dp)))
def EdgeFee77 (x:ℕ->ℚ) (db dp cash cap:ℚ):Prop:=
 320*db+320*dp<=44*(x 10/2)+276*uDegree x-320*yDegree x-239*qDegree x
  +320*(x 4+x 5)-384*x 6-160*16+320*cap
  +120*((x 18-x 19)/2+yDegree x/4)+16*((6*(x 18-x 19)+yDegree x)/8)
  +44*(qDegree x-x 14)+11*cash
def EdgeBig77 (x:ℕ->ℚ) (db dp cash:ℚ):Prop:=
 1000*db+1000*dp<=134*(x 10/2)+866*uDegree x-1000*yDegree x-738*qDegree x
  +1000*(x 4+x 5)-1000*x 6-493*32
  +370*((x 18-x 19)/2+yDegree x/4)+37*((6*(x 18-x 19)+yDegree x)/8)
  +134*(qDegree x-x 14)+34*cash
def EdgeWork77 (x:ℕ->ℚ) (db dp cash:ℚ):Prop:=
 (x 10<=x 11\/x 10<=2*x 8+4*x 14)/\
 ((EdgeFee77 x db dp cash ((4550+yDegree x)/3)/\EdgeFee77 x db dp cash ((1000+11*yDegree x)/20))\/
  (EdgeBig77 x db dp cash/\4096<=yDegree x/\EdgeFee77 x db dp cash (yDegree x)))
def EdgePlus (x:ℕ->ℚ) (z db dp cash:ℚ):Prop:=
 (Site77.edgeBook x z/\EdgeHead x db dp)\/Edge32Rows77 x db dp cash\/
 (EdgeTail x db dp cash/\EdgeWork77 x db dp cash)
def paid4831 (x:ℕ->ℚ) (db dp cash:ℚ):Prop:=
 46*db+33*dp<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x
  +50*(x 4+x 5)-36*x 6-160+2*(cash+2*dp)
def paid6921 (x:ℕ->ℚ) (db dp cash:ℚ):Prop:=
 75107*db+54024*dp<=21084*(x 10/2)+32940*uDegree x-54021*yDegree x
  +(qDegree x-x 14)-32938*qDegree x+100000*(x 4+x 5)-94314*x 6-32940*16
  +2174*(cash+2*dp)
def LongPlus (x:ℕ->ℚ) (z db dp dt cash:ℚ):Prop:=
 (12149*db+12146*dp<=(2135)*(x 10/2)+(10011)*uDegree x+(-9997)*yDegree x+(2132)*(qDegree x-x 14)+(-9997)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(9999)*(-64)+(10000)*1+(1136)*cash/\14*db+13*dp<=3*(x 10/2)+10*uDegree x+2*(qDegree x-x 14)-10*qDegree x+14*(x 4+x 5)-640*(1)+cash/\(uBSF x z db dp dt cash/\46*db+33*dp<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash))\/
 (41*db+26*dp<=13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1)/\45*db+28*dp<=14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1)/\(uBSI x db dp/\((rangeBook x z/\11601*db+7816*dp<=(3404)*(x 10/2)+(4412)*uDegree x+(-2458)*yDegree x+(-381)*(qDegree x-x 14)+(-4397)*qDegree x+(10005)*(x 4+x 5)+(-9382)*x 6+(4400)*(-4)+1000*(cash+2*dp)/\10881*db+6802*dp<=(3399)*(x 10/2)+(3403)*uDegree x+(-2230)*yDegree x+(-680)*(qDegree x-x 14)+(-3397)*qDegree x+(8746)*(x 4+x 5)+(-9999)*x 6+(3398)*(-4)/\16*db+10*dp<=5*(x 10/2)+5*uDegree x-6*yDegree x-(qDegree x-x 14)-5*qDegree x+14*(x 4+x 5)-2*x 6-20*(1)+cash/\96*db+60*dp<=30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4)/\1272*db+883*dp<=(363)*(x 10/2)+(520)*uDegree x+(-263)*yDegree x+(-26)*(qDegree x-x 14)+(-514)*qDegree x+(1002)*(x 4+x 5)+(-999)*x 6+(515)*(-4)+(22)*(cash+2*dp))\/paid4831 x db dp cash/\8007*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(1)*yDegree x+(-500)*(qDegree x-x 14)+(-2499)*qDegree x+(3002)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8)/\7976*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(-2654)*yDegree x+(-469)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8)/\196044*db+196041*dp<=(35516)*(x 10/2)+(160525)*uDegree x+(2700)*yDegree x+(35513)*(qDegree x-x 14)+(-160510)*qDegree x+(1000005)*(x 4+x 5)+(-176028)*x 6+(160513)*(-8)+(33334)*cash/\441*db+285*dp<=135*(x 10/2)+150*uDegree x-75*yDegree x-21*(qDegree x-x 14)-150*qDegree x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash/\116577*db+77514*dp<=(34946)*(x 10/2)+(42568)*uDegree x+(-23215)*yDegree x+(-4117)*(qDegree x-x 14)+(-42562)*qDegree x+(100002)*(x 4+x 5)+(-95795)*x 6+(42563)*(-8)+(521)*(cash+2*dp))))\/
 (5441*db+5438*dp<=(955)*(x 10/2)+(4483)*uDegree x+(-4574)*yDegree x+(952)*(qDegree x-x 14)+(-4469)*qDegree x+(10005)*(x 4+x 5)+(-6748)*x 6+(4471)*(-16)+(10000)*((yDegree x+44)/2)+(909)*cash/\16*db+16*dp<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+58*(x 4+x 5)-208*(1)+2*cash/\(uBSA x db dp/\(62*db+40*dp<=19*(x 10/2)+21*uDegree x-40*yDegree x-3*(qDegree x-x 14)-21*qDegree x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((yDegree x+44)/2)+1*cash)))\/
 (7988*db+5005*dp<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6332)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3)/\7988*db+5005*dp<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3)/\uBSE x db dp/\(39*db+39*dp<=7*(x 10/2)+32*uDegree x-29*yDegree x+7*(qDegree x-x 14)-32*qDegree x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(yDegree x/3)+5*cash))\/
 (rangeSix x/\7978*db+5005*dp<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-472)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-64)+(7029)*(yDegree x/4)/\12138*db+12137*dp<=(2133)*(x 10/2)+(10004)*uDegree x+(-9999)*yDegree x+(2132)*(qDegree x-x 14)+(-9999)*qDegree x+(10002)*(x 4+x 5)+(-9999)*x 6+(10000)*(-64)+(10001)*(yDegree x/4)+(1135)*cash/\16*db+16*dp<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+13*(x 4+x 5)-14*x 6-832*(1)+5*(yDegree x/4)+4*cash/\(uBSC x db dp/\(78*db+53*dp<=23*(x 10/2)+30*uDegree x-53*yDegree x-2*(qDegree x-x 14)-30*qDegree x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(yDegree x/4)+1*cash)))\/
 (uBSJ x db dp cash/\46*db+33*dp<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash)\/
 (paid6921 x db dp cash/\7948*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2499)*qDegree x+(2943)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16)/\7948*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2500)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16)/\22*db+14*dp<=7*(x 10/2)+7*uDegree x-7*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1)/\22*db+14*dp<=7*(x 10/2)+7*uDegree x-6*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1)/\(uBSB x db dp cash/\46*db+33*dp<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash))\/
 15061*db+10686*dp<=(4245)*(x 10/2)+(6441)*uDegree x+(-3179)*yDegree x+(-130)*(qDegree x-x 14)+(-6426)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(6429)*(-2)+1094*(cash+2*dp)/\lowBook x z/\uBSG x db dp
def RatioTailPlus (x:ℕ->ℚ) (z db dp dt:ℚ):Prop:=
 uAQx x db dp dt\/(ratioBook x z/\uAQq x db dp dt/\uAYo x)\/XmL x db dp dt
def RatioPlus (x:ℕ->ℚ) (z db dp dt:ℚ):Prop:=
 721*db+373*dp<=443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+
  900*(x 4+x 5)-328*x 5-891*x 6/\
 0<=1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+
  6000*(x 4+x 5)-2073*x 5-6000*x 6/\
 0<=1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+
  6000*(x 4+x 5)-2179*x 5-6000*x 6/\
 8700*db+4850*dp<=3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6/\
 0<=2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6/\
 0<=4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+
  12*(x 4+x 5)-4*x 5-8*x 6+2*x 23/\
 (106*db+62*dp-49*dt<=38*(x 10/2)+24*uDegree x-10*yDegree x-6*(qDegree x-x 14)-32*qDegree x+75*(x 4+x 5)-75*x 6\/
  908*db+481*dp+41*dt<=359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6/\
   (FvK x\/RatioTailPlus x z db dp dt))
def MovePlus (x:ℕ->ℚ) (z db dp dt cash:ℚ):=
 LongPlus x z db dp dt cash\/RatioPlus x z db dp dt\/EdgePlus x z db dp cash
variable {x : ℕ → ℚ} {z db dp dt cash : ℚ}
theorem edgeRows (h:EdgePlus x z db dp cash) :
 (edgeBook x z/\EdgeHead x db dp)\/EdgeTail x db dp cash:=by
 rcases h with a | (a | b) | ⟨tail,_⟩
 ·exact .inl a
 ·exact .inr (.inl a)
 ·exact .inr (.inr (.inl b))
 ·exact .inr tail
theorem edgeErase (h:EdgePlus x z db dp cash):up6 x db dp cash:=
 (edgeRows h).imp And.right id
theorem ratioErase (h:RatioPlus x z db dp dt):XiA x z db dp dt:=by
 obtain ⟨a,b,c,d,e,f,tail⟩:=h
 refine ⟨a,b,c,d,e,f,?_⟩
 rcases tail with p | ⟨q,r|s|⟨_,u,v⟩|w⟩
 ·exact .inl p
 ·exact .inr ⟨q,.inl r⟩
 ·exact .inr ⟨q,.inr (.inl s)⟩
 ·exact .inr ⟨q,.inr (.inr (.inl ⟨u,v⟩))⟩
 ·exact .inr ⟨q,.inr (.inr (.inr w))⟩
theorem longErase (h:LongPlus x z db dp dt cash):uwU x z db dp dt cash:=by
 rcases h with a|⟨r5,r6,yr,arms⟩|b|c|⟨_,d⟩|e|⟨_,f⟩|⟨g,_,low⟩
 ·exact .inl a
 ·refine .inr (.inl ⟨r5,r6,yr,?_⟩)
  rcases arms with ⟨_,p⟩|⟨_,q⟩
  ·exact .inl p
  ·exact .inr q
 ·exact .inr (.inr (.inl b))
 ·exact .inr (.inr (.inr (.inl c)))
 ·exact .inr (.inr (.inr (.inr (.inl d))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inl e)))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inl f))))))
 ·exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨g,low⟩))))))
end T60
end ProximityPrize.SubmissionBinaryLower
