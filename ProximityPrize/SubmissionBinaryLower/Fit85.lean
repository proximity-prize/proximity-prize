import ProximityPrize.SubmissionBinaryLower.IntSumHigh73
import Mathlib.Tactic.Linarith
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ujG
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8000
theorem mIq{t p v z n₀ n₁ a h k e c o r j y u d b Zz E:ℤ}
 (ee:0<=E)
 (qa:2*o+1<=a+h)
 (n0:0<=n₀)
 (m6:0<=u)
 (y0:0<=y)
 (m9:h+2<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (ru:4*r<=b)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (obj11:1000000*t+2137647*n₀+1068663*n₁-1070781*v-129025*z+104*E<280613*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (pcH60:0<=3*j+-2*d+-1*a+-1*h)
 (pcH74:0<=-8388580+36*p+-4*o+b+-48*v+12*k+4*e)
 (pcH76:0<=-25165740+156*p+-12*o+4*j+8*d+3*b+-72*v+-4*Zz+4*z+-68*n₁+36*k+12*e)
 (ct_price77Df1:0<=23*p+-20*v+-8*z+a+5*k+3*e+-3*o+-4*d+-3145728)
 (bNy:0<=0+6*p-2*v-3*z-4*n₁+a+k+r-Zz)
 :False:=by
 rcases comp with comp|comp
 ·linarith only[ee,qa,n0,m6,y0,m9,m10,m11,m14,m15,comp,ru,ee69,fu,Int.add_one_le_of_lt obj11,pcH8,m17,pcH74,pcH76,ct_price77Df1,bNy]
 ·linarith only[ee,qa,n0,m6,y0,m10,m11,m14,m15,comp,ru,ee69,fu,Int.add_one_le_of_lt obj11,pcH8,m17,pcH60,pcH74,pcH76,ct_price77Df1,bNy]
theorem mIr{t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E:ℤ}
 (ee:0<=E)
 (qa:2*o+1<=a+h)
 (n0:0<=n₀)
 (y0:0<=y)
 (m9:h+2<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (ru:4*r<=b)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj3:1000000*t+2244772*n₀+1122289*n₁-1101832*v-109671*z+128*E<285150*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH17:0<=-1*o+j+2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (pcH61:0<=-3*j+2*d+a+h)
 (pcH63:0<=-2*y+-1*d+fo)
 (pcH90:0<=-4194276+18*p+b+-24*v+6*k+e)
 (pcH91:0<=-100662484+624*p+20*o+16*j+32*d+29*b+-288*v+-16*Zz+16*z+-272*n₁+144*k+14*e)
 (ct_bonus66:0<=k+-3*v+-1*Zz+a+-2*z+5*p+-4*n₁+r)
 (ct_price77Df2:0<=23*p+-20*v+-8*z+a+5*k+3*e+-3*o+-4*d+-3145728)
 (c_gainuDf1S8500:0<=6*p-2*v-3*z-4*n₁+a+k+r-Zz)
 :False:=by
 rcases comp with compl|compr
 ·linarith only[ee,qa,n0,y0,m9,m10,m11,m14,m15,ru,fu,ss,Int.add_one_le_of_lt obj3,pcH8,m17,pcH63,pcH90,pcH91,ct_bonus66,ct_price77Df2,c_gainuDf1S8500,compl]
 ·linarith only[ee,qa,n0,y0,m9,m11,ru,ee69,fu,ss,Int.add_one_le_of_lt obj3,pcH8,pcH17,m17,pcH61,pcH63,pcH90,pcH91,ct_price77Df2,c_gainuDf1S8500,compr]
theorem mIs{t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E:ℤ}
 (ee:0<=E)
 (qa:2*o+1<=a+h)
 (n0:0<=n₀)
 (nv:0<=v)
 (parts:p=n₀+n₁)
 (y0:0<=y)
 (m9:h+2<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m13:o=j+2*y)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (ru:4*r<=b)
 (splitC:2*e-2*o-2*t+7-c<=0\/e<=2*o+2*c-2/\e<=2*a+4*r)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj5:1000000*t+2284487*n₀+1142110*n₁-1125920*v-108072*z+117*E<286390*1000000)
 (yh:a+h=3*j-2*d)
 (m16:fo=d+2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (pcH93:0<=-12582828+76*p+12*r+-8*j+24*d+3*b+-88*v+-12*Zz+4*z+-8*n₁+12*a+24*k)
 (ct_price77Df3:0<=36*p+-28*v+-12*z+4*a+8*k+2*e+-2*o+4*r+2*j+-4*d+b+-6291428)
 (zDf30:0<=17*p-12*v-7*z-12*n₁+2*a+3*k+3*r+2*j-3*d-3*Zz)
 :False:=by
 rcases splitC with splitCl|splitCr
 ·linarith only[ee,qa,n0,nv,parts,y0,m10,m11,m13,m14,m15,ru,fu,ss,Int.add_one_le_of_lt obj5,yh,m16,m17,pcH93,ct_price77Df3,zDf30,splitCl]
 ·linarith only[ee,qa,n0,nv,parts,y0,m9,m10,m11,m13,ru,fu,ss,Int.add_one_le_of_lt obj5,yh,m16,m17,pcH93,ct_price77Df3,zDf30,splitCr.1]
theorem mJj{t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E:ℤ}
 (ee:0<=E)
 (qa:2*o+1<=a+h)
 (n0:0<=n₀)
 (nv:0<=v)
 (parts:p=n₀+n₁)
 (m6:0<=u)
 (y0:0<=y)
 (m8:a<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (det656:0<=2*o+t+-1*k+-1*h+-4\/0<=2*t+a+-1*k+-1*h+-1*c+-7\/0<=2*o+2*t+-2*k+-1*c+-7)
 (m12:2*o+c+3<=2*t)
 (m13:o=j+2*y)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (rev:2*a+4*r<=k\/2*a+4*r<=e)
 (triZ78:k<=e\/k<=2*a+4*r)
 (ru:4*r<=b)
 (eighthPrice:1000000*t+1924341*n₀+961526*n₁-961668*v-592*E-171022*z<273493363308)
 (ee69:e<=2*t+c-5)
 (splitC:2*e-2*o-2*t+7-c<=0\/e<=2*o+2*c-2/\e<=2*a+4*r)
 (splitF:b-t+a-2*c+4<=0\/b<=4*c-4)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (pcH85:0<=-4+t+o+-1*e\/0<=-2+2*c+2*o+-1*e)
 (yh:a+h=3*j-2*d)
 (m16:fo=d+2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (u2:0<=9*(k-4*v)-(1048576+o-e)-10*Zz+2*a+4*d-j-3*z+31*p+3*v)
 (pcH99:0<=40*p+8*j+-12*d+108*v+-12*Zz+-12*z+2*a+9*k)
 (pcH100:0<=-2097152+30*p+-2*o+2*r+-3*j+4*d+-28*v+-6*Zz+-4*z+-16*n₁+3*a+8*k+2*e)
 (pcH1766:0<=16*(k-4*v)-2*(1048576+o-e)-16*Zz+6*a+4*d-2*j-10*z+60*p-32*n₁+4*r+8*v)
 (ct_bonus68:0<=-1048576+8*k+-8*v+-1*o+e+-8*Zz+3*a+9*d+-4*j+-5*z+31*p+-17*n₁+2*r)
 (ct_exc338:0<=a+5*z+-6*E+34*p+-32*v+-6*z+2*a+9*k+2*e+-2*o+-8*Zz+-2097152+34*p+-32*v+-6*z+2*a+9*k+2*e+-2*o+-8*Zz+-2097152)
 (ct_pay258x7:0<=34*p+-32*v+-6*z+2*a+9*k+2*e+-2*o+-8*Zz+-2097152)
 (p78uDfw0:0<=18757*p+-21769*v+189*z+-56*n₁+1372*a+6094*k+96*e+-96*o+7*r+-2607*j+7725*d+-7931*Zz+-432*E+-100663296)
 (p79uDfwB:0<=-50331648+232*p+-240*v+-4*z+-44*n₁+16*a+60*k+12*e+-12*o+36*r+-4*j+9*b+16*Zz\/0<=-1048576+26*p+-24*v+-4*z+-12*n₁+2*a+7*k+1*e+-1*o+1*r+-1*j+3*d+-7*Zz)
 (bNy:0<=-12582912+76*p-94*v-2*z+6*a+24*k+12*r-2*j+12*d+3*b-8*Zz\/0<=0+25*p-25*v-3*z-11*n₁+2*a+7*k+r+3*d-9*Zz)
 (zDfw:0<=106*p-28*v-21*z-49*n₁+10*a+27*k+6*r-10*j+y+28*d-34*Zz-E\/0<=20*p-20*v-5*z-13*n₁+2*a+5*k+r+d-6*Zz)
 :False:=by
 rcases splitC with splitCl|splitCr
 ·rcases rev with revl|revr
  ·rcases splitF with splitFl|splitFr
   ·rcases p79uDfwB with p79uDfwBl|p79uDfwBr
    ·rcases bNy with paid80l|paid80r
     ·rcases zDfw with zDfwl|zDfwr
      ·linarith only[ee,n0,nv,parts,m8,m10,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ss,m16,pcH99,pcH1766,splitCl,splitFl,p79uDfwBl,paid80l,zDfwl]
      ·linarith only[n0,nv,parts,m8,m10,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,m17,pcH1766,p78uDfw0,splitCl,splitFl,p79uDfwBl,paid80l,zDfwr]
     ·linarith only[n0,nv,parts,m8,m10,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,m17,ct_bonus68,ct_pay258x7,p78uDfw0,splitCl,splitFl,p79uDfwBl,paid80r]
    ·linarith only[ee,qa,n0,nv,parts,m6,y0,m10,m11,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,yh,m17,u2,p78uDfw0,splitCl,splitFl,p79uDfwBr]
   ·rcases bNy with paid80l|paid80r
    ·rcases zDfw with zDfwl|zDfwr
     ·rcases p79uDfwB with p79uDfwBl|p79uDfwBr
      ·linarith only[ee,n0,nv,parts,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,fu,ss,m16,pcH99,pcH1766,splitCl,revl,splitFr,paid80l,zDfwl,p79uDfwBl]
      ·linarith only[n0,nv,parts,m6,y0,m11,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,ss,m16,m17,pcH99,ct_exc338,splitCl,splitFr,paid80l,p79uDfwBr]
     ·rcases p79uDfwB with p79uDfwBl|p79uDfwBr
      ·linarith only[n0,nv,parts,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,fu,m17,pcH1766,p78uDfw0,splitCl,revl,splitFr,paid80l,zDfwr,p79uDfwBl]
      ·linarith only[n0,nv,parts,m6,y0,m11,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,ss,m16,m17,pcH99,ct_exc338,splitCl,splitFr,paid80l,p79uDfwBr]
    ·linarith only[ee,n0,nv,parts,m8,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,fu,m17,u2,ct_pay258x7,p78uDfw0,splitCl,revl,paid80r]
  ·rcases splitF with splitFl|splitFr
   ·rcases det656 with det656l|det656r
    ·rcases p79uDfwB with p79uDfwBl|p79uDfwBr
     ·rcases bNy with paid80l|paid80r
      ·rcases zDfw with zDfwl|zDfwr
       ·linarith only[ee,qa,n0,nv,parts,m10,m11,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,ss,yh,m16,pcH1766,splitCl,revr,splitFl,p79uDfwBl,paid80l,zDfwl]
       ·linarith only[n0,nv,parts,m10,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,m17,pcH1766,p78uDfw0,splitCl,revr,splitFl,p79uDfwBl,paid80l,zDfwr]
      ·linarith only[n0,nv,parts,m10,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,m17,ct_bonus68,ct_pay258x7,p78uDfw0,splitCl,revr,splitFl,p79uDfwBl,paid80r]
     ·linarith only[ee,qa,n0,nv,parts,m6,y0,m11,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,m17,u2,p78uDfw0,splitCl,splitFl,det656l,p79uDfwBr]
    ·rcases det656r with det656rl|det656rr
     ·rcases p79uDfwB with p79uDfwBl|p79uDfwBr
      ·rcases zDfw with zDfwl|zDfwr
       ·linarith only[ee,qa,n0,nv,parts,m10,m11,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,ss,yh,m16,pcH100,pcH1766,splitCl,revr,splitFl,p79uDfwBl,zDfwl]
       ·rcases bNy with paid80l|paid80r
        ·linarith only[n0,nv,parts,m10,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,m17,pcH1766,p78uDfw0,splitCl,revr,splitFl,p79uDfwBl,zDfwr,paid80l]
        ·linarith only[ee,n0,nv,parts,m10,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,m17,p78uDfw0,splitCl,revr,splitFl,p79uDfwBl,zDfwr,paid80r]
      ·linarith only[ee,qa,n0,nv,parts,m6,y0,m11,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,m17,u2,p78uDfw0,splitCl,splitFl,det656rl,p79uDfwBr]
     ·rcases p79uDfwB with p79uDfwBl|p79uDfwBr
      ·rcases bNy with paid80l|paid80r
       ·rcases zDfw with zDfwl|zDfwr
        ·linarith only[ee,qa,n0,nv,parts,m10,m11,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,ss,yh,m16,pcH1766,revr,splitFl,det656rr,p79uDfwBl,paid80l,zDfwl]
        ·linarith only[n0,nv,parts,m10,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,m17,pcH1766,p78uDfw0,revr,splitFl,det656rr,p79uDfwBl,paid80l,zDfwr]
       ·linarith only[n0,nv,parts,m10,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,m17,ct_bonus68,ct_pay258x7,p78uDfw0,revr,splitFl,det656rr,p79uDfwBl,paid80r]
      ·linarith only[ee,qa,n0,nv,parts,y0,m11,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,ss,yh,m16,m17,u2,p78uDfw0,splitFl,det656rr,p79uDfwBr]
   ·rcases pcH85 with pcH85l|pcH85r
    ·rcases triZ78 with triZ78l|triZ78r
     ·rcases p79uDfwB with p79uDfwBl|p79uDfwBr
      ·rcases bNy with paid80l|paid80r
       ·rcases zDfw with zDfwl|zDfwr
        ·linarith only[ee,qa,n0,nv,parts,m11,m14,m15,Int.add_one_le_of_lt eighthPrice,ee69,fu,ss,yh,m16,pcH1766,splitCl,revr,splitFr,triZ78l,p79uDfwBl,paid80l,zDfwl]
        ·linarith only[n0,nv,parts,m11,m13,m14,m15,Int.add_one_le_of_lt eighthPrice,ee69,fu,m17,pcH1766,p78uDfw0,splitCl,revr,splitFr,triZ78l,p79uDfwBl,paid80l,zDfwr]
       ·linarith only[n0,nv,parts,m11,m13,m14,m15,Int.add_one_le_of_lt eighthPrice,ee69,fu,m17,ct_bonus68,ct_pay258x7,p78uDfw0,splitCl,revr,splitFr,triZ78l,p79uDfwBl,paid80r]
      ·linarith only[ee,qa,n0,nv,parts,y0,m11,m14,m15,Int.add_one_le_of_lt eighthPrice,ee69,fu,ss,yh,m16,m17,u2,p78uDfw0,splitCl,splitFr,triZ78l,p79uDfwBr]
     ·rcases p79uDfwB with p79uDfwBl|p79uDfwBr
      ·rcases zDfw with zDfwl|zDfwr
       ·linarith only[ee,qa,n0,nv,parts,m11,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,ss,yh,m16,pcH100,pcH1766,splitCl,revr,splitFr,p79uDfwBl,zDfwl]
       ·rcases bNy with paid80l|paid80r
        ·linarith only[n0,nv,parts,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,m17,pcH1766,p78uDfw0,splitCl,revr,splitFr,p79uDfwBl,zDfwr,paid80l]
        ·linarith only[ee,n0,nv,parts,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,m17,p78uDfw0,splitCl,revr,splitFr,p79uDfwBl,zDfwr,paid80r]
      ·linarith only[ee,qa,n0,nv,parts,m6,y0,m11,m14,m15,Int.add_one_le_of_lt eighthPrice,ee69,fu,ss,yh,m16,m17,u2,p78uDfw0,splitCl,splitFr,p79uDfwBr]
    ·rcases bNy with paid80l|paid80r
     ·rcases p79uDfwB with p79uDfwBl|p79uDfwBr
      ·rcases zDfw with zDfwl|zDfwr
       ·linarith only[ee,qa,n0,nv,parts,m11,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,ss,yh,m16,pcH1766,splitCl,revr,splitFr,paid80l,p79uDfwBl,zDfwl]
       ·linarith only[n0,nv,parts,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,m17,pcH1766,p78uDfw0,splitCl,revr,splitFr,paid80l,p79uDfwBl,zDfwr]
      ·linarith only[n0,nv,parts,m6,y0,m11,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,ss,m16,m17,pcH99,ct_exc338,splitCl,splitFr,paid80l,p79uDfwBr]
     ·linarith only[ee,n0,nv,parts,m8,m11,m12,m13,m14,m15,Int.add_one_le_of_lt eighthPrice,ee69,fu,m17,u2,ct_pay258x7,p78uDfw0,splitCl,revr,paid80r]
 ·rcases splitF with splitFl|splitFr
  ·rcases p79uDfwB with p79uDfwBl|p79uDfwBr
   ·rcases bNy with paid80l|paid80r
    ·rcases zDfw with zDfwl|zDfwr
     ·linarith only[ee,n0,nv,parts,m8,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,ss,m16,pcH1766,splitCr.1,splitFl,p79uDfwBl,paid80l,zDfwl]
     ·linarith only[n0,nv,parts,m8,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,m17,pcH1766,p78uDfw0,splitCr.1,splitFl,p79uDfwBl,paid80l,zDfwr]
    ·linarith only[n0,nv,parts,m8,m10,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,m17,ct_bonus68,ct_pay258x7,p78uDfw0,splitCr.1,splitFl,p79uDfwBl,paid80r]
   ·linarith only[ee,qa,n0,nv,parts,m6,y0,m11,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,yh,m17,u2,p78uDfw0,splitCr.1,splitFl,p79uDfwBr]
  ·rcases bNy with paid80l|paid80r
   ·rcases p79uDfwB with p79uDfwBl|p79uDfwBr
    ·rcases rev with revl|revr
     ·rcases zDfw with zDfwl|zDfwr
      ·linarith only[ee,n0,nv,parts,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,ss,m16,pcH1766,splitCr.1,splitFr,paid80l,p79uDfwBl,revl,zDfwl]
      ·linarith only[n0,nv,parts,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,m17,pcH1766,p78uDfw0,splitCr.1,splitFr,paid80l,p79uDfwBl,revl,zDfwr]
     ·rcases zDfw with zDfwl|zDfwr
      ·linarith only[ee,n0,nv,parts,m11,m13,m14,m15,Int.add_one_le_of_lt eighthPrice,ee69,fu,ss,m16,m17,pcH1766,splitCr.1,splitFr,paid80l,p79uDfwBl,revr,zDfwl]
      ·linarith only[n0,nv,parts,m11,m13,m14,m15,Int.add_one_le_of_lt eighthPrice,ee69,fu,ss,m16,m17,pcH1766,p78uDfw0,splitCr.1,splitFr,paid80l,p79uDfwBl,revr,zDfwr]
    ·linarith only[n0,nv,parts,y0,m11,m13,m14,m15,ru,Int.add_one_le_of_lt eighthPrice,ee69,fu,ss,m16,m17,pcH99,ct_exc338,splitCr.1,splitFr,paid80l,p79uDfwBr]
   ·linarith only[ee,n0,nv,parts,m8,m11,m13,Int.add_one_le_of_lt eighthPrice,ee69,ss,m16,m17,u2,ct_pay258x7,p78uDfw0,splitCr.1,splitCr.2,paid80r]
theorem mJk{t p v z n₀ n₁ a h k e c o r j y u d b Zz E:ℤ}
 (nz:0<=z)
 (qa:2*o+1<=a+h)
 (n0:0<=n₀)
 (nv:0<=v)
 (m8:a<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (m26:524288+4*v<=r+k+3*p)
 (cap249:0<=299639+-1*E+-3*v)
 (eighthPrice:1000000*t+1924341*n₀+961526*n₁-961668*v-592*E-171022*z<273493363308)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (pcH60:0<=3*j+-2*d+-1*a+-1*h)
 (pcH98:0<=-3145728+59*p+-3*o+2*r+-5*j+10*d+-61*v+-16*Zz+-6*z+-16*n₁+5*a+17*k+3*e)
 (pcH102:0<=-1048576+31*p+-1*o+2*r+-4*j+9*d+-8*v+-8*Zz+-5*z+-17*n₁+3*a+8*k+e)
 (pcHbonusX:0<=2*(k-4*v)-2*(1048576+o-e)+Zz-a+d-z+8*p+y+u-r+7)
 (ct_price77Dfx:0<=20*p+-20*v+-4*z+-8*n₁+5*k+4*e+-4*o+-2*r+j+4*y+3*u+-4194283)
 :False:=by
 rcases comp with comp|comp
 ·linarith only[nz,qa,n0,nv,m8,m10,m11,m14,m15,comp,cap249,Int.add_one_le_of_lt eighthPrice,fu,pcH8,pcH18,m17,pcH60,pcH98,pcH102,pcHbonusX,ct_price77Dfx]
 ·linarith only[nz,qa,n0,nv,m8,m11,m14,m15,comp,m26,cap249,Int.add_one_le_of_lt eighthPrice,ee69,fu,pcH8,m17,pcH60,pcH98,pcH102,pcHbonusX,ct_price77Dfx]
theorem mJl{t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E:ℤ}
 (ee:0<=E)
 (qa:2*o+1<=a+h)
 (n0:0<=n₀)
 (nv:0<=v)
 (m8:a<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (cap249:0<=299639+-1*E+-3*v)
 (eighthPrice:1000000*t+1924341*n₀+961526*n₁-961668*v-592*E-171022*z<273493363308)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj2:1000000*t+2157363*n₀+1078506*n₁-1072975*v-131578*z+63*E<280852*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH17:0<=-1*o+j+2*y)
 (pcH18:0<=o+-1*j+-2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (pcH60:0<=3*j+-2*d+-1*a+-1*h)
 (pcH63:0<=-2*y+-1*d+fo)
 (pcH102:0<=-1048576+31*p+-1*o+2*r+-4*j+9*d+-8*v+-8*Zz+-5*z+-17*n₁+3*a+8*k+e)
 (pcH105:0<=-2097152+17*p+-2*o+r+-3*d+-15*v+-1*Zz+-5*z+-8*n₁+2*a+4*k+2*e)
 (pcH106:0<=-1048569+5*p+-1*o+-1*r+2*j+y+u+-4*d+-8*v+-1*Zz+z+2*k+e)
 (ct_ufk:0<=-3145728+17*k+-61*v+-3*o+3*e+-16*Zz+5*a+10*d+-5*j+-6*z+59*p+-16*n₁+2*r)
 (p79uDfy0:0<=-8388608+53*p+-41*v+-13*z+-8*n₁+4*a+13*k+8*e+-8*o+1*r+-8*j+5*d+-1*Zz)
 (bNy:0<=-1048569+13*p-16*v-z+4*k+e-o-2*r+j+y+u+d-4*Zz)
 :False:=by
 rcases comp with comp|comp
 ·linarith only[qa,n0,nv,m8,m10,m11,m14,m15,comp,cap249,Int.add_one_le_of_lt eighthPrice,fu,pcH8,pcH18,m17,pcH60,pcH102,pcH106,ct_ufk,p79uDfy0,bNy]
 ·rcases Bk with Bk|Bk
  ·linarith only[qa,n0,nv,m8,m11,m14,m15,comp,Bk,cap249,Int.add_one_le_of_lt eighthPrice,ee69,fu,pcH8,m17,pcH60,pcH102,pcH106,ct_ufk,p79uDfy0,bNy]
  ·linarith only[ee,n0,nv,m8,m11,m14,m15,comp,Bk,ee69,fu,ss,Int.add_one_le_of_lt obj2,pcH8,pcH17,m17,pcH63,pcH102,pcH105,pcH106,bNy]
theorem mJ1{t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E:ℤ}
 (ee:0<=E)
 (zt:z<=t)
 (qa:2*o+1<=a+h)
 (n0:0<=n₀)
 (nv:0<=v)
 (m6:0<=u)
 (y0:0<=y)
 (m8:a<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (m26:524288+4*v<=r+k+3*p)
 (qat:1000000*t+2231880*n₀+1115773*n₁-1113741*v-115585*z<284139000000)
 (cap249:0<=299639+-1*E+-3*v)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj2:1000000*t+2157363*n₀+1078506*n₁-1072975*v-131578*z+63*E<280852*1000000)
 (obj10:1000000*t+2434298*n₀+1217079*n₁-1122903*v-74742*z+31034*E<297478*1000000)
 (obj11:1000000*t+2137647*n₀+1068663*n₁-1070781*v-129025*z+104*E<280613*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (pcH30:0<=-1787079677+t+66*v+2770*E+3288*z+2770*n₀+2770*n₁\/0<=296004287050+-1000000*t+1153087*v+81240*z+-2438450*n₀+-1219161*n₁)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (jd:z<=j-d+p)
 (pcH60:0<=3*j+-2*d+-1*a+-1*h)
 (pcH63:0<=-2*y+-1*d+fo)
 (u4:0<=13*(k-4*v)-20*Zz+6*a+12*d-4*z+52*p-8*n₁+16*y+8*(u-y+3))
 (pcH113:0<=-2097152+10*p+-2*o+-8*v+-1*z+-1*n₁+a+2*k+2*e)
 (pcH114:0<=-1048573+5*p+-1*o+-1*j+y+u+2*d+-4*v+-1*z+-1*n₁+a+k+e)
 (ct_price77Dgg:0<=26*p+-18*v+7*z+-14*n₁+a+6*k+4*e+-4*o+-10*j+16*d+-4194304)
 (p79uDgg0:0<=-1048576+6*p+-4*v+-1*z+-2*n₁+1*a+1*k+1*e+-1*o+-1*j+1*y+2*d)
 (bNy:0<=-1048573+5*p-6*v+z+2*k+e-o-r+y+u-Zz)
 (m12:2*o+c+3<=2*t)
 (m13:o=j+2*y)
 (n1:0<=n₁)
 (nz:0<=z)
 (pcH41:0<=297477999999+(-1000000)*t+1122903*v+(-31034)*E+74742*z+(-2434298)*n₀+(-1217079)*n₁)
 (pcH64:0<=-1048576+(-2)*j+(-2)*y+2*Zz+e)
 (pl77x249:(0<=-89028+1*E\/0<=-1305294098+1*t+2592*n₀+2592*n₁+(-200)*v+1650*E+3385*z\/0<=293018401297996+(-1000000000)*t+(-2399704450)*n₀+(-1199765389)*n₁+1151716762*v+(-15768989)*E+89533873*z))
 :False:=by
 rcases comp with comp|comp
 ·rcases pcH30 with pcH30|pcH30
  ·linarith only[qa,n0,nv,m6,m8,m10,m11,m15,comp,cap249,ee69,Int.add_one_le_of_lt obj10,pcH8,pcH18,pcH30,jd,pcH60,pcH114]
  ·rcases pl77x249 with row | row | row
   ·linarith only[comp,fu,m10,m11,m13,m14,m15,m26,m8,n0,nv,nz,p79uDgg0,bNy,pcH113,pcH41,pcH60,pcH8,qa,row]
   ·linarith only[cap249,comp,m10,m11,m13,m8,n0,n1,nv,p79uDgg0,pcH30,pcH60,pcH8,qa,row,y0]
   ·linarith only[comp,ee,fu,m10,m11,m13,m14,m15,m26,m8,n0,nv,p79uDgg0,bNy,pcH113,pcH114,pcH60,pcH8,qa,row]
 ·rcases pcH30 with pcH30|pcH30
  ·linarith only[zt,n0,nv,y0,m8,m11,cap249,ee69,Int.add_one_le_of_lt obj10,pcH8,pcH18,pcH30,jd,p79uDgg0]
  ·rcases Bk with Bk|Bk
   ·rcases pl77x249 with row | row | row
    ·linarith only[comp,ct_price77Dgg,ee69,m11,m13,m8,n0,nv,p79uDgg0,pcH113,pcH41,pcH60,pcH8,Bk,qa,row,y0]
    ·linarith only[comp,ct_price77Dgg,m11,m12,m13,m15,m26,m8,n0,p79uDgg0,bNy,pcH113,pcH41,pcH60,pcH64,pcH8,Bk,qa,row,y0]
    ·linarith only[comp,ee,m11,m12,m13,m15,m26,m8,n0,nv,p79uDgg0,bNy,pcH113,pcH60,pcH64,pcH8,Bk,qa,row,y0]
   ·linarith only[ee,n0,y0,m8,m11,m15,comp,Bk,Int.add_one_le_of_lt qat,ee69,ss,Int.add_one_le_of_lt obj2,Int.add_one_le_of_lt obj11,pcH8,pcH18,m17,pcH63,pcH113,p79uDgg0,bNy]
theorem mJ2{t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E:ℤ}
 (ee:0<=E)
 (qa:2*o+1<=a+h)
 (n0:0<=n₀)
 (nv:0<=v)
 (m8:a<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (m26:524288+4*v<=r+k+3*p)
 (eighthPrice:1000000*t+1924341*n₀+961526*n₁-961668*v-592*E-171022*z<273493363308)
 (haRootPrice:1000000*t+2062239*n₀+1030870*n₁-1026443*v+42*E-145541*z<277663951756)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj11:1000000*t+2137647*n₀+1068663*n₁-1070781*v-129025*z+104*E<280613*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH17:0<=-1*o+j+2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (pcH60:0<=3*j+-2*d+-1*a+-1*h)
 (pcH63:0<=-2*y+-1*d+fo)
 (pcH116:0<=111+100*p+4*j+37*y+37*u+42*d+-100*v+-50*Zz+-23*z+23*a+25*k)
 (p79uDgh0:0<=-3669995+64*p+-52*v+11*z+-26*n₁+2*a+15*k+3*e+-3*o+-3*r+7*y+7*u+14*d+-18*Zz+-7*E)
 (p79uDgh1:0<=k+-2*j+-2*r)
 (auxuDghhb:0<=-3145716+11*p-12*v+a+3*k+3*e-3*o+4*y+4*u)
 (zDgh0:0<=5*p-4*v+z-n₁+2*k-2*r-j-2*Zz)
 :False:=by
 rcases comp with compl|compr
 ·linarith only[ee,qa,n0,nv,m8,m10,m11,m14,m15,m26,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,ee69,fu,pcH8,m17,pcH60,pcH116,p79uDgh0,auxuDghhb,compl]
 ·rcases Bk with poll|polr
  ·linarith only[ee,qa,n0,nv,m8,m11,m14,m15,m26,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,ee69,fu,pcH8,m17,pcH60,pcH116,p79uDgh0,auxuDghhb,compr,poll]
  ·linarith only[ee,n0,nv,m8,m11,m15,Int.add_one_le_of_lt haRootPrice,ee69,ss,Int.add_one_le_of_lt obj11,pcH8,pcH17,m17,pcH63,pcH116,p79uDgh0,p79uDgh1,zDgh0,compr,polr]
theorem mJ3{t p v z n₀ n₁ a h k e c o r j y u d b Zz E:ℤ}
 (n0:0<=n₀)
 (nv:0<=v)
 (parts:p=n₀+n₁)
 (m8:a<=t)
 (m9:h+2<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m13:o=j+2*y)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (m26:524288+4*v<=r+k+3*p)
 (eighthPrice:1000000*t+1924341*n₀+961526*n₁-961668*v-592*E-171022*z<273493363308)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (yh:a+h=3*j-2*d)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (pcH118:0<=-1048573+8*p+-1*o+-1*j+y+u+2*d+-7*v+-1*Zz+-2*z+-3*n₁+a+2*k+e)
 (pcH119:0<=-1048567+12*p+-1*o+-2*r+2*j+4*y+3*u+2*d+-3*v+-2*Zz+-5*n₁+-1*a+2*k+e)
 (bNy:0<=-1048573+8*p-8*v-2*z-4*n₁+a+2*k+e-o+y+u-Zz)
 (zDgi1:0<=2*p-4*v+z+k+d-Zz-3*E)
 (zDgi2:0<=3+7*p-8*v-z-4*n₁+a+2*k+y+u+2*d-3*Zz)
 :False:=by
 linarith only[n0,nv,parts,m8,m9,m10,m11,m13,m14,m15,m26,Int.add_one_le_of_lt eighthPrice,ee69,fu,yh,m17,pcH118,pcH119,bNy,zDgi1,zDgi2]
theorem mJ4{t p v z n₀ n₁ a h k e c o r j y d fo Zz E:ℤ}
 (n0:0<=n₀)
 (nv:0<=v)
 (parts:p=n₀+n₁)
 (y0:0<=y)
 (m8:a<=t)
 (m9:h+2<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m13:o=j+2*y)
 (cxL:0<=283268068882+-1000000*t+1059403*v+116374*z+-2170494*n₀+-1085083*n₁)
 (eighthPrice:1000000*t+1924341*n₀+961526*n₁-961668*v-592*E-171022*z<273493363308)
 (haRootPrice:1000000*t+2062239*n₀+1030870*n₁-1026443*v+42*E-145541*z<277663951756)
 (ee69:e<=2*t+c-5)
 (splitC:2*e-2*o-2*t+7-c<=0\/e<=2*o+2*c-2/\e<=2*a+4*r)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj18:1000000*t+2418879*n₀+1209322*n₁-1118652*v-76475*z+30003*E<296536*1000000)
 (yh:a+h=3*j-2*d)
 (m16:fo=d+2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (jd:z<=j-d+p)
 (pcH126:0<=-2097152+10*p+-2*o+-8*v+-1*z+-2*n₁+a+2*k+2*e)
 (pcH918:0<=12*p+-12*v+-6*z+4*a+3*k+2*e+-2*o+-6*j+12*d+-2097152)
 (p79uDgj0:0<=-1048576+6*p+-4*v+-1*z+1*a+1*k+1*e+-1*o+1*j+1*y+-1*Zz+1*E)
 (bNy:0<=-1048576+8*p-8*v+a+2*k+e-o+2*j-3*Zz)
 :False:=by
 rcases splitC with splitCl|splitCr
 ·linarith only[n0,parts,y0,m8,m9,m10,m11,m13,cxL,ee69,Int.add_one_le_of_lt obj18,yh,m17,jd,pcH126,p79uDgj0,bNy,splitCl]
 ·linarith only[n0,nv,parts,y0,m8,m11,m13,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,ee69,ss,Int.add_one_le_of_lt obj18,m16,m17,pcH126,pcH918,bNy,splitCr.1,splitCr.2]
theorem mJm{t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E:ℤ}
 (n0:0<=n₀)
 (parts:p=n₀+n₁)
 (m8:a<=t)
 (m9:h+2<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m13:o=j+2*y)
 (m15:4*u+2*d<=j)
 (ru:4*r<=b)
 (ee69:e<=2*t+c-5)
 (splitC:2*e-2*o-2*t+7-c<=0\/e<=2*o+2*c-2/\e<=2*a+4*r)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj6:1000000*t+2316888*n₀+1158323*n₁-1124016*v-98910*z+129*E<288503*1000000)
 (obj18:1000000*t+2418879*n₀+1209322*n₁-1118652*v-76475*z+30003*E<296536*1000000)
 (yh:a+h=3*j-2*d)
 (m16:fo=d+2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (u4:0<=54*(k-4*v)-2*(1048576+o-e)-12*Zz+18*a+12*d-6*j-10*z+172*p+7*(b+4*r-4194304))
 (pcH132:0<=-12582912+48*p+-4*r+8*j+-8*y+8*u+-16*d+3*b+-48*v+16*k+4*e)
 (p78uDfz0:0<=24*p+-24*v+-8*z+4*a+6*k+4*r+b+8*E+-4194304)
 (p79uDfz0:0<=-23068672+102*p+-88*v+-6*z+8*a+32*k+4*e+-2*o+12*r+-4*y+4*u+-4*d+5*b)
 (bNy:0<=-20971520+96*p-96*v-8*z+8*a+32*k+8*o-4*r+8*j-16*y+16*u+7*b-8*Zz)
 :False:=by
 rcases splitC with splitCl|splitCr
 ·linarith only[n0,parts,m8,m9,m10,m11,m13,m15,ru,fu,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj18,yh,m17,u4,pcH132,p78uDfz0,p79uDfz0,bNy,splitCl]
 ·linarith only[n0,parts,m8,m9,m11,m13,m15,ru,ee69,fu,ss,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj18,yh,m16,m17,u4,pcH132,p78uDfz0,p79uDfz0,bNy,splitCr.1]
theorem mIp{t p v z n₀ n₁ a k e c o r j y u d fo b Zz E:ℤ}
 (ee:0<=E)
 (nz:0<=z)
 (n0:0<=n₀)
 (nv:0<=v)
 (m8:a<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (rev:2*a+4*r<=k\/2*a+4*r<=e)
 (ru:4*r<=b)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj7:1000000*t+2460846*n₀+1230349*n₁-1146553*v-75293*z+144*E<298224*1000000)
 (obj12:1000000*t+2521551*n₀+1260696*n₁-1162101*v-67279*z+146*E<303551*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH17:0<=-1*o+j+2*y)
 (pcH18:0<=o+-1*j+-2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (pcH63:0<=-2*y+-1*d+fo)
 (pcH134:0<=-4194304+28*p+4*r+4*y+4*d+b+-32*v+-4*Zz+-4*z+4*a+8*k)
 (pcH135:0<=-4194304+24*p+4*r+b+-32*v+-4*Zz+4*a+8*k)
 :False:=by
 rcases rev with rev|rev
 ·linarith only[ee,nz,n0,nv,m8,m11,m14,m15,rev,ru,ee69,fu,ss,Int.add_one_le_of_lt obj7,Int.add_one_le_of_lt obj12,pcH8,pcH18,m17,pcH63,pcH134,pcH135]
 ·rcases comp with comp|comp
  ·linarith only[ee,nz,n0,nv,m10,m11,m14,m15,comp,rev,ee69,fu,ss,Int.add_one_le_of_lt obj7,Int.add_one_le_of_lt obj12,pcH8,m17,pcH63,pcH134,pcH135]
  ·linarith only[ee,nz,n0,nv,m11,m14,m15,comp,rev,ee69,fu,ss,Int.add_one_le_of_lt obj7,Int.add_one_le_of_lt obj12,pcH8,pcH17,m17,pcH63,pcH134,pcH135]
theorem mJR{t p v z n₀ n₁ a h k e c o r j y u d b Zz E:ℤ}
 (ee:0<=E)
 (qa:2*o+1<=a+h)
 (n0:0<=n₀)
 (y0:0<=y)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (rev:2*a+4*r<=k\/2*a+4*r<=e)
 (ru:4*r<=b)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (obj7:1000000*t+2460846*n₀+1230349*n₁-1146553*v-75293*z+144*E<298224*1000000)
 (obj9:1000000*t+2478426*n₀+1239127*n₁-1147673*v-72576*z+22780*E<299784*1000000)
 (obj12:1000000*t+2521551*n₀+1260696*n₁-1162101*v-67279*z+146*E<303551*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (pcH61:0<=-3*j+2*d+a+h)
 (u0:0<=6*(k-4*v)+3*a-z+20*p-2*n₁+b+4*r-4194304)
 (u1:0<=12*(k-4*v)-1*(1048576+o-e)-6*Zz+4*a-1*j-1*z+40*p-3*n₁+1*(b+4*r-4194304))
 (pcH141:0<=-18874368+96*p+24*r+12*j+-8*d+3*b+-96*v+-4*z+-16*n₁+8*a+24*k)
 (pcH142:0<=-20971520+92*p+20*r+2*j+5*b+-48*v+6*Zz+-26*n₁+12*a+22*k)
 (pcH636:0<=28*p+-32*v+-4*z+4*a+8*k+4*r+1*b+-4*Zz+-4194304)
 :False:=by
 rcases rev with rev|rev
 ·linarith only[ee,n0,y0,m8,m9,m11,rev,ru,ee69,fu,Int.add_one_le_of_lt obj9,Int.add_one_le_of_lt obj12,pcH8,pcH18,m17,pcH61,u1,pcH141,pcH142,pcH636]
 ·linarith only[ee,qa,n0,y0,m9,m11,m14,m15,rev,ru,ee69,fu,Int.add_one_le_of_lt obj7,Int.add_one_le_of_lt obj9,pcH8,pcH18,m17,pcH61,u0,pcH142,pcH636]
theorem mJS{t p v z n₀ n₁ a h k e c o r j y d fo b Zz E:ℤ}
 (nz:0<=z)
 (n0:0<=n₀)
 (m8:a<=t)
 (m9:h+2<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (rev:2*a+4*r<=k\/2*a+4*r<=e)
 (m29:1048576+o-e+2*Zz+j-2*d<=3*k+10*p-12*v+a-z)
 (ru:4*r<=b)
 (SP9001:0<=-900385874+5031*t+2644*v+4042*E\/0<=-6037201+4042*E\/0<=288913282089961-1000000000*t-2337121664*n₀-1168479172*n₁+1139983169*v+113296026*E+102698115*z)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj10:1000000*t+2434298*n₀+1217079*n₁-1122903*v-74742*z+31034*E<297478*1000000)
 (obj14:1000000*t+2355789*n₀+1177788*n₁-1116839*v-87874*z+139*E<291765*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH17:0<=-1*o+j+2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (pcH61:0<=-3*j+2*d+a+h)
 (pcH63:0<=-2*y+-1*d+fo)
 (u2:0<=6*(k-4*v)+4*a+2*d-4*z+22*p-2*n₁+(b+4*r-4194304))
 (pcH144:0<=-6291456+28*p+-2*o+2*j+-2*d+b+-18*v+-2*z+-4*n₁+2*a+8*k+2*e)
 (pcH1914:0<=-18874368+96*p-96*v-4*z-16*n₁+8*a+24*k+24*r+12*j-8*d+3*b)
 (dz81:0<=d+p)
 :False:=by
 rcases SP9001 with SP9001l|SP9001r
 ·rcases comp with compl|compr
  ·linarith only[n0,m8,m9,m10,m11,ru,fu,Int.add_one_le_of_lt obj10,Int.add_one_le_of_lt obj14,pcH8,pcH61,u2,pcH144,pcH1914,dz81,SP9001l,compl]
  ·rcases rev with revl|revr
   ·linarith only[n0,m8,m9,m11,ru,ee69,fu,Int.add_one_le_of_lt obj10,Int.add_one_le_of_lt obj14,pcH8,pcH61,u2,pcH144,pcH1914,dz81,SP9001l,compr,revl]
   ·linarith only[n0,m8,m9,m10,m11,ee69,fu,Int.add_one_le_of_lt obj10,Int.add_one_le_of_lt obj14,pcH8,pcH61,u2,pcH144,pcH1914,dz81,SP9001l,compr,revr]
 ·rcases SP9001r with SP9001rl|SP9001rr
  ·rcases comp with compl|compr
   ·linarith only[n0,m8,m9,m10,m11,ru,fu,Int.add_one_le_of_lt obj10,Int.add_one_le_of_lt obj14,pcH8,pcH61,u2,pcH144,pcH1914,dz81,SP9001rl,compl]
   ·linarith only[nz,n0,m8,m9,m11,m29,ru,fu,ss,Int.add_one_le_of_lt obj10,Int.add_one_le_of_lt obj14,pcH8,pcH17,m17,pcH61,pcH63,pcH144,pcH1914,dz81,SP9001rl,compr]
  ·rcases comp with compl|compr
   ·linarith only[n0,m8,m9,m10,m11,ru,fu,Int.add_one_le_of_lt obj10,Int.add_one_le_of_lt obj14,pcH8,pcH61,u2,pcH144,pcH1914,dz81,SP9001rr,compl]
   ·linarith only[n0,m8,m9,m11,m29,ru,fu,ss,Int.add_one_le_of_lt obj10,Int.add_one_le_of_lt obj14,pcH8,pcH17,m17,pcH61,pcH63,u2,pcH144,pcH1914,dz81,SP9001rr,compr]
theorem mJT{t p v z n₀ n₁ a h k e c o r j y d fo b Zz E:ℤ}
 (ee:0<=E)
 (n0:0<=n₀)
 (parts:p=n₀+n₁)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m13:o=j+2*y)
 (m29:1048576+o-e+2*Zz+j-2*d<=3*k+10*p-12*v+a-z)
 (ru:4*r<=b)
 (splitC:2*e-2*o-2*t+7-c<=0\/e<=2*o+2*c-2/\e<=2*a+4*r)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj6:1000000*t+2316888*n₀+1158323*n₁-1124016*v-98910*z+129*E<288503*1000000)
 (obj13:1000000*t+2409906*n₀+1204858*n₁-1123419*v-78860*z+147*E<295460*1000000)
 (obj14:1000000*t+2355789*n₀+1177788*n₁-1116839*v-87874*z+139*E<291765*1000000)
 (yh:a+h=3*j-2*d)
 (m16:fo=d+2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (pcH145:0<=-3145728+14*p+o+j+-1*d+b+-9*v+-1*z+-2*n₁+a+4*k)
 (pcH904:0<=96*p+-96*v+-4*z+-16*n₁+8*a+24*k+24*r+12*j+-8*d+3*b+-18874368)
 (auxuDgY:0<=0+p+d)
 :False:=by
 rcases splitC with splitCl|splitCr
 ·linarith only[ee,n0,parts,m8,m9,m11,m13,m29,ru,fu,ss,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,m16,m17,pcH145,pcH904,auxuDgY,splitCl]
 ·linarith only[ee,n0,parts,m8,m9,m11,m13,m29,ru,fu,ss,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,m16,m17,pcH145,pcH904,auxuDgY,splitCr.1]
theorem mJU{t p v z n₀ n₁ a h k e c o r j y u d fo b E Pv642:ℤ}
 (ee:0<=E)
 (qa:2*o+1<=a+h)
 (n0:0<=n₀)
 (nv:0<=v)
 (parts:p=n₀+n₁)
 (y0:0<=y)
 (m8:a<=t)
 (m9:h+2<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (det656:0<=2*o+t+-1*k+-1*h+-4\/0<=2*t+a+-1*k+-1*h+-1*c+-7\/0<=2*o+2*t+-2*k+-1*c+-7)
 (m12:2*o+c+3<=2*t)
 (m13:o=j+2*y)
 (m15:4*u+2*d<=j)
 (rev:2*a+4*r<=k\/2*a+4*r<=e)
 (m26:524288+4*v<=r+k+3*p)
 (den:fo<=d+2*u)
 (ru:4*r<=b)
 (upper249:0<=434716+-1*t)
 (tight249:0<=324779000+-1000*t+-1317*n₀+-1317*n₁+1145*v)
 (ee69:e<=2*t+c-5)
 (splitC:2*e-2*o-2*t+7-c<=0\/e<=2*o+2*c-2/\e<=2*a+4*r)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj6:1000000*t+2316888*n₀+1158323*n₁-1124016*v-98910*z+129*E<288503*1000000)
 (obj7:1000000*t+2460846*n₀+1230349*n₁-1146553*v-75293*z+144*E<298224*1000000)
 (obj13:1000000*t+2409906*n₀+1204858*n₁-1123419*v-78860*z+147*E<295460*1000000)
 (obj14:1000000*t+2355789*n₀+1177788*n₁-1116839*v-87874*z+139*E<291765*1000000)
 (yh:a+h=3*j-2*d)
 (m16:fo=d+2*y)
 (pvBound671:0<=-11+2*t+-1*c+-2*o+-1*Pv642\/0<=-4+4*c+-4*j+-1*Pv642+8*fo\/0<=-8+4*t+-4*a+-1*Pv642\/0<=-8388608+2*e+-4*o+-1*Pv642\/0<=4*r+-4*y+4*u+-1*Pv642)
 (pvTail678:0<=-4194304+16*p+-16*v+4*k+8*j+4*y+-4*d+2*Pv642)
 (pcH146:0<=-2097152+8*p+4*j+b+-8*v+2*k)
 (pcH147:0<=-29360128+142*p+56*j+14*y+-70*d+14*b+-77*v+-42*z+-2*n₁+14*a+28*k)
 (pcH148:0<=-524288+2*p+-1*o+j+-2*v+k)
 (extra76gZ:0<=-2097152+8*p-8*v+2*k+4*j+2*y-2*d+1*b)
 (ct_price77Z:0<=18*p+-20*v+-2*n₁+a+5*k+3*r+j+2*y+b+-3670016)
 :False:=by
 rcases splitC with splitCl|splitCr
 ·rcases rev with revl|revr
  ·rcases pvBound671 with pvBound671l|pvBound671r
   ·linarith only[ee,n0,parts,m8,m9,m11,m13,ru,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pvTail678,pcH146,pcH147,extra76gZ,ct_price77Z,revl,pvBound671l]
   ·rcases pvBound671r with pvBound671rl|pvBound671rr
    ·linarith only[ee,qa,n0,parts,m9,m11,m12,m13,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,m16,pvTail678,pcH147,pcH148,extra76gZ,ct_price77Z,revl,pvBound671rl]
    ·rcases pvBound671rr with pvBound671rrl|pvBound671rrr
     ·rcases det656 with det656l|det656r
      ·linarith only[ee,qa,n0,parts,m9,m11,m13,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pvTail678,pcH147,pcH148,extra76gZ,ct_price77Z,revl,pvBound671rrl,det656l]
      ·rcases det656r with det656rl|det656rr
       ·linarith only[ee,n0,parts,m8,m11,m12,m13,ru,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pvTail678,pcH146,pcH147,extra76gZ,ct_price77Z,pvBound671rrl,det656rl]
       ·linarith only[ee,qa,n0,parts,m9,m11,m13,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pvTail678,pcH147,pcH148,extra76gZ,ct_price77Z,revl,pvBound671rrl,det656rr]
     ·rcases pvBound671rrr with pvBound671rrrl|pvBound671rrrr
      ·linarith only[nv,parts,y0,m8,m9,m10,m11,m13,upper249,tight249,fu,yh,pvTail678,pcH146,splitCl,pvBound671rrrl]
      ·linarith only[ee,n0,parts,m8,m9,m11,m13,m15,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pvTail678,pcH146,pcH147,pcH148,extra76gZ,ct_price77Z,revl,pvBound671rrrr]
  ·rcases pvBound671 with pvBound671l|pvBound671r
   ·linarith only[ee,n0,parts,m8,m9,m11,m13,ee69,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pvTail678,pcH146,pcH147,extra76gZ,ct_price77Z,splitCl,revr,pvBound671l]
   ·rcases pvBound671r with pvBound671rl|pvBound671rr
    ·linarith only[ee,qa,n0,parts,m9,m11,m12,m13,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,m16,pvTail678,pcH147,pcH148,extra76gZ,ct_price77Z,splitCl,revr,pvBound671rl]
    ·rcases pvBound671rr with pvBound671rrl|pvBound671rrr
     ·linarith only[ee,n0,parts,y0,m9,m11,m13,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pvTail678,pcH146,pcH147,pcH148,extra76gZ,ct_price77Z,splitCl,revr,pvBound671rrl]
     ·rcases pvBound671rrr with pvBound671rrrl|pvBound671rrrr
      ·linarith only[nv,parts,y0,m8,m9,m10,m11,m13,upper249,tight249,fu,yh,pvTail678,pcH146,splitCl,pvBound671rrrl]
      ·linarith only[ee,n0,parts,m8,m9,m11,m13,m15,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pvTail678,pcH146,pcH147,pcH148,extra76gZ,ct_price77Z,splitCl,revr,pvBound671rrrr]
 ·rcases rev with revl|revr
  ·rcases pvBound671 with pvBound671l|pvBound671r
   ·linarith only[ee,n0,parts,m8,m9,m11,m13,ru,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pvTail678,pcH146,pcH147,extra76gZ,ct_price77Z,revl,pvBound671l]
   ·rcases pvBound671r with pvBound671rl|pvBound671rr
    ·linarith only[ee,qa,n0,parts,m9,m11,m12,m13,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,m16,pvTail678,pcH147,pcH148,extra76gZ,ct_price77Z,revl,pvBound671rl]
    ·rcases pvBound671rr with pvBound671rrl|pvBound671rrr
     ·rcases det656 with det656l|det656r
      ·linarith only[ee,qa,n0,parts,m9,m11,m13,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pvTail678,pcH147,pcH148,extra76gZ,ct_price77Z,revl,pvBound671rrl,det656l]
      ·rcases det656r with det656rl|det656rr
       ·linarith only[ee,n0,parts,m8,m11,m12,m13,ru,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pvTail678,pcH146,pcH147,extra76gZ,ct_price77Z,pvBound671rrl,det656rl]
       ·linarith only[ee,qa,n0,parts,m9,m12,m13,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pvTail678,pcH147,pcH148,extra76gZ,ct_price77Z,revl,pvBound671rrl,det656rr]
     ·rcases pvBound671rrr with pvBound671rrrl|pvBound671rrrr
      ·linarith only[nv,parts,m8,m9,m11,m13,m26,upper249,tight249,yh,pvTail678,splitCr.1,splitCr.2,revl,pvBound671rrrl]
      ·linarith only[ee,n0,parts,m8,m9,m11,m13,m15,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pvTail678,pcH146,pcH147,pcH148,extra76gZ,ct_price77Z,revl,pvBound671rrrr]
  ·rcases pvBound671 with pvBound671l|pvBound671r
   ·linarith only[ee,n0,parts,m8,m9,m11,m13,ee69,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pvTail678,pcH146,pcH147,extra76gZ,ct_price77Z,splitCr.1,revr,pvBound671l]
   ·rcases pvBound671r with pvBound671rl|pvBound671rr
    ·linarith only[ee,qa,n0,parts,m9,m11,m12,m13,m15,den,fu,ss,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,m16,pvTail678,pcH147,pcH148,extra76gZ,ct_price77Z,pvBound671rl]
    ·rcases pvBound671rr with pvBound671rrl|pvBound671rrr
     ·linarith only[ee,n0,parts,y0,m9,m11,m13,fu,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj7,yh,pvTail678,pcH146,pcH147,pcH148,extra76gZ,ct_price77Z,splitCr.1,revr,pvBound671rrl]
     ·rcases pvBound671rrr with pvBound671rrrl|pvBound671rrrr
      ·linarith only[nv,parts,y0,m8,m9,m11,m13,upper249,tight249,ee69,yh,pvTail678,pcH148,splitCr.1,pvBound671rrrl]
      ·linarith only[ee,n0,parts,m8,m9,m11,m13,m15,ee69,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pvTail678,pcH147,pcH148,extra76gZ,ct_price77Z,splitCr.1,revr,pvBound671rrrr]
theorem mJV{t p v z n₀ n₁ a h k e c o r j y u d fo b Zz E Pv642:ℤ}
 (ee:0<=E)
 (qa:2*o+1<=a+h)
 (n0:0<=n₀)
 (nv:0<=v)
 (parts:p=n₀+n₁)
 (y0:0<=y)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m12:2*o+c+3<=2*t)
 (m13:o=j+2*y)
 (m15:4*u+2*d<=j)
 (rev:2*a+4*r<=k\/2*a+4*r<=e)
 (m26:524288+4*v<=r+k+3*p)
 (den:fo<=d+2*u)
 (upper249:0<=434716+-1*t)
 (tight249:0<=324779000+-1000*t+-1317*n₀+-1317*n₁+1145*v)
 (ee69:e<=2*t+c-5)
 (splitC:2*e-2*o-2*t+7-c<=0\/e<=2*o+2*c-2/\e<=2*a+4*r)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj6:1000000*t+2316888*n₀+1158323*n₁-1124016*v-98910*z+129*E<288503*1000000)
 (obj13:1000000*t+2409906*n₀+1204858*n₁-1123419*v-78860*z+147*E<295460*1000000)
 (obj14:1000000*t+2355789*n₀+1177788*n₁-1116839*v-87874*z+139*E<291765*1000000)
 (obj16:1000000*t+2446384*n₀+1223102*n₁-1143624*v-74742*z+147*E<297683*1000000)
 (yh:a+h=3*j-2*d)
 (m16:fo=d+2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (pcH146:0<=-2097152+8*p+4*j+b+-8*v+2*k)
 (pcH147:0<=-29360128+142*p+56*j+14*y+-70*d+14*b+-77*v+-42*z+-2*n₁+14*a+28*k)
 (pcH150:0<=-7864320+51*p+7*r+j+2*d+2*b+-42*v+-2*z+-15*n₁+3*a+11*k)
 (pcH151:0<=-7340032+74*p+14*r+10*j+-12*y+12*u+-12*d+-55*v+-8*Zz+-12*z+-18*n₁+6*a+14*k)
 (pcH152:0<=-7864320+22*p+15*r+13*j+-13*y+14*u+-12*d+-15*v+4*Zz+2*z+-6*n₁+3*a+5*k)
 (ct_extra76gZ:0<=-2097152+2*k+-8*v+-2*d+4*j+8*p+2*y+b)
 (p79not148:0<=524287+-2*p+o+-1*j+2*v+-1*k)
 (auxuDga:0<=-3145728+16*p-16*v-4*z+2*a+4*k+2*r+2*j-4*d+b)
 (pvBound671:0<=-11+2*t+-1*c+-2*o+-1*Pv642\/0<=-4+4*c+-4*j+-1*Pv642+8*fo\/0<=-8+4*t+-4*a+-1*Pv642\/0<=-8388608+2*e+-4*o+-1*Pv642\/0<=4*r+-4*y+4*u+-1*Pv642)
 (pvTail678:0<=-4194304+16*p+-16*v+4*k+8*j+4*y+-4*d+2*Pv642)
 :False:=by
 rcases splitC with splitCl|splitCr
 ·rcases rev with revl|revr
  ·rcases pvBound671 with pvBound671l|pvBound671r
   ·linarith only[ee,n0,parts,m8,m9,m11,m13,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pcH146,pcH147,ct_extra76gZ,p79not148,auxuDga,pvTail678,revl,pvBound671l]
   ·rcases pvBound671r with pvBound671rl|pvBound671rr
    ·linarith only[ee,qa,n0,parts,m9,m11,m12,m13,m15,den,fu,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj14,m16,pcH146,pcH147,pcH151,pcH152,auxuDga,pvTail678,revl,pvBound671rl]
    ·rcases pvBound671rr with pvBound671rrl|pvBound671rrr
     ·linarith only[ee,qa,n0,parts,m9,m11,m13,m15,fu,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj14,yh,pcH146,pcH147,pcH151,pcH152,ct_extra76gZ,auxuDga,pvTail678,revl,pvBound671rrl]
     ·rcases pvBound671rrr with pvBound671rrrl|pvBound671rrrr
      ·linarith only[nv,parts,y0,m8,m9,m11,m13,upper249,tight249,fu,yh,pcH146,p79not148,pvTail678,splitCl,pvBound671rrrl]
      ·linarith only[ee,n0,parts,m8,m9,m11,m13,m15,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pcH146,pcH147,ct_extra76gZ,p79not148,auxuDga,pvTail678,revl,pvBound671rrrr]
  ·rcases pvBound671 with pvBound671l|pvBound671r
   ·linarith only[ee,n0,parts,m8,m9,m11,m13,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pcH146,pcH147,ct_extra76gZ,p79not148,auxuDga,pvTail678,splitCl,revr,pvBound671l]
   ·rcases pvBound671r with pvBound671rl|pvBound671rr
    ·linarith only[ee,qa,n0,parts,m9,m11,m12,m13,m15,den,fu,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj14,m16,pcH146,pcH147,pcH151,pcH152,auxuDga,pvTail678,splitCl,revr,pvBound671rl]
    ·rcases pvBound671rr with pvBound671rrl|pvBound671rrr
     ·linarith only[ee,qa,n0,parts,m9,m11,m13,m15,fu,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj14,yh,pcH146,pcH147,pcH151,pcH152,ct_extra76gZ,auxuDga,pvTail678,splitCl,revr,pvBound671rrl]
     ·rcases pvBound671rrr with pvBound671rrrl|pvBound671rrrr
      ·linarith only[nv,parts,y0,m8,m9,m11,m13,upper249,tight249,fu,yh,pcH146,p79not148,pvTail678,splitCl,pvBound671rrrl]
      ·linarith only[ee,n0,parts,m8,m9,m11,m12,m13,m15,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pcH146,pcH147,ct_extra76gZ,auxuDga,pvTail678,splitCl,revr,pvBound671rrrr]
 ·rcases rev with revl|revr
  ·rcases pvBound671 with pvBound671l|pvBound671r
   ·linarith only[ee,n0,parts,m8,m9,m11,m13,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pcH146,pcH147,ct_extra76gZ,p79not148,auxuDga,pvTail678,revl,pvBound671l]
   ·rcases pvBound671r with pvBound671rl|pvBound671rr
    ·linarith only[ee,qa,n0,parts,m9,m11,m12,m13,m15,den,fu,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj14,m16,pcH146,pcH147,pcH151,pcH152,auxuDga,pvTail678,revl,pvBound671rl]
    ·rcases pvBound671rr with pvBound671rrl|pvBound671rrr
     ·linarith only[ee,qa,n0,parts,m9,m11,m13,m15,fu,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj14,yh,pcH146,pcH147,pcH151,pcH152,ct_extra76gZ,auxuDga,pvTail678,revl,pvBound671rrl]
     ·rcases pvBound671rrr with pvBound671rrrl|pvBound671rrrr
      ·linarith only[nv,parts,m8,m9,m11,m13,m26,upper249,tight249,yh,pvTail678,splitCr.1,splitCr.2,revl,pvBound671rrrl]
      ·linarith only[ee,n0,parts,m8,m9,m11,m13,m15,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pcH146,pcH147,ct_extra76gZ,p79not148,auxuDga,pvTail678,revl,pvBound671rrrr]
  ·rcases pvBound671 with pvBound671l|pvBound671r
   ·linarith only[ee,n0,parts,m8,m9,m11,m13,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj14,yh,pcH146,pcH147,ct_extra76gZ,p79not148,auxuDga,pvTail678,splitCr.1,revr,pvBound671l]
   ·rcases pvBound671r with pvBound671rl|pvBound671rr
    ·linarith only[ee,n0,parts,m9,m11,m13,m15,fu,ss,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj14,yh,m16,m17,pcH146,pcH147,pcH151,pcH152,auxuDga,pvTail678,splitCr.1,revr,pvBound671rl]
    ·rcases pvBound671rr with pvBound671rrl|pvBound671rrr
     ·linarith only[ee,n0,parts,m9,m11,m13,m15,ee69,fu,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj14,yh,m17,pcH146,pcH147,pcH151,pcH152,auxuDga,pvTail678,splitCr.1,revr,pvBound671rrl]
     ·rcases pvBound671rrr with pvBound671rrrl|pvBound671rrrr
      ·linarith only[nv,parts,m9,m11,m13,m26,upper249,tight249,ee69,yh,pvTail678,splitCr.1,revr,pvBound671rrrl]
      ·linarith only[ee,n0,nv,parts,m8,m9,m11,m13,m15,ee69,fu,Int.add_one_le_of_lt obj13,Int.add_one_le_of_lt obj16,yh,pcH146,pcH150,auxuDga,pvTail678,splitCr.1,revr,pvBound671rrrr]
theorem mJW{t p v z n₀ n₁ a k e c o r j y u d fo b Zz E:ℤ}
 (ee:0<=E)
 (n0:0<=n₀)
 (m8:a<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj6:1000000*t+2316888*n₀+1158323*n₁-1124016*v-98910*z+129*E<288503*1000000)
 (obj7:1000000*t+2460846*n₀+1230349*n₁-1146553*v-75293*z+144*E<298224*1000000)
 (obj13:1000000*t+2409906*n₀+1204858*n₁-1123419*v-78860*z+147*E<295460*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH17:0<=-1*o+j+2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (pcH63:0<=-2*y+-1*d+fo)
 (u1:0<=k-4*v-2*Zz+a+2*d-z+6*p-2*n₁+4*y+2*(u-y))
 (pcH156:0<=-3145728+13*p+-3*o+-2*r+-12*v+-1*a+4*k+3*e)
 (pcH157:0<=-3145727+13*p+-3*o+2*r+-12*v+a+3*k+3*e)
 :False:=by
 rcases comp with comp|comp
 ·linarith only[ee,n0,m8,m10,m11,m14,m15,comp,ee69,fu,ss,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj7,Int.add_one_le_of_lt obj13,pcH8,m17,pcH63,u1,pcH156,pcH157]
 ·rcases Bk with Bk|Bk
  ·linarith only[ee,n0,m8,m11,m14,m15,comp,Bk,ee69,fu,ss,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj7,Int.add_one_le_of_lt obj13,pcH8,m17,pcH63,u1,pcH156,pcH157]
  ·linarith only[ee,n0,m8,m11,m15,comp,Bk,ee69,ss,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj7,Int.add_one_le_of_lt obj13,pcH8,pcH17,m17,pcH63,u1,pcH156]
theorem mJX{t p v z n₀ n₁ a k e c o r j y u d fo b Zz E:ℤ}
 (ee:0<=E)
 (n0:0<=n₀)
 (m8:a<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj6:1000000*t+2316888*n₀+1158323*n₁-1124016*v-98910*z+129*E<288503*1000000)
 (obj7:1000000*t+2460846*n₀+1230349*n₁-1146553*v-75293*z+144*E<298224*1000000)
 (obj13:1000000*t+2409906*n₀+1204858*n₁-1123419*v-78860*z+147*E<295460*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH17:0<=-1*o+j+2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (pcH63:0<=-2*y+-1*d+fo)
 (u1:0<=k-4*v-2*Zz+a+2*d-z+6*p-2*n₁+4*y+2*(u-y))
 (pcH156:0<=-3145728+13*p+-3*o+-2*r+-12*v+-1*a+4*k+3*e)
 (pcH157:0<=-3145727+13*p+-3*o+2*r+-12*v+a+3*k+3*e)
 :False:=by
 rcases comp with comp|comp
 ·linarith only[ee,n0,m8,m10,m11,m14,m15,comp,ee69,fu,ss,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj7,Int.add_one_le_of_lt obj13,pcH8,m17,pcH63,u1,pcH156,pcH157]
 ·rcases Bk with Bk|Bk
  ·linarith only[ee,n0,m8,m11,m14,m15,comp,Bk,ee69,fu,ss,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj7,Int.add_one_le_of_lt obj13,pcH8,m17,pcH63,u1,pcH156,pcH157]
  ·linarith only[ee,n0,m8,m11,m15,comp,Bk,ee69,ss,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj7,Int.add_one_le_of_lt obj13,pcH8,pcH17,m17,pcH63,u1,pcH156]
theorem mJY{t p v z n₀ n₁ a h k e c o j y u d b Zz E:ℤ}
 (ee:0<=E)
 (nz:0<=z)
 (n0:0<=n₀)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (haRootPrice:1000000*t+2062239*n₀+1030870*n₁-1026443*v+42*E-145541*z<277663951756)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (obj2:1000000*t+2157363*n₀+1078506*n₁-1072975*v-131578*z+63*E<280852*1000000)
 (obj14:1000000*t+2355789*n₀+1177788*n₁-1116839*v-87874*z+139*E<291765*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (pcH61:0<=-3*j+2*d+a+h)
 (u1:0<=k-4*v-2*Zz+a+2*d-z+6*p-2*n₁+4*y+2*(u-y))
 (pcH158:0<=-3145728+13*p+-1*o+-2*y+2*u+-12*v+-1*a+4*k+2*e)
 :False:=by
 linarith only[ee,nz,n0,m8,m9,m11,m14,m15,Int.add_one_le_of_lt haRootPrice,ee69,fu,Int.add_one_le_of_lt obj2,Int.add_one_le_of_lt obj14,pcH8,pcH18,pcH61,u1,pcH158]
theorem mJZ{t p v z n₀ n₁ a h k e c o j y u d b Zz E:ℤ}
 (ee:0<=E)
 (nz:0<=z)
 (n0:0<=n₀)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (haRootPrice:1000000*t+2062239*n₀+1030870*n₁-1026443*v+42*E-145541*z<277663951756)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (obj2:1000000*t+2157363*n₀+1078506*n₁-1072975*v-131578*z+63*E<280852*1000000)
 (obj14:1000000*t+2355789*n₀+1177788*n₁-1116839*v-87874*z+139*E<291765*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (pcH61:0<=-3*j+2*d+a+h)
 (u1:0<=k-4*v-2*Zz+a+2*d-z+6*p-2*n₁+4*y+2*(u-y))
 (pcH158:0<=-3145728+13*p+-1*o+-2*y+2*u+-12*v+-1*a+4*k+2*e)
 :False:=by
 linarith only[ee,nz,n0,m8,m9,m11,m14,m15,Int.add_one_le_of_lt haRootPrice,ee69,fu,Int.add_one_le_of_lt obj2,Int.add_one_le_of_lt obj14,pcH8,pcH18,pcH61,u1,pcH158]
theorem mJ0{t p v z n₀ n₁ a h k e c o r j y u d b Zz E:ℤ}
 (qa:2*o+1<=a+h)
 (n0:0<=n₀)
 (n1:0<=n₁)
 (nv:0<=v)
 (m8:a<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (m26:524288+4*v<=r+k+3*p)
 (eighthPrice:1000000*t+1924341*n₀+961526*n₁-961668*v-592*E-171022*z<273493363308)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (obj18:1000000*t+2418879*n₀+1209322*n₁-1118652*v-76475*z+30003*E<296536*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (pcH60:0<=3*j+-2*d+-1*a+-1*h)
 (u1:0<=k-4*v-2*Zz+a+2*d-z+6*p-2*n₁+4*y+2*(u-y))
 (pcH159:0<=-1048576+23*p+-1*o+-2*r+3*j+4*y+4*u+2*d+-10*v+-4*Zz+-2*z+-15*n₁+3*k+e)
 :False:=by
 linarith only[qa,n0,n1,nv,m8,m10,m11,m14,m15,m26,Int.add_one_le_of_lt eighthPrice,ee69,fu,Int.add_one_le_of_lt obj18,pcH8,pcH18,m17,pcH60,u1,pcH159]
theorem mIt{t p v z n₀ n₁ a k e c o r j y d fo Zz E:ℤ}
 (ee:0<=E)
 (nz:0<=z)
 (zt:z<=t)
 (za:z<=a)
 (n0:0<=n₀)
 (nv:0<=v)
 (y0:0<=y)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (m26:524288+4*v<=r+k+3*p)
 (tight249:0<=324779000+-1000*t+-1317*n₀+-1317*n₁+1145*v)
 (ee69:e<=2*t+c-5)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj6:1000000*t+2316888*n₀+1158323*n₁-1124016*v-98910*z+129*E<288503*1000000)
 (obj12:1000000*t+2521551*n₀+1260696*n₁-1162101*v-67279*z+146*E<303551*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m17:2*(524288+j+y)-e<=2*Zz)
 (pcH63:0<=-2*y+-1*d+fo)
 (u0:0<=k-4*v-(1048576+o-e)+d+5*p-n₁+y+0)
 (extra76f4:0<=-1048576+5*p-4*v-1*n₁+1*k+1*e-1*o)
 (zDf40:0<=5*p-3*v-3*z+a+k+d-Zz)
 :False:=by
 rcases comp with compl|compr
 ·linarith only[ee,nz,zt,nv,m10,m11,tight249,Int.add_one_le_of_lt obj12,pcH8,extra76f4,compl]
 ·rcases Bk with poll|polr
  ·linarith only[ee,nz,zt,nv,m11,tight249,ee69,Int.add_one_le_of_lt obj12,pcH8,extra76f4,compr,poll]
  ·linarith only[ee,za,n0,nv,y0,m11,m26,ee69,ss,Int.add_one_le_of_lt obj6,pcH8,pcH18,m17,pcH63,u0,extra76f4,zDf40,compr,polr]
theorem mIu{t p v z n₀ n₁ a h k c o r j y u d P b E:ℤ}
 (ee:0<=E)
 (za:z<=a)
 (n0:0<=n₀)
 (nv:0<=v)
 (m6:0<=u)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m15:4*u+2*d<=j)
 (ru:4*r<=b)
 (tight249:0<=324779000+-1000*t+-1317*n₀+-1317*n₁+1145*v)
 (fu:b-t+a-4*c+4<=0)
 (obj7:1000000*t+2460846*n₀+1230349*n₁-1146553*v-75293*z+144*E<298224*1000000)
 (obj12:1000000*t+2521551*n₀+1260696*n₁-1162101*v-67279*z+146*E<303551*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH172:0<=-4194304+16*p+4*r+4*d+4*P+b+-16*v+4*k)
 :False:=by
 linarith only[ee,za,n0,nv,m6,m9,m11,m15,ru,tight249,fu,Int.add_one_le_of_lt obj7,Int.add_one_le_of_lt obj12,pcH8,pcH18,m27,bb,pcH172]
theorem mIv{t p v z n₀ n₁ a h k c o r j y u d P fo b Zz E:ℤ}
 (nz:0<=z)
 (n0:0<=n₀)
 (nv:0<=v)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (m26:524288+4*v<=r+k+3*p)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj2:1000000*t+2157363*n₀+1078506*n₁-1072975*v-131578*z+63*E<280852*1000000)
 (obj18:1000000*t+2418879*n₀+1209322*n₁-1118652*v-76475*z+30003*E<296536*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (df:d<=fo)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (p78uDf60:0<=66*p+-38*v+-5*z+-20*n₁+5*a+11*k+10*r+8*j+16*P+3*b+-2*Zz+6*E+-12582912)
 (bNy:0<=-4194304+40*p-32*v-4*z-8*n₁+4*a+8*k+4*r+8*d+8*P+b-8*Zz)
 :False:=by
 linarith only[nz,n0,nv,m8,m9,m11,m14,m15,m26,fu,ss,Int.add_one_le_of_lt obj2,Int.add_one_le_of_lt obj18,pcH8,pcH18,m27,df,bb,p78uDf60,bNy]
theorem mIw{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (nz:0<=z)
 (n0:0<=n₀)
 (m8:a<=t)
 (m9:h+2<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (m26:524288+4*v<=r+k+3*p)
 (den:fo<=d+2*u)
 (cxL:0<=283268068882+-1000000*t+1059403*v+116374*z+-2170494*n₀+-1085083*n₁)
 (uADBB:0<=281506349797+-1000000*t+1080019*v+124132*z+-2149203*n₀+-1074423*n₁)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj2:1000000*t+2157363*n₀+1078506*n₁-1072975*v-131578*z+63*E<280852*1000000)
 (obj3:1000000*t+2244772*n₀+1122289*n₁-1101832*v-109671*z+128*E<285150*1000000)
 (obj11:1000000*t+2137647*n₀+1068663*n₁-1070781*v-129025*z+104*E<280613*1000000)
 (obj14:1000000*t+2355789*n₀+1177788*n₁-1116839*v-87874*z+139*E<291765*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (m30:0<=6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P)
 (p7b:0<=4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P)
 (bNy:0<=-2097152+8*p-2*z-4*n₁+2*a+2*e-2*o-2*j+10*u+d+2*P+5*fo)
 :False:=by
 rcases comp with comp|comp
 ·linarith only[ee,nz,n0,m8,m9,m10,m11,m14,m15,comp,den,fu,Int.add_one_le_of_lt obj2,Int.add_one_le_of_lt obj14,pcH8,m27,m30,p7b,bNy]
 ·linarith only[ee,n0,m8,m9,m11,m14,m15,comp,m26,den,cxL,uADBB,ee69,fu,ss,Int.add_one_le_of_lt obj3,Int.add_one_le_of_lt obj11,pcH8,pcH18,m27,m30,bNy]
theorem mIx{t p v z n₀ n₁ a h k e c o r j y u d P b Zz:ℤ}
 (zt:z<=t)
 (n0:0<=n₀)
 (n1:0<=n₁)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (m26:524288+4*v<=r+k+3*p)
 (fu:b-t+a-4*c+4<=0)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (extra76f8:0<=-2097152+12*p-10*v+3*k+1*e-1*o+1*j+1*d+3*P-2*Zz)
 (p79nqAll:0<=0+4*p+-4*v+-1*z+1*a+1*k+1*d+1*P+-2*Zz)
 (zDf80:0<=-25165824+212*p-144*v-8*z-36*n₁+8*a+40*k+20*e-20*o-24*r+8*j+28*d+44*P+b-44*Zz)
 (g_new6800004:10000000000*t+22717846530*n₀+11357723139*n₁-10918747538*v-997281687*z<2876833306775149)
 (g_new6800011:10000000000*t+22930607267*n₀+11464163865*n₁-10950274254*v-957321446*z<2889203149960363)
 (g_new6800012:10000000000*t+22924173411*n₀+11460943321*n₁-11639164033*v-958561619*z<2888807475053811)
 (c_ufk:0<=-8388608+70*p-51*v-8*z-13*n₁+8*a+21*k+8*e-8*o-12*r+5*j+10*P-22*Zz)
 :False:=by
 rcases comp with compl|compr
 ·linarith only[n0,m8,m9,m11,m14,m15,m26,fu,pcH8,m27,extra76f8,p79nqAll,zDf80,Int.add_one_le_of_lt g_new6800004,Int.add_one_le_of_lt g_new6800011,Int.add_one_le_of_lt g_new6800012,c_ufk,compl]
 ·rcases Bk with poll|polr
  ·linarith only[zt,n0,n1,m8,m9,m11,m14,m15,m26,fu,pcH8,m27,p79nqAll,zDf80,Int.add_one_le_of_lt g_new6800011,Int.add_one_le_of_lt g_new6800012,c_ufk,compr,poll]
  ·linarith only[zt,n0,n1,m8,m9,m11,m14,m15,m26,fu,pcH8,pcH18,m27,bb,p79nqAll,zDf80,Int.add_one_le_of_lt g_new6800011,c_ufk,compr,polr]
theorem mIy{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz:ℤ}
 (zt:z<=t)
 (n0:0<=n₀)
 (n1:0<=n₁)
 (y0:0<=y)
 (m8:a<=t)
 (m9:h+2<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (m26:524288+4*v<=r+k+3*p)
 (den:fo<=d+2*u)
 (pcH212:0<=291073285075+-1000000*t+1087569*v+89769*z+-2308008*n₀+-1153875*n₁)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (m30:0<=6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P)
 (p7b:0<=4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P)
 (extra76f9:0<=-5767168+12*p-4*v-2*z+2*a+1*k+4*e-4*o+2*r-2*j+24*u-1*d+6*P+12*fo)
 :False:=by
 rcases comp with comp|comp
 ·linarith only[zt,n0,n1,y0,m8,m9,m10,m11,m14,m15,comp,den,pcH212,ee69,fu,ss,pcH8,pcH18,m27,m30,p7b,extra76f9]
 ·linarith only[zt,n0,n1,y0,m8,m9,m11,m14,m15,comp,m26,den,pcH212,ee69,fu,ss,pcH8,pcH18,m27,m30,p7b,extra76f9]
theorem mJv{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (zt:z<=t)
 (za:z<=a)
 (n0:0<=n₀)
 (n1:0<=n₁)
 (nv:0<=v)
 (parts:p=n₀+n₁)
 (m6:0<=u)
 (y0:0<=y)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m13:o=j+2*y)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (rv644:0<=-1*c\/0<=t+-1*o+-2*c+-2\/0<=e+-2*o+-2*c+2)
 (m26:524288+4*v<=r+k+3*p)
 (a4:1000000*t+2294668*n₀+1147192*n₁-1103801*v-96674*z<288648000000)
 (cxL:0<=283268068882+-1000000*t+1059403*v+116374*z+-2170494*n₀+-1085083*n₁)
 (nqFourPrice:1000000*t+2282276*n₀+1140995*n₁-1098913*v-99221*z+95*E<287865304889)
 (haRootPrice:1000000*t+2062239*n₀+1030870*n₁-1026443*v+42*E-145541*z<277663951756)
 (ee69:e<=2*t+c-5)
 (splitC:2*e-2*o-2*t+7-c<=0\/e<=2*o+2*c-2/\e<=2*a+4*r)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj19:1000000*t+2336795*n₀+1168273*n₁-1114047*v-90374*z+119*E<290797*1000000)
 (pcH85:0<=-4+t+o+-1*e\/0<=-2+2*c+2*o+-1*e)
 (m27:2*P+j+1<=a+h)
 (df:d<=fo)
 (m30:0<=6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P)
 (poles:2097152-b-2*(fo-d)<=4*Zz\/524288-r-u<=Zz)
 (p7b:0<=4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH181:0<=-5242880+53*p+-5*o+-8*r+3*j+7*d+13*P+-54*v+-21*Zz+-7*z+7*a+15*k+5*e)
 (extra76f8:0<=-2097152+12*p-10*v+3*k+1*e-1*o+1*j+1*d+3*P-2*Zz)
 (p79nqAll:0<=0+4*p+-4*v+-1*z+1*a+1*k+1*d+1*P+-2*Zz)
 (zDgA:0<=-2097152+4*p+2*e-2*o-2*j+6*u+5*d+4*P+3*fo\/0<=-3145728+19*p-21*v-z+a+h+6*k+3*e-3*o-4*r-j+d-4*Zz\/0<=-1048576+p-h+e-o+j+d+3*P\/0<=22*p-12*v-4*n₁+a+h+4*k-2*r+4*y+6*d-8*Zz)
 (dz81:0<=d+p)
 :False:=by
 rcases splitC with splitCl|splitCr
 ·rcases rv644 with rv644l|rv644r
  ·linarith only[ee,n0,parts,m8,m9,m11,m14,m15,m26,cxL,Int.add_one_le_of_lt nqFourPrice,fu,m27,p7b,pcH181,extra76f8,p79nqAll,splitCl,rv644l]
  ·rcases rv644r with rv644rl|rv644rr
   ·rcases poles with polesl|polesr
    ·rcases pcH85 with pcH85l|pcH85r
     ·linarith only[ee,n0,parts,m8,m9,m11,m13,m14,m15,m26,Int.add_one_le_of_lt a4,Int.add_one_le_of_lt nqFourPrice,fu,ss,m27,p7b,pcH181,extra76f8,p79nqAll,polesl,pcH85l]
     ·linarith only[ee,n0,parts,m8,m9,m11,m13,m14,m15,m26,Int.add_one_le_of_lt a4,Int.add_one_le_of_lt nqFourPrice,fu,ss,m27,p7b,pcH181,extra76f8,p79nqAll,rv644rl,polesl,pcH85r]
    ·linarith only[ee,n0,n1,parts,m8,m9,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt haRootPrice,fu,m27,m30,p7b,bb,pcH181,splitCl,polesr]
   ·rcases poles with polesl|polesr
    ·rcases zDgA with zDgAl|zDgAr
     ·linarith only[n0,n1,parts,m6,m8,m9,m11,m13,m14,m15,m26,cxL,fu,ss,m27,df,pcH181,p79nqAll,splitCl,zDgAl]
     ·rcases zDgAr with zDgArl|zDgArr
      ·linarith only[ee,n0,nv,parts,m8,m9,m11,m14,m15,m26,Int.add_one_le_of_lt a4,fu,Int.add_one_le_of_lt obj19,m27,extra76f8,p79nqAll,dz81,splitCl,zDgArl]
      ·rcases zDgArr with zDgArrl|zDgArrr
       ·linarith only[n0,n1,parts,m8,m9,m11,m13,m14,m15,m26,cxL,fu,ss,m27,df,pcH181,p79nqAll,splitCl,polesl,zDgArrl]
       ·linarith only[ee,zt,n0,parts,m6,y0,m8,m9,m11,m13,m14,m15,m26,fu,Int.add_one_le_of_lt obj19,m27,pcH181,extra76f8,p79nqAll,splitCl,rv644rr,zDgArrr]
    ·linarith only[ee,n0,n1,parts,m8,m9,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt haRootPrice,fu,m27,m30,p7b,bb,pcH181,splitCl,polesr]
 ·rcases poles with polesl|polesr
  ·rcases zDgA with zDgAl|zDgAr
   ·linarith only[n0,n1,parts,m8,m9,m11,m13,m14,m15,m26,cxL,fu,ss,m27,df,pcH181,p79nqAll,splitCr.1,splitCr.2,polesl,zDgAl]
   ·rcases zDgAr with zDgArl|zDgArr
    ·linarith only[zt,n0,n1,nv,parts,m8,m9,m11,m13,m26,Int.add_one_le_of_lt a4,fu,ss,bb,extra76f8,dz81,splitCr.1,splitCr.2,polesl,zDgArl]
    ·rcases zDgArr with zDgArrl|zDgArrr
     ·linarith only[n0,n1,parts,m8,m9,m11,m13,m26,cxL,fu,ss,m27,df,bb,pcH181,p79nqAll,splitCr.1,splitCr.2,polesl,zDgArrl]
     ·linarith only[zt,za,n0,n1,parts,y0,m9,m11,m13,m26,Int.add_one_le_of_lt a4,fu,ss,m27,df,bb,pcH181,extra76f8,splitCr.2,polesl,zDgArrr]
  ·linarith only[ee,n0,n1,parts,m8,m9,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt haRootPrice,ee69,fu,m27,m30,p7b,bb,pcH181,splitCr.1,polesr]
theorem mJw{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (n0:0<=n₀)
 (y0:0<=y)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m12:2*o+c+3<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (m26:524288+4*v<=r+k+3*p)
 (cxL:0<=283268068882+-1000000*t+1059403*v+116374*z+-2170494*n₀+-1085083*n₁)
 (haRootPrice:1000000*t+2062239*n₀+1030870*n₁-1026443*v+42*E-145541*z<277663951756)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (m30:0<=6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P)
 (p7b:0<=4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH178:0<=-5242880+49*p+-5*o+-8*r+3*j+6*d+12*P+-50*v+-19*Zz+-7*z+7*a+14*k+5*e)
 (pcH615:0<=46*p+-18*z+-2*n₁+18*a+2*r+38*u+37*d+48*P+19*fo+-42*Zz)
 :False:=by
 linarith only[ee,n0,y0,m8,m9,m11,m12,m14,m15,m26,cxL,Int.add_one_le_of_lt haRootPrice,ee69,fu,ss,pcH8,pcH18,m27,m30,p7b,bb,pcH178,pcH615]
theorem mJx{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (zt:z<=t)
 (n0:0<=n₀)
 (n1:0<=n₁)
 (nv:0<=v)
 (parts:p=n₀+n₁)
 (m6:0<=u)
 (y0:0<=y)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m13:o=j+2*y)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (rv644:0<=-1*c\/0<=t+-1*o+-2*c+-2\/0<=e+-2*o+-2*c+2)
 (m26:524288+4*v<=r+k+3*p)
 (den:fo<=d+2*u)
 (a4:1000000*t+2294668*n₀+1147192*n₁-1103801*v-96674*z<288648000000)
 (cxL:0<=283268068882+-1000000*t+1059403*v+116374*z+-2170494*n₀+-1085083*n₁)
 (nqFourPrice:1000000*t+2282276*n₀+1140995*n₁-1098913*v-99221*z+95*E<287865304889)
 (ee69:e<=2*t+c-5)
 (splitC:2*e-2*o-2*t+7-c<=0\/e<=2*o+2*c-2/\e<=2*a+4*r)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj3:1000000*t+2244772*n₀+1122289*n₁-1101832*v-109671*z+128*E<285150*1000000)
 (obj19:1000000*t+2336795*n₀+1168273*n₁-1114047*v-90374*z+119*E<290797*1000000)
 (pcH85:0<=-4+t+o+-1*e\/0<=-2+2*c+2*o+-1*e)
 (m27:2*P+j+1<=a+h)
 (m30:0<=6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P)
 (poles:2097152-b-2*(fo-d)<=4*Zz\/524288-r-u<=Zz)
 (p7b:0<=4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH183:0<=-30408704+351*p+-25*o+-19*j+49*d+11*P+b+-416*v+-89*Zz+-25*z+-32*n₁+25*a+104*k+25*e)
 (pcH185:0<=-8388608+70*p+-8*o+-12*r+5*j+10*P+-51*v+-22*Zz+-8*z+-13*n₁+8*a+21*k+8*e)
 (pcH186:0<=-3145728+34*p+-3*o+-3*r+j+2*d+4*P+-39*v+-11*Zz+-5*z+-10*n₁+5*a+10*k+3*e)
 (p79uDgC0:0<=-2097152+12*p+-10*v+3*k+1*e+-1*o+1*j+1*d+3*P+-2*Zz)
 (p79nqAll:0<=0+4*p+-4*v+-1*z+1*a+1*k+1*d+1*P+-2*Zz)
 (zDgC:(0<=-8388608+26*p-32*v+8*k+8*e-8*o-6*r-2*j+6*u+d+3*fo+2*Zz/\0<=-2097152+18*p-16*v-2*z+2*a+4*k+2*e-2*o-2*j+2*u+3*d+fo-2*Zz)\/0<=-6291456+30*p-32*v+8*k+6*e-6*o-6*r+2*u+3*d+4*P+fo-4*Zz\/0<=-4194304+40*p-48*v-4*z+4*a+12*k+4*r+8*d+b-8*Zz)
 :False:=by
 rcases splitC with splitCl|splitCr
 ·rcases pcH85 with pcH85l|pcH85r
  ·linarith only[zt,n0,n1,parts,m8,m9,m11,m14,m15,m26,Int.add_one_le_of_lt a4,fu,m27,pcH183,pcH186,p79uDgC0,p79nqAll,pcH85l]
  ·rcases poles with polesl|polesr
   ·rcases zDgC with zDgCl|zDgCr
    ·linarith only[ee,n0,nv,parts,m8,m9,m11,m14,m15,m26,den,Int.add_one_le_of_lt a4,fu,Int.add_one_le_of_lt obj19,m27,p79uDgC0,p79nqAll,splitCl,zDgCl.1,zDgCl.2]
    ·rcases zDgCr with zDgCrl|zDgCrr
     ·linarith only[ee,n0,nv,parts,m8,m9,m11,m14,m15,m26,den,Int.add_one_le_of_lt a4,fu,Int.add_one_le_of_lt obj19,m27,p79uDgC0,p79nqAll,splitCl,zDgCrl]
     ·rcases rv644 with rv644l|rv644r
      ·linarith only[ee,n0,parts,m8,m9,m11,m14,m15,m26,cxL,fu,Int.add_one_le_of_lt obj3,m27,pcH183,pcH186,p79uDgC0,p79nqAll,splitCl,rv644l]
      ·rcases rv644r with rv644rl|rv644rr
       ·linarith only[ee,n0,n1,parts,y0,m8,m9,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt nqFourPrice,fu,ss,m27,pcH186,p79uDgC0,p79nqAll,pcH85r,polesl,zDgCrr,rv644rl]
       ·linarith only[ee,n0,n1,parts,m6,y0,m8,m9,m11,m13,m14,m15,Int.add_one_le_of_lt nqFourPrice,fu,m27,pcH185,pcH186,p79uDgC0,p79nqAll,splitCl,zDgCrr,rv644rr]
   ·linarith only[n0,parts,m8,m9,m11,m13,m14,m15,cxL,fu,m27,m30,p7b,bb,pcH186,p79uDgC0,p79nqAll,splitCl,polesr]
 ·rcases poles with polesl|polesr
  ·rcases zDgC with zDgCl|zDgCr
   ·linarith only[n0,nv,parts,m8,m9,m11,m13,m15,Int.add_one_le_of_lt a4,fu,ss,m27,m30,bb,p79uDgC0,p79nqAll,splitCr.1,splitCr.2,polesl,zDgCl.1,zDgCl.2]
   ·rcases zDgCr with zDgCrl|zDgCrr
    ·linarith only[zt,n0,n1,nv,parts,m8,m9,m11,m13,m15,m26,Int.add_one_le_of_lt a4,fu,ss,m27,bb,splitCr.1,splitCr.2,polesl,zDgCrl]
    ·linarith only[ee,n0,n1,parts,y0,m8,m9,m11,m13,Int.add_one_le_of_lt nqFourPrice,fu,ss,m27,bb,pcH185,pcH186,p79uDgC0,p79nqAll,splitCr.1,splitCr.2,polesl,zDgCrr]
  ·linarith only[n0,parts,m8,m9,m11,m13,m14,m15,cxL,ee69,fu,m27,m30,p7b,bb,pcH186,p79uDgC0,p79nqAll,splitCr.1,polesr]
theorem mJy{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (n0:0<=n₀)
 (m8:a<=t)
 (m9:h+2<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (m26:524288+4*v<=r+k+3*p)
 (den:fo<=d+2*u)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj2:1000000*t+2157363*n₀+1078506*n₁-1072975*v-131578*z+63*E<280852*1000000)
 (obj5:1000000*t+2284487*n₀+1142110*n₁-1125920*v-108072*z+117*E<286390*1000000)
 (obj8:1000000*t+2276421*n₀+1138094*n₁-1113172*v-105408*z+125*E<286466*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (m30:0<=6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH183:0<=-30408704+351*p+-25*o+-19*j+49*d+11*P+b+-416*v+-89*Zz+-25*z+-32*n₁+25*a+104*k+25*e)
 (pcH184:0<=-2097152+4*p+-2*o+6*u+d+4*P+3*fo+-2*z+2*a+2*e)
 (ct_price77DgD:0<=8*p+-1*z+a+2*e+-2*o+-2*j+10*u+2*d+3*P+5*fo+-2097152)
 :False:=by
 rcases comp with comp|comp
 ·linarith only[ee,n0,m8,m9,m10,m11,m14,m15,comp,den,fu,Int.add_one_le_of_lt obj2,Int.add_one_le_of_lt obj5,pcH8,m27,m30,pcH183,pcH184,ct_price77DgD]
 ·rcases Bk with Bk|Bk
  ·linarith only[ee,n0,m8,m9,m11,m14,m15,comp,Bk,m26,den,fu,ss,Int.add_one_le_of_lt obj5,Int.add_one_le_of_lt obj8,pcH8,pcH18,m27,m30,pcH183,pcH184,ct_price77DgD]
  ·linarith only[ee,n0,m8,m11,m14,m15,comp,Bk,m26,ee69,fu,ss,Int.add_one_le_of_lt obj2,Int.add_one_le_of_lt obj8,pcH8,pcH18,m30,bb,pcH183,pcH184,ct_price77DgD]
theorem mJz{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (n0:0<=n₀)
 (n1:0<=n₁)
 (nv:0<=v)
 (y0:0<=y)
 (m8:a<=t)
 (m9:h+2<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (m26:524288+4*v<=r+k+3*p)
 (den:fo<=d+2*u)
 (cxL:0<=283268068882+-1000000*t+1059403*v+116374*z+-2170494*n₀+-1085083*n₁)
 (uADBB:0<=281506349797+-1000000*t+1080019*v+124132*z+-2149203*n₀+-1074423*n₁)
 (cap249:0<=299639+-1*E+-3*v)
 (pcH182:0<=-1241436141+t+530*v+1576*E+2510*z+2238*n₀+2238*n₁\/0<=290366629674787+-1000000000*t+1097861693*v+-19751674*E+91522917*z+-2312719386*n₀+-1156215107*n₁)
 (nqFourPrice:1000000*t+2282276*n₀+1140995*n₁-1098913*v-99221*z+95*E<287865304889)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj3:1000000*t+2244772*n₀+1122289*n₁-1101832*v-109671*z+128*E<285150*1000000)
 (obj18:1000000*t+2418879*n₀+1209322*n₁-1118652*v-76475*z+30003*E<296536*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (m30:0<=6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P)
 (p7b:0<=4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH187:0<=-37748736+264*p+-32*o+-20*r+-4*j+52*d+44*P+b+-88*v+-44*Zz+-4*z+-84*n₁+4*a+60*k+32*e)
 (pcH189:0<=-1048576+3*p+-1*o+-1*r+2*u+-1*d+fo+-4*v+k+e)
 (pcH618:0<=4*p+-4*v+-1*z+1*a+1*k+1*d+1*P+-2*Zz)
 (ct_price77DgE:0<=12*p+-2*z+2*a+2*e+-2*o+-2*j+10*u+3*d+2*P+5*fo+2*E+-2097152)
 :False:=by
 rcases Bk with Bk|Bk
 ·rcases comp with comp|comp
  ·linarith only[n0,y0,m8,m9,m11,m14,m15,comp,Bk,m26,den,cxL,uADBB,fu,Int.add_one_le_of_lt obj18,pcH8,pcH18,m27,p7b,pcH187,pcH189,pcH618,ct_price77DgE]
  ·rcases pcH182 with pcH182|pcH182
   ·linarith only[n0,nv,m8,m9,m11,m14,m15,comp,Bk,m26,cap249,pcH182,fu,ss,Int.add_one_le_of_lt obj18,pcH8,pcH18,m27,m30,bb,pcH189,pcH618]
   ·linarith only[n0,y0,m8,m9,m11,m14,m15,comp,Bk,m26,den,pcH182,Int.add_one_le_of_lt nqFourPrice,fu,Int.add_one_le_of_lt obj3,pcH8,pcH18,m27,p7b,pcH187,pcH189,pcH618,ct_price77DgE]
 ·rcases comp with comp|comp
  ·linarith only[n0,y0,m8,m9,m10,m11,m14,m15,comp,Bk,m26,den,cxL,fu,Int.add_one_le_of_lt obj18,pcH8,pcH18,m27,p7b,pcH187,pcH189,pcH618,ct_price77DgE]
  ·rcases pcH182 with pcH182|pcH182
   ·linarith only[n0,nv,m8,m9,m11,m14,m15,comp,Bk,m26,cap249,pcH182,fu,ss,Int.add_one_le_of_lt obj18,pcH8,pcH18,m27,m30,bb,pcH189,pcH618]
   ·linarith only[n0,n1,y0,m8,m11,m14,m15,comp,Bk,m26,pcH182,ee69,fu,ss,pcH8,pcH18,m30,bb,pcH187,pcH189,pcH618,ct_price77DgE]
theorem mJA{t p v z n₀ n₁ a h k e c o r j y u d P b Zz E:ℤ}
 (ee:0<=E)
 (n0:0<=n₀)
 (nv:0<=v)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (m26:524288+4*v<=r+k+3*p)
 (nqFourPrice:1000000*t+2282276*n₀+1140995*n₁-1098913*v-99221*z+95*E<287865304889)
 (fu:b-t+a-4*c+4<=0)
 (obj6:1000000*t+2316888*n₀+1158323*n₁-1124016*v-98910*z+129*E<288503*1000000)
 (obj8:1000000*t+2276421*n₀+1138094*n₁-1113172*v-105408*z+125*E<286466*1000000)
 (obj19:1000000*t+2336795*n₀+1168273*n₁-1114047*v-90374*z+119*E<290797*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (m30:0<=6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH194:0<=-22020096+130*p+-21*o+-31*r+24*j+-10*d+38*P+-131*v+-43*Zz+-17*z+-8*n₁+17*a+38*k+21*e)
 (pcH196:0<=-1048576+6*p+-1*o+-1*r+-7*v+-1*Zz+2*k+e)
 (pcH878:0<=220*p+-240*v+-28*z+28*a+60*k+20*e+-20*o+-12*r+-4*j+56*d+48*P+1*b+-68*Zz+-25165824)
 (bNy:0<=-4194304+32*p-32*v-4*z+4*a+8*k+4*r+4*j+8*P+b-8*Zz)
 :False:=by
 rcases comp with comp|comp
 ·linarith only[ee,n0,nv,m8,m9,m11,m14,m15,comp,Int.add_one_le_of_lt nqFourPrice,fu,Int.add_one_le_of_lt obj6,pcH8,pcH18,m27,m30,bb,pcH196,pcH878,bNy]
 ·rcases Bk with Bk|Bk
  ·linarith only[ee,n0,nv,m8,m9,m11,m14,m15,comp,Bk,m26,fu,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj19,pcH8,pcH18,m27,m30,bb,pcH196,bNy]
  ·linarith only[ee,n0,nv,m8,m11,m14,m15,comp,Bk,m26,fu,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj8,pcH8,pcH18,m30,bb,pcH194,pcH196,bNy]
theorem mJB{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (zt:z<=t)
 (n0:0<=n₀)
 (n1:0<=n₁)
 (nv:0<=v)
 (parts:p=n₀+n₁)
 (m6:0<=u)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m13:o=j+2*y)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (rv644:0<=-1*c\/0<=t+-1*o+-2*c+-2\/0<=e+-2*o+-2*c+2)
 (m26:524288+4*v<=r+k+3*p)
 (den:fo<=d+2*u)
 (a4:1000000*t+2294668*n₀+1147192*n₁-1103801*v-96674*z<288648000000)
 (uADBB:0<=281506349797+-1000000*t+1080019*v+124132*z+-2149203*n₀+-1074423*n₁)
 (nqFourPrice:1000000*t+2282276*n₀+1140995*n₁-1098913*v-99221*z+95*E<287865304889)
 (splitC:2*e-2*o-2*t+7-c<=0\/e<=2*o+2*c-2/\e<=2*a+4*r)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj17:1000000*t+2325379*n₀+1162566*n₁-1100485*v-89951*z+135*E<290883*1000000)
 (obj19:1000000*t+2336795*n₀+1168273*n₁-1114047*v-90374*z+119*E<290797*1000000)
 (m27:2*P+j+1<=a+h)
 (df:d<=fo)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH191:0<=-10485760+168*p+-6*o+-2*r+2*j+26*d+30*P+b+-152*v+-50*Zz+-16*z+-34*n₁+16*a+38*k+6*e)
 (pcH620:0<=19*p+-18*v+-1*z+1*a+5*k+1*e+-1*o+1*r+1*j+2*d+4*P+-4*Zz+-2621440)
 (p79nqAll:0<=0+4*p+-4*v+-1*z+1*a+1*k+1*d+1*P+-2*Zz)
 (zDgG:0<=-7340032+20*p-8*v+4*z-4*a-4*h+2*k+6*e-6*o+2*r+2*j+10*u+5*d+14*P+5*fo+2*Zz\/0<=-2097152+8*p-7*v+h+2*k+2*e-2*o-2*r-j+2*u+d+P+fo-Zz)
 (dz81:0<=d+p)
 :False:=by
 rcases splitC with splitCl|splitCr
 ·rcases rv644 with rv644l|rv644r
  ·linarith only[n0,n1,nv,parts,m6,m8,m9,m11,m14,m15,uADBB,fu,m27,pcH191,pcH620,p79nqAll,splitCl,rv644l]
  ·rcases rv644r with rv644rl|rv644rr
   ·rcases zDgG with zDgGl|zDgGr
    ·linarith only[ee,n0,parts,m8,m9,m11,m13,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,ss,Int.add_one_le_of_lt obj17,m27,df,bb,pcH191,p79nqAll,splitCl,zDgGl]
    ·linarith only[ee,n0,nv,parts,m6,m8,m9,m11,m14,m15,m26,den,Int.add_one_le_of_lt a4,fu,Int.add_one_le_of_lt obj19,m27,pcH620,p79nqAll,dz81,splitCl,zDgGr]
   ·rcases zDgG with zDgGl|zDgGr
    ·linarith only[ee,n0,parts,m8,m9,m11,m13,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,ss,Int.add_one_le_of_lt obj17,m27,df,bb,pcH191,p79nqAll,splitCl,zDgGl]
    ·linarith only[ee,n0,nv,parts,m6,m8,m9,m11,m14,m15,m26,den,Int.add_one_le_of_lt a4,fu,Int.add_one_le_of_lt obj19,m27,pcH620,p79nqAll,dz81,splitCl,zDgGr]
 ·rcases zDgG with zDgGl|zDgGr
  ·linarith only[ee,n0,parts,m8,m9,m11,m13,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,ss,Int.add_one_le_of_lt obj17,m27,df,bb,pcH191,p79nqAll,splitCr.1,splitCr.2,zDgGl]
  ·linarith only[zt,n0,n1,parts,m8,m9,m11,m13,m14,m15,m26,Int.add_one_le_of_lt a4,fu,ss,m27,df,bb,p79nqAll,dz81,splitCr.1,splitCr.2,zDgGr]
theorem mJC{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (zt:z<=t)
 (n0:0<=n₀)
 (nv:0<=v)
 (m6:0<=u)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (m26:524288+4*v<=r+k+3*p)
 (a4:1000000*t+2294668*n₀+1147192*n₁-1103801*v-96674*z<288648000000)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj5:1000000*t+2284487*n₀+1142110*n₁-1125920*v-108072*z+117*E<286390*1000000)
 (obj6:1000000*t+2316888*n₀+1158323*n₁-1124016*v-98910*z+129*E<288503*1000000)
 (obj19:1000000*t+2336795*n₀+1168273*n₁-1114047*v-90374*z+119*E<290797*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (df:d<=fo)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH194:0<=-22020096+130*p+-21*o+-31*r+24*j+-10*d+38*P+-131*v+-43*Zz+-17*z+-8*n₁+17*a+38*k+21*e)
 (pcH196:0<=-1048576+6*p+-1*o+-1*r+-7*v+-1*Zz+2*k+e)
 (p79uDgH0:0<=-12582912+160*p+-128*v+-16*z+-32*n₁+16*a+32*k+12*r+32*d+32*P+3*b+-40*Zz)
 :False:=by
 rcases comp with comp|comp
 ·linarith only[ee,zt,n0,nv,m6,m8,m9,m11,m14,m15,comp,m26,Int.add_one_le_of_lt a4,fu,Int.add_one_le_of_lt obj19,pcH8,m27,pcH196,p79uDgH0]
 ·linarith only[ee,n0,nv,m8,m9,m11,m14,m15,comp,m26,ee69,fu,ss,Int.add_one_le_of_lt obj5,Int.add_one_le_of_lt obj6,pcH8,pcH18,m27,df,bb,pcH194,p79uDgH0]
theorem mJD{t p v z n₀ n₁ a h k c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (nz:0<=z)
 (n0:0<=n₀)
 (nv:0<=v)
 (m6:0<=u)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (m26:524288+4*v<=r+k+3*p)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj6:1000000*t+2316888*n₀+1158323*n₁-1124016*v-98910*z+129*E<288503*1000000)
 (obj7:1000000*t+2460846*n₀+1230349*n₁-1146553*v-75293*z+144*E<298224*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (df:d<=fo)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (auxuDgI:0<=-4194304+32*p-32*v-4*z+4*a+8*k+4*r+8*d+8*P+b-8*Zz)
 :False:=by
 linarith only[ee,nz,n0,nv,m6,m9,m11,m14,m15,m26,fu,ss,Int.add_one_le_of_lt obj6,Int.add_one_le_of_lt obj7,pcH8,pcH18,m27,df,bb,auxuDgI]
theorem mJE{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (n0:0<=n₀)
 (m8:a<=t)
 (m9:h+2<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (m26:524288+4*v<=r+k+3*p)
 (den:fo<=d+2*u)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj17:1000000*t+2325379*n₀+1162566*n₁-1100485*v-89951*z+135*E<290883*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (df:d<=fo)
 (p7b:0<=4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH198:0<=-20971520+132*p+-16*o+-20*r+16*j+-4*d+28*P+b+-76*v+-24*Zz+-8*z+-36*n₁+8*a+28*k+16*e)
 (p79uDgJ0:0<=-16777216+80*p+-48*v+-4*z+4*a+12*k+12*e+-12*o+4*r+-12*j+16*u+32*d+16*P+8*fo+1*b)
 (bNy:0<=-1048576+5*p-4*v-z+a+k+e-o+2*u-d+fo)
 (zDgJ0:0<=4*p-4*v-z+a+k+d+P-2*Zz)
 :False:=by
 rcases comp with compl|compr
 ·linarith only[ee,n0,m8,m9,m10,m11,m14,m15,m26,den,fu,Int.add_one_le_of_lt obj17,pcH8,m27,df,p7b,pcH198,p79uDgJ0,zDgJ0,compl]
 ·rcases Bk with poll|polr
  ·linarith only[ee,n0,m8,m9,m11,m14,m15,m26,den,fu,Int.add_one_le_of_lt obj17,pcH8,m27,df,p7b,pcH198,p79uDgJ0,bNy,zDgJ0,compr,poll]
  ·linarith only[ee,n0,m8,m11,m14,m15,m26,fu,ss,Int.add_one_le_of_lt obj17,pcH8,pcH18,df,p7b,bb,pcH198,p79uDgJ0,bNy,zDgJ0,compr,polr]
theorem mJF{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (n0:0<=n₀)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m12:2*o+c+3<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (rev:2*a+4*r<=k\/2*a+4*r<=e)
 (cxL:0<=283268068882+-1000000*t+1059403*v+116374*z+-2170494*n₀+-1085083*n₁)
 (nqFourPrice:1000000*t+2282276*n₀+1140995*n₁-1098913*v-99221*z+95*E<287865304889)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (m30:0<=6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P)
 (poles:2097152-b-2*(fo-d)<=4*Zz\/524288-r-u<=Zz)
 (p7b:0<=4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH199:0<=-4194304+20*p+-2*o+2*r+-2*j+4*y+24*u+10*d+2*P+-2*v+-2*z+-6*n₁+3*a+h+2*k+2*e)
 (ct_ufk:0<=-6291456+38*k+-152*v+-6*o+6*e+-44*Zz+11*a+22*d+-6*j+-10*z+131*p+-15*n₁+4*y+6*P+-1*r+h)
 :False:=by
 rcases comp with comp|comp
 ·linarith only[ee,n0,m8,m9,m11,m12,m14,m15,comp,cxL,Int.add_one_le_of_lt nqFourPrice,ee69,fu,pcH8,pcH18,m27,m30,p7b,bb,pcH199,ct_ufk]
 ·rcases rev with rev|rev
  ·rcases Bk with Bk|Bk
   ·linarith only[ee,n0,m8,m9,m11,m14,m15,comp,Bk,cxL,Int.add_one_le_of_lt nqFourPrice,ee69,fu,pcH8,pcH18,m27,m30,p7b,bb,pcH199,ct_ufk]
   ·linarith only[ee,n0,m8,m9,m11,m14,m15,comp,Bk,rev,cxL,Int.add_one_le_of_lt nqFourPrice,ee69,fu,pcH8,pcH18,m30,p7b,bb,pcH199,ct_ufk]
  ·rcases poles with poles|poles
   ·rcases Bk with Bk|Bk
    ·linarith only[ee,n0,m8,m9,m11,m14,m15,comp,Bk,cxL,Int.add_one_le_of_lt nqFourPrice,ee69,fu,ss,pcH8,pcH18,m27,m30,poles,p7b,pcH199,ct_ufk]
    ·linarith only[ee,n0,m8,m9,m11,m15,comp,Bk,cxL,Int.add_one_le_of_lt nqFourPrice,ee69,fu,ss,pcH8,pcH18,m27,m30,poles,p7b,bb,pcH199,ct_ufk]
   ·linarith only[ee,n0,m8,m9,m11,m14,m15,comp,rev,cxL,Int.add_one_le_of_lt nqFourPrice,ee69,fu,pcH8,pcH18,m30,poles,p7b,bb,pcH199,ct_ufk]
theorem mJG{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (nz:0<=z)
 (n0:0<=n₀)
 (n1:0<=n₁)
 (nv:0<=v)
 (parts:p=n₀+n₁)
 (m6:0<=u)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m12:2*o+c+3<=2*t)
 (m13:o=j+2*y)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (rv644:0<=-1*c\/0<=t+-1*o+-2*c+-2\/0<=e+-2*o+-2*c+2)
 (m26:524288+4*v<=r+k+3*p)
 (qat:1000000*t+2231880*n₀+1115773*n₁-1113741*v-115585*z<284139000000)
 (uADBB:0<=281506349797+-1000000*t+1080019*v+124132*z+-2149203*n₀+-1074423*n₁)
 (tight249:0<=324779000+-1000*t+-1317*n₀+-1317*n₁+1145*v)
 (cap249:0<=299639+-1*E+-3*v)
 (eighthPrice:1000000*t+1924341*n₀+961526*n₁-961668*v-592*E-171022*z<273493363308)
 (haRootPrice:1000000*t+2062239*n₀+1030870*n₁-1026443*v+42*E-145541*z<277663951756)
 (ee69:e<=2*t+c-5)
 (splitC:2*e-2*o-2*t+7-c<=0\/e<=2*o+2*c-2/\e<=2*a+4*r)
 (splitF:b-t+a-2*c+4<=0\/b<=4*c-4)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj2:1000000*t+2157363*n₀+1078506*n₁-1072975*v-131578*z+63*E<280852*1000000)
 (obj3:1000000*t+2244772*n₀+1122289*n₁-1101832*v-109671*z+128*E<285150*1000000)
 (obj11:1000000*t+2137647*n₀+1068663*n₁-1070781*v-129025*z+104*E<280613*1000000)
 (m27:2*P+j+1<=a+h)
 (df:d<=fo)
 (m30:0<=6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P)
 (poles:2097152-b-2*(fo-d)<=4*Zz\/524288-r-u<=Zz)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (dy79:c<=0\/4*o+4*c-4-4*j+8*fo<=2*o+2*t-c-11\/4*o+4*c-4-4*j+8*fo<=4*o+4*t-8-4*a\/4*o+4*c-4-4*j+8*fo<=2*e-8388608\/4*o+4*c-4-4*j+8*fo+4*a+4*r-2*k-4*o<=a+h-2*o)
 (pcH200:0<=-543162368+8304*p+-428*o+96*r+-378*j+76*y+1228*d+396*P+20*b+-9552*v+-2428*Zz+-636*z+-1160*n₁+655*a+19*h+2388*k+428*e)
 (b76gL:0<=32*P-8*r+24*(r-524288)+48*a-136*n₁+96*d+528*p+120*(k-4*v)+16*j-176*Zz+96*y-48*z+12*(a+h-2*j-4*y)+3*(b-2097152-4*(r-524288)))
 (bNy:0<=0+52*p-40*v-8*z-4*n₁+9*a+h+12*k-10*j+4*y+28*d+4*P-20*Zz)
 :False:=by
 rcases splitF with splitFl|splitFr
 ·linarith only[ee,n0,n1,nv,parts,m6,m8,m9,m11,m12,m13,m14,m15,Int.add_one_le_of_lt haRootPrice,fu,ss,Int.add_one_le_of_lt obj11,m27,df,b76gL,splitFl]
 ·rcases splitC with splitCl|splitCr
  ·rcases poles with polesl|polesr
   ·rcases rv644 with rv644l|rv644r
    ·linarith only[ee,n0,n1,nv,parts,m6,m8,m9,m11,m12,m13,m14,m15,Int.add_one_le_of_lt haRootPrice,fu,ss,Int.add_one_le_of_lt obj11,m27,df,b76gL,rv644l]
    ·rcases rv644r with rv644rl|rv644rr
     ·linarith only[ee,n0,nv,parts,m8,m9,m11,m13,m14,m15,m26,Int.add_one_le_of_lt qat,fu,ss,Int.add_one_le_of_lt obj3,Int.add_one_le_of_lt obj11,m27,df,b76gL,polesl,rv644rl]
     ·rcases dy79 with dy79l|dy79r
      ·linarith only[ee,n0,n1,nv,parts,m6,m8,m9,m11,m12,m13,m14,m15,Int.add_one_le_of_lt haRootPrice,fu,ss,Int.add_one_le_of_lt obj11,m27,df,b76gL,dy79l]
      ·rcases dy79r with dy79rl|dy79rr
       ·linarith only[ee,n0,nv,parts,m8,m9,m11,m13,m26,Int.add_one_le_of_lt qat,fu,Int.add_one_le_of_lt obj2,Int.add_one_le_of_lt obj11,m27,df,bb,b76gL,polesl,dy79rl]
       ·rcases dy79rr with dy79rrl|dy79rrr
        ·linarith only[ee,n0,n1,nv,parts,m9,m11,m12,m13,Int.add_one_le_of_lt haRootPrice,fu,Int.add_one_le_of_lt obj11,m27,df,bb,b76gL,splitFr,splitCl,polesl,rv644rr,dy79rrl]
        ·rcases dy79rrr with dy79rrrl|dy79rrrr
         ·linarith only[nz,n0,nv,parts,m8,m9,m11,m13,m26,tight249,cap249,Int.add_one_le_of_lt eighthPrice,fu,m27,df,bb,b76gL,splitCl,polesl,dy79rrrl]
         ·linarith only[ee,n0,nv,parts,m8,m9,m11,m13,m14,m15,m26,Int.add_one_le_of_lt qat,fu,Int.add_one_le_of_lt obj3,Int.add_one_le_of_lt obj11,m27,df,b76gL,splitCl,polesl,rv644rr,dy79rrrr]
   ·linarith only[ee,n0,nv,parts,m8,m9,m11,m12,m13,m14,m15,Int.add_one_le_of_lt haRootPrice,fu,ss,Int.add_one_le_of_lt obj11,df,m30,bb,b76gL,bNy,splitCl,polesr]
  ·rcases poles with polesl|polesr
   ·rcases dy79 with dy79l|dy79r
    ·linarith only[ee,n0,n1,nv,parts,m6,m8,m9,m11,m12,m13,m14,m15,Int.add_one_le_of_lt haRootPrice,fu,ss,Int.add_one_le_of_lt obj11,m27,df,b76gL,dy79l]
    ·rcases dy79r with dy79rl|dy79rr
     ·linarith only[ee,n0,nv,parts,m8,m9,m11,m13,m26,Int.add_one_le_of_lt qat,fu,Int.add_one_le_of_lt obj2,Int.add_one_le_of_lt obj11,m27,df,bb,b76gL,polesl,dy79rl]
     ·rcases dy79rr with dy79rrl|dy79rrr
      ·linarith only[ee,n0,nv,parts,m9,m11,m12,m13,uADBB,fu,Int.add_one_le_of_lt obj3,Int.add_one_le_of_lt obj11,m27,df,bb,pcH200,b76gL,splitFr,splitCr.2,polesl,dy79rrl]
      ·rcases dy79rrr with dy79rrrl|dy79rrrr
       ·linarith only[nz,n1,nv,parts,m8,m9,m11,m13,m26,tight249,cap249,Int.add_one_le_of_lt eighthPrice,ee69,fu,df,m30,bb,bNy,splitCr.1,polesl,dy79rrrl]
       ·linarith only[ee,n0,nv,parts,m8,m9,m11,m13,m14,m15,m26,Int.add_one_le_of_lt qat,fu,Int.add_one_le_of_lt obj3,Int.add_one_le_of_lt obj11,m27,df,pcH200,b76gL,splitCr.2,polesl,dy79rrrr]
   ·linarith only[ee,n0,nv,parts,m8,m9,m11,m12,m13,m14,m15,Int.add_one_le_of_lt haRootPrice,ee69,fu,ss,Int.add_one_le_of_lt obj11,df,m30,bb,b76gL,bNy,polesr]
theorem mJH{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (n0:0<=n₀)
 (n1:0<=n₁)
 (m8:a<=t)
 (m9:h+2<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (m26:524288+4*v<=r+k+3*p)
 (den:fo<=d+2*u)
 (cxL:0<=283268068882+-1000000*t+1059403*v+116374*z+-2170494*n₀+-1085083*n₁)
 (nqFourPrice:1000000*t+2282276*n₀+1140995*n₁-1098913*v-99221*z+95*E<287865304889)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (poles:2097152-b-2*(fo-d)<=4*Zz\/524288-r-u<=Zz)
 (p7b:0<=4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH201:0<=-46137344+936*p+-44*o+-4*r+-42*j+20*y+152*d+48*P+-840*v+-308*Zz+-72*z+-216*n₁+77*a+5*h+268*k+44*e)
 (pcH202:0<=-1048576+4*p+-1*o+-1*j+6*u+2*d+-4*v+-1*z+a+k+e)
 (ct_price77DgM:0<=14*p+-2*v+a+h+2*k+-2*r+-6*j+4*y+26*d+10*P+-10*Zz)
 (bNy:0<=-2097152+4*p+2*e-2*o+6*u+d+4*P+3*fo)
 :False:=by
 rcases comp with comp|comp
 ·linarith only[ee,n0,m8,m9,m10,m11,m14,m15,comp,m26,den,cxL,Int.add_one_le_of_lt nqFourPrice,ee69,fu,pcH8,pcH18,m27,p7b,pcH202,ct_price77DgM,bNy]
 ·rcases poles with poles|poles
  ·rcases Bk with Bk|Bk
   ·linarith only[n0,m8,m9,m11,m14,m15,comp,Bk,m26,den,cxL,fu,ss,pcH8,pcH18,m27,p7b,pcH201,pcH202,ct_price77DgM,bNy]
   ·linarith only[ee,n0,n1,m8,m9,m11,m15,comp,Bk,m26,cxL,Int.add_one_le_of_lt nqFourPrice,fu,ss,pcH8,pcH18,poles,p7b,bb,pcH202,ct_price77DgM,bNy]
  ·linarith only[ee,n0,m8,m9,m11,m14,m15,comp,cxL,Int.add_one_le_of_lt nqFourPrice,ee69,fu,ss,pcH8,pcH18,m27,poles,p7b,bb,pcH202,ct_price77DgM,bNy]
theorem mJI{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (n0:0<=n₀)
 (n1:0<=n₁)
 (nv:0<=v)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m12:2*o+c+3<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (rv644:0<=-1*c\/0<=t+-1*o+-2*c+-2\/0<=e+-2*o+-2*c+2)
 (Bk:e<=k\/e<=2*a+4*r)
 (m26:524288+4*v<=r+k+3*p)
 (den:fo<=d+2*u)
 (cxL:0<=283268068882+-1000000*t+1059403*v+116374*z+-2170494*n₀+-1085083*n₁)
 (uADBB:0<=281506349797+-1000000*t+1080019*v+124132*z+-2149203*n₀+-1074423*n₁)
 (nqFourPrice:1000000*t+2282276*n₀+1140995*n₁-1098913*v-99221*z+95*E<287865304889)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj18:1000000*t+2418879*n₀+1209322*n₁-1118652*v-76475*z+30003*E<296536*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (df:d<=fo)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH204:0<=-2097152+16*p+-2*o+-2*r+4*y+4*u+4*d+2*P+2*fo+-12*v+-6*Zz+4*E+-2*z+3*a+h+4*k+2*e)
 (pcH627:0<=52*p+-28*v+-4*z+-4*n₁+7*a+3*h+8*k+4*e+-4*o+-8*r+-6*j+12*y+20*u+26*d+12*P+10*fo+-20*Zz+-4194304)
 (extra76gN:0<=0+4*p-4*v-1*z+1*a+1*k+1*j-1*d+1*P-2*Zz)
 (p79nqAll:0<=0+4*p+-4*v+-1*z+1*a+1*k+1*d+1*P+-2*Zz)
 (auxuDgNNa:0<=0+44*p-48*v-4*z-8*n₁+5*a+h+12*k-2*j+4*y+12*d+4*P-20*Zz)
 (auxuDgNNb:0<=-2097152+46*p-52*v-2*z+2*a+13*k+2*e-2*o+2*j+4*P-16*Zz)
 (dy79:c<=0\/4*o+4*c-4-4*j+8*fo<=2*o+2*t-c-11\/4*o+4*c-4-4*j+8*fo<=4*o+4*t-8-4*a\/4*o+4*c-4-4*j+8*fo<=2*e-8388608\/4*o+4*c-4-4*j+8*fo+4*a+4*r-2*k-4*o<=a+h-2*o)
 :False:=by
 rcases Bk with poll|polr
 ·rcases rv644 with rv644l|rv644r
  ·linarith only[n0,n1,nv,m8,m9,m11,m12,m14,m15,uADBB,fu,pcH8,pcH18,m27,p79nqAll,auxuDgNNa,auxuDgNNb,poll,rv644l]
  ·rcases rv644r with rv644rl|rv644rr
   ·rcases dy79 with dy79l|dy79r
    ·linarith only[n0,n1,nv,m8,m9,m11,m14,m15,uADBB,fu,pcH8,pcH18,m27,p79nqAll,auxuDgNNa,auxuDgNNb,poll,rv644rl,dy79l]
    ·rcases dy79r with dy79rl|dy79rr
     ·linarith only[n0,n1,m8,m9,m11,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,pcH8,pcH18,m27,df,bb,pcH204,pcH627,extra76gN,p79nqAll,auxuDgNNa,poll,dy79rl]
     ·rcases dy79rr with dy79rrl|dy79rrr
      ·linarith only[n0,n1,nv,m8,m9,m11,m14,m15,m26,cxL,fu,pcH8,pcH18,m27,df,pcH627,p79nqAll,auxuDgNNa,poll,rv644rl,dy79rrl]
      ·rcases dy79rrr with dy79rrrl|dy79rrrr
       ·linarith only[n0,n1,nv,m8,m9,m11,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,Int.add_one_le_of_lt obj18,pcH8,pcH18,m27,df,bb,pcH204,pcH627,auxuDgNNa,poll,dy79rrrl]
       ·linarith only[n0,m8,m9,m11,m14,m15,m26,den,Int.add_one_le_of_lt nqFourPrice,fu,pcH8,pcH18,m27,pcH204,pcH627,extra76gN,p79nqAll,auxuDgNNa,auxuDgNNb,poll,rv644rl,dy79rrrr]
   ·rcases dy79 with dy79l|dy79r
    ·linarith only[n0,n1,nv,m8,m9,m11,m12,m14,m15,uADBB,fu,pcH8,pcH18,m27,p79nqAll,auxuDgNNa,auxuDgNNb,poll,dy79l]
    ·rcases dy79r with dy79rl|dy79rr
     ·linarith only[n0,n1,m8,m9,m11,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,pcH8,pcH18,m27,df,bb,pcH204,pcH627,extra76gN,p79nqAll,auxuDgNNa,poll,dy79rl]
     ·rcases dy79rr with dy79rrl|dy79rrr
      ·linarith only[n0,n1,m8,m9,m11,m14,m15,m26,cxL,fu,pcH8,pcH18,m27,df,pcH627,p79nqAll,auxuDgNNa,auxuDgNNb,poll,rv644rr,dy79rrl]
      ·rcases dy79rrr with dy79rrrl|dy79rrrr
       ·linarith only[n0,n1,nv,m8,m9,m11,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,Int.add_one_le_of_lt obj18,pcH8,pcH18,m27,df,bb,pcH204,pcH627,auxuDgNNa,poll,dy79rrrl]
       ·linarith only[n0,m8,m9,m11,m14,m15,m26,den,Int.add_one_le_of_lt nqFourPrice,fu,pcH8,pcH18,m27,pcH204,pcH627,extra76gN,p79nqAll,auxuDgNNa,auxuDgNNb,poll,rv644rr,dy79rrrr]
 ·rcases rv644 with rv644l|rv644r
  ·linarith only[n0,n1,m8,m9,m11,m12,m14,m15,cxL,ee69,fu,ss,pcH8,pcH18,m27,pcH627,p79nqAll,auxuDgNNa,auxuDgNNb,polr,rv644l]
  ·rcases rv644r with rv644rl|rv644rr
   ·rcases dy79 with dy79l|dy79r
    ·linarith only[n0,n1,m8,m9,m11,m14,m15,cxL,ee69,fu,ss,pcH8,pcH18,m27,pcH627,p79nqAll,auxuDgNNa,auxuDgNNb,polr,rv644rl,dy79l]
    ·rcases dy79r with dy79rl|dy79rr
     ·linarith only[n0,n1,m8,m9,m11,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,pcH8,pcH18,m27,df,bb,pcH204,pcH627,extra76gN,p79nqAll,auxuDgNNa,polr,dy79rl]
     ·rcases dy79rr with dy79rrl|dy79rrr
      ·linarith only[n0,n1,m8,m9,m11,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,pcH8,pcH18,m27,df,bb,pcH204,pcH627,p79nqAll,auxuDgNNa,polr,rv644rl,dy79rrl]
      ·rcases dy79rrr with dy79rrrl|dy79rrrr
       ·linarith only[n0,n1,m8,m9,m11,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,ss,Int.add_one_le_of_lt obj18,pcH8,pcH18,df,bb,pcH204,pcH627,p79nqAll,auxuDgNNa,polr,dy79rrrl]
       ·linarith only[n0,n1,m8,m9,m11,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,pcH8,pcH18,m27,df,bb,pcH204,pcH627,extra76gN,p79nqAll,auxuDgNNa,polr,dy79rrrr]
   ·rcases dy79 with dy79l|dy79r
    ·linarith only[n0,n1,m8,m9,m11,m12,m14,m15,cxL,ee69,fu,ss,pcH8,pcH18,m27,pcH627,p79nqAll,auxuDgNNa,auxuDgNNb,polr,dy79l]
    ·rcases dy79r with dy79rl|dy79rr
     ·linarith only[n0,n1,m8,m9,m11,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,pcH8,pcH18,m27,df,bb,pcH204,pcH627,extra76gN,p79nqAll,auxuDgNNa,polr,dy79rl]
     ·rcases dy79rr with dy79rrl|dy79rrr
      ·linarith only[n0,n1,m8,m9,m11,m12,m14,m15,m26,cxL,fu,pcH8,pcH18,df,bb,pcH627,p79nqAll,auxuDgNNa,polr,rv644rr,dy79rrl]
      ·rcases dy79rrr with dy79rrrl|dy79rrrr
       ·linarith only[n0,n1,m8,m9,m11,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,ss,Int.add_one_le_of_lt obj18,pcH8,pcH18,df,bb,pcH204,pcH627,p79nqAll,auxuDgNNa,polr,dy79rrrl]
       ·linarith only[n0,n1,m8,m9,m11,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,pcH8,pcH18,m27,df,bb,pcH204,pcH627,extra76gN,p79nqAll,auxuDgNNa,polr,dy79rrrr]
theorem mJJ{t p v z n₀ n₁ a h k c o r j y u d P b Zz E:ℤ}
 (ee:0<=E)
 (n0:0<=n₀)
 (nv:0<=v)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m12:2*o+c+3<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (m26:524288+4*v<=r+k+3*p)
 (cxL:0<=283268068882+-1000000*t+1059403*v+116374*z+-2170494*n₀+-1085083*n₁)
 (nqFourPrice:1000000*t+2282276*n₀+1140995*n₁-1098913*v-99221*z+95*E<287865304889)
 (fu:b-t+a-4*c+4<=0)
 (obj3:1000000*t+2244772*n₀+1122289*n₁-1101832*v-109671*z+128*E<285150*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH628:0<=824*p+-832*v+-100*z+-100*n₁+101*a+1*h+208*k+64*r+30*j+4*y+140*d+196*P+16*b+-280*Zz+-67108864)
 :False:=by
 linarith only[ee,n0,nv,m8,m9,m11,m12,m14,m15,m26,cxL,Int.add_one_le_of_lt nqFourPrice,fu,Int.add_one_le_of_lt obj3,pcH8,pcH18,m27,bb,pcH628]
theorem mJK{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (nz:0<=z)
 (n0:0<=n₀)
 (n1:0<=n₁)
 (nv:0<=v)
 (parts:p=n₀+n₁)
 (m6:0<=u)
 (y0:0<=y)
 (m8:a<=t)
 (m9:h+2<=t)
 (m10:0<=c)
 (m11:k+c+5<=2*t)
 (det656:0<=2*o+t+-1*k+-1*h+-4\/0<=2*t+a+-1*k+-1*h+-1*c+-7\/0<=2*o+2*t+-2*k+-1*c+-7)
 (m12:2*o+c+3<=2*t)
 (m13:o=j+2*y)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (rv644:0<=-1*c\/0<=t+-1*o+-2*c+-2\/0<=e+-2*o+-2*c+2)
 (rev:2*a+4*r<=k\/2*a+4*r<=e)
 (triZ78:k<=e\/k<=2*a+4*r)
 (m26:524288+4*v<=r+k+3*p)
 (a4:1000000*t+2294668*n₀+1147192*n₁-1103801*v-96674*z<288648000000)
 (cxL:0<=283268068882+-1000000*t+1059403*v+116374*z+-2170494*n₀+-1085083*n₁)
 (tight249:0<=324779000+-1000*t+-1317*n₀+-1317*n₁+1145*v)
 (cap249:0<=299639+-1*E+-3*v)
 (eighthPrice:1000000*t+1924341*n₀+961526*n₁-961668*v-592*E-171022*z<273493363308)
 (nqFourPrice:1000000*t+2282276*n₀+1140995*n₁-1098913*v-99221*z+95*E<287865304889)
 (haRootPrice:1000000*t+2062239*n₀+1030870*n₁-1026443*v+42*E-145541*z<277663951756)
 (ee69:e<=2*t+c-5)
 (splitC:2*e-2*o-2*t+7-c<=0\/e<=2*o+2*c-2/\e<=2*a+4*r)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (pcH85:0<=-4+t+o+-1*e\/0<=-2+2*c+2*o+-1*e)
 (m27:2*P+j+1<=a+h)
 (df:d<=fo)
 (m30:0<=6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P)
 (poles:2097152-b-2*(fo-d)<=4*Zz\/524288-r-u<=Zz)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (dy79:c<=0\/4*o+4*c-4-4*j+8*fo<=2*o+2*t-c-11\/4*o+4*c-4-4*j+8*fo<=4*o+4*t-8-4*a\/4*o+4*c-4-4*j+8*fo<=2*e-8388608\/4*o+4*c-4-4*j+8*fo+4*a+4*r-2*k-4*o<=a+h-2*o)
 (pcH208:0<=-2360084711604224+50321516179*p+-2250752174*o+-148966949*r+-2152912586*j+320186228*y+8691034426*d+4065023026*P+-57173819856*v+-17382068852*Zz+-4456381378*z+-7066027454*n₁+4536427935*a+80046557*h+14293454964*k+2250752174*e)
 (p78uDgP78:0<=1178*p+-760*v+-127*z+-284*n₁+130*a+3*h+305*k+6*e+-6*o+-76*j+12*y+406*d+242*P+-556*Zz+-6291456)
 (auxuDgPPa:0<=0+44*p-48*v-4*z-8*n₁+5*a+h+12*k-2*j+4*y+12*d+4*P-20*Zz)
 (zDgJ0:0<=4*p-4*v-z+a+k+d+P-2*Zz)
 (zDgP0:0<=76*p-80*v+5*a+5*h+20*k-8*r+10*j+20*y+4*d-36*Zz)
 :False:=by
 rcases splitC with splitCl|splitCr
 ·rcases rv644 with rv644l|rv644r
  ·linarith only[n0,n1,parts,m6,m8,m9,m11,m12,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,m27,pcH208,p78uDgP78,splitCl,rv644l]
  ·rcases rv644r with rv644rl|rv644rr
   ·rcases pcH85 with pcH85l|pcH85r
    ·rcases rev with revl|revr
     ·rcases det656 with det656l|det656r
      ·linarith only[n0,n1,parts,m6,m8,m9,m11,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,m27,pcH208,p78uDgP78,rv644rl,pcH85l,det656l]
      ·rcases det656r with det656rl|det656rr
       ·rcases dy79 with dy79l|dy79r
        ·linarith only[n0,n1,parts,m6,m8,m11,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,m27,pcH208,p78uDgP78,rv644rl,pcH85l,det656rl,dy79l]
        ·rcases dy79r with dy79rl|dy79rr
         ·rcases poles with polesl|polesr
          ·linarith only[n0,n1,nv,parts,y0,m8,m11,m13,m26,Int.add_one_le_of_lt a4,fu,m27,df,bb,auxuDgPPa,zDgJ0,zDgP0,det656rl,dy79rl,polesl]
          ·linarith only[n0,n1,parts,m8,m9,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,ee69,fu,ss,m27,df,bb,pcH208,p78uDgP78,splitCl,polesr]
         ·rcases dy79rr with dy79rrl|dy79rrr
          ·linarith only[ee,n0,n1,parts,m8,m11,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt nqFourPrice,fu,m27,df,bb,pcH208,p78uDgP78,rv644rl,pcH85l,det656rl,dy79rrl]
          ·rcases dy79rrr with dy79rrrl|dy79rrrr
           ·linarith only[n0,n1,nv,parts,y0,m8,m10,m11,m13,m14,m15,m26,tight249,cap249,Int.add_one_le_of_lt eighthPrice,fu,m27,df,m30,zDgP0,splitCl,det656rl,dy79rrrl]
           ·rcases poles with polesl|polesr
            ·rcases triZ78 with triZ78l|triZ78r
             ·linarith only[n0,n1,parts,m6,m8,m9,m11,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,m27,pcH208,p78uDgP78,rv644rl,pcH85l,triZ78l]
             ·linarith only[n0,n1,nv,parts,y0,m8,m9,m11,m13,m26,Int.add_one_le_of_lt a4,fu,m27,df,auxuDgPPa,zDgJ0,zDgP0,dy79rrrr,polesl,triZ78r]
            ·linarith only[n0,n1,parts,m8,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,ee69,fu,ss,m27,df,bb,pcH208,p78uDgP78,splitCl,det656rl,polesr]
       ·linarith only[n0,n1,parts,m6,m8,m9,m12,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,m27,pcH208,p78uDgP78,rv644rl,pcH85l,det656rr]
     ·linarith only[ee,n0,n1,parts,m6,m8,m9,m11,m13,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,m27,pcH208,p78uDgP78,zDgJ0,rv644rl,pcH85l,revr]
    ·rcases rev with revl|revr
     ·rcases det656 with det656l|det656r
      ·linarith only[n0,n1,parts,m6,m8,m9,m11,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,m27,pcH208,p78uDgP78,splitCl,rv644rl,det656l]
      ·rcases det656r with det656rl|det656rr
       ·rcases dy79 with dy79l|dy79r
        ·linarith only[n0,n1,parts,m6,m8,m11,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,m27,pcH208,p78uDgP78,splitCl,rv644rl,det656rl,dy79l]
        ·rcases dy79r with dy79rl|dy79rr
         ·rcases poles with polesl|polesr
          ·linarith only[ee,n0,n1,nv,parts,m8,m11,m13,m26,cxL,Int.add_one_le_of_lt nqFourPrice,fu,m27,df,bb,pcH208,p78uDgP78,pcH85r,det656rl,dy79rl,polesl]
          ·linarith only[n0,n1,parts,m8,m9,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,ee69,fu,ss,m27,df,bb,pcH208,p78uDgP78,splitCl,polesr]
         ·rcases dy79rr with dy79rrl|dy79rrr
          ·linarith only[ee,n0,n1,parts,m8,m11,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt nqFourPrice,fu,m27,df,bb,pcH208,p78uDgP78,rv644rl,pcH85r,det656rl,dy79rrl]
          ·rcases dy79rrr with dy79rrrl|dy79rrrr
           ·linarith only[nz,n1,nv,parts,m8,m9,m11,m14,m15,tight249,cap249,Int.add_one_le_of_lt eighthPrice,ee69,fu,m27,df,m30,splitCl,pcH85r,dy79rrrl]
           ·rcases poles with polesl|polesr
            ·linarith only[ee,n0,n1,nv,parts,m8,m9,m11,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt nqFourPrice,fu,m27,df,pcH208,p78uDgP78,pcH85r,dy79rrrr,polesl]
            ·linarith only[n0,n1,parts,m8,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,ee69,fu,ss,m27,df,bb,pcH208,p78uDgP78,splitCl,det656rl,polesr]
       ·linarith only[n0,n1,parts,m6,m8,m9,m12,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,m27,pcH208,p78uDgP78,splitCl,rv644rl,det656rr]
     ·linarith only[ee,n0,n1,parts,m6,m8,m9,m11,m13,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,m27,pcH208,p78uDgP78,zDgJ0,rv644rl,pcH85r,revr]
   ·rcases rev with revl|revr
    ·rcases det656 with det656l|det656r
     ·linarith only[n0,n1,parts,m6,m8,m9,m11,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,m27,pcH208,p78uDgP78,splitCl,rv644rr,det656l]
     ·rcases det656r with det656rl|det656rr
      ·rcases dy79 with dy79l|dy79r
       ·linarith only[n0,n1,parts,m6,m8,m11,m12,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,m27,pcH208,p78uDgP78,splitCl,det656rl,dy79l]
       ·rcases dy79r with dy79rl|dy79rr
        ·rcases pcH85 with pcH85l|pcH85r
         ·rcases poles with polesl|polesr
          ·linarith only[n0,n1,nv,parts,y0,m8,m11,m13,m26,Int.add_one_le_of_lt a4,fu,m27,df,bb,auxuDgPPa,zDgJ0,zDgP0,det656rl,dy79rl,polesl]
          ·linarith only[n0,n1,parts,m8,m9,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,ee69,fu,ss,m27,df,bb,pcH208,p78uDgP78,splitCl,polesr]
         ·rcases poles with polesl|polesr
          ·linarith only[ee,n0,n1,nv,parts,m8,m11,m13,m26,cxL,Int.add_one_le_of_lt nqFourPrice,fu,m27,df,bb,pcH208,p78uDgP78,det656rl,dy79rl,pcH85r,polesl]
          ·linarith only[n0,n1,parts,m8,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,ee69,fu,ss,m27,df,bb,pcH208,p78uDgP78,splitCl,det656rl,polesr]
        ·rcases dy79rr with dy79rrl|dy79rrr
         ·linarith only[ee,n0,n1,parts,m8,m11,m13,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,m27,df,bb,pcH208,p78uDgP78,zDgJ0,splitCl,rv644rr,det656rl,dy79rrl]
         ·rcases dy79rrr with dy79rrrl|dy79rrrr
          ·linarith only[n0,n1,nv,parts,y0,m8,m10,m11,m13,m14,m15,m26,tight249,cap249,Int.add_one_le_of_lt eighthPrice,fu,m27,df,m30,zDgP0,splitCl,det656rl,dy79rrrl]
          ·rcases pcH85 with pcH85l|pcH85r
           ·rcases poles with polesl|polesr
            ·rcases triZ78 with triZ78l|triZ78r
             ·linarith only[n0,n1,parts,m6,m8,m9,m11,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,m27,pcH208,p78uDgP78,rv644rr,pcH85l,triZ78l]
             ·linarith only[n0,n1,nv,parts,y0,m8,m9,m11,m13,m26,Int.add_one_le_of_lt a4,fu,m27,df,auxuDgPPa,zDgJ0,zDgP0,dy79rrrr,polesl,triZ78r]
            ·linarith only[n0,n1,parts,m8,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,ee69,fu,ss,m27,df,bb,pcH208,p78uDgP78,splitCl,det656rl,polesr]
           ·rcases poles with polesl|polesr
            ·linarith only[ee,n0,n1,nv,parts,m8,m11,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt nqFourPrice,fu,m27,df,pcH208,p78uDgP78,det656rl,dy79rrrr,pcH85r,polesl]
            ·linarith only[n0,n1,parts,m8,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,ee69,fu,ss,m27,df,bb,pcH208,p78uDgP78,splitCl,det656rl,polesr]
      ·linarith only[n0,n1,parts,m6,m8,m9,m12,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,m27,pcH208,p78uDgP78,splitCl,rv644rr,det656rr]
    ·rcases poles with polesl|polesr
     ·rcases det656 with det656l|det656r
      ·linarith only[n0,n1,parts,m6,m8,m9,m11,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,m27,pcH208,p78uDgP78,splitCl,rv644rr,det656l]
      ·rcases det656r with det656rl|det656rr
       ·rcases dy79 with dy79l|dy79r
        ·linarith only[n0,n1,parts,m6,m8,m11,m12,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,m27,pcH208,p78uDgP78,splitCl,det656rl,dy79l]
        ·rcases dy79r with dy79rl|dy79rr
         ·linarith only[ee,n0,n1,parts,m8,m11,m13,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,m27,df,p78uDgP78,auxuDgPPa,zDgJ0,splitCl,revr,polesl,det656rl,dy79rl]
         ·rcases dy79rr with dy79rrl|dy79rrr
          ·linarith only[ee,n0,n1,parts,m11,m13,m26,cxL,Int.add_one_le_of_lt haRootPrice,fu,m27,df,pcH208,p78uDgP78,auxuDgPPa,splitCl,rv644rr,revr,polesl,det656rl,dy79rrl]
          ·rcases dy79rrr with dy79rrrl|dy79rrrr
           ·linarith only[n0,n1,nv,parts,y0,m8,m10,m11,m13,m26,tight249,cap249,Int.add_one_le_of_lt eighthPrice,fu,m27,df,m30,zDgP0,splitCl,polesl,det656rl,dy79rrrl]
           ·linarith only[ee,n0,n1,parts,m8,m11,m13,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,m27,df,p78uDgP78,auxuDgPPa,zDgJ0,splitCl,revr,polesl,det656rl,dy79rrrr]
       ·linarith only[n0,n1,parts,m6,m8,m9,m11,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,m27,pcH208,p78uDgP78,splitCl,rv644rr,det656rr]
     ·linarith only[n0,n1,parts,m8,m9,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,ee69,fu,ss,m27,df,bb,pcH208,p78uDgP78,splitCl,polesr]
 ·rcases rev with revl|revr
  ·rcases poles with polesl|polesr
   ·rcases rv644 with rv644l|rv644r
    ·linarith only[n0,n1,parts,m6,m8,m9,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,ss,m27,df,pcH208,p78uDgP78,splitCr.1,splitCr.2,rv644l]
    ·rcases rv644r with rv644rl|rv644rr
     ·rcases det656 with det656l|det656r
      ·linarith only[n0,n1,parts,m8,m9,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,ss,m27,df,pcH208,p78uDgP78,splitCr.2,polesl,rv644rl,det656l]
      ·rcases det656r with det656rl|det656rr
       ·rcases dy79 with dy79l|dy79r
        ·linarith only[n0,n1,parts,m6,m8,m9,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,ss,m27,df,pcH208,p78uDgP78,splitCr.1,splitCr.2,dy79l]
        ·rcases dy79r with dy79rl|dy79rr
         ·linarith only[ee,n0,n1,nv,parts,m8,m9,m11,m13,m26,cxL,Int.add_one_le_of_lt nqFourPrice,fu,m27,df,bb,pcH208,p78uDgP78,splitCr.1,polesl,dy79rl]
         ·rcases dy79rr with dy79rrl|dy79rrr
          ·linarith only[n0,n1,parts,m9,m11,m13,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,m27,df,pcH208,p78uDgP78,auxuDgPPa,splitCr.1,splitCr.2,polesl,rv644rl,det656rl,dy79rrl]
          ·rcases dy79rrr with dy79rrrl|dy79rrrr
           ·linarith only[nz,n1,nv,parts,m8,m11,tight249,cap249,Int.add_one_le_of_lt eighthPrice,ee69,fu,m27,df,m30,splitCr.1,polesl,rv644rl,det656rl,dy79rrrl]
           ·linarith only[ee,n0,n1,nv,parts,m8,m9,m11,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt nqFourPrice,fu,m27,df,pcH208,p78uDgP78,splitCr.1,polesl,dy79rrrr]
       ·linarith only[n0,n1,parts,m8,m9,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,ss,m27,df,pcH208,p78uDgP78,splitCr.2,polesl,rv644rl,det656rr]
     ·rcases det656 with det656l|det656r
      ·linarith only[n0,n1,parts,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,ss,m27,df,bb,pcH208,p78uDgP78,splitCr.2,revl,polesl,rv644rr,det656l]
      ·rcases det656r with det656rl|det656rr
       ·rcases dy79 with dy79l|dy79r
        ·linarith only[n0,n1,parts,m6,m8,m9,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,ss,m27,df,pcH208,p78uDgP78,splitCr.1,splitCr.2,dy79l]
        ·rcases dy79r with dy79rl|dy79rr
         ·linarith only[ee,n0,n1,nv,parts,m8,m11,m13,m26,cxL,Int.add_one_le_of_lt nqFourPrice,fu,m27,df,bb,pcH208,p78uDgP78,splitCr.1,polesl,det656rl,dy79rl]
         ·rcases dy79rr with dy79rrl|dy79rrr
          ·linarith only[ee,n0,n1,parts,m11,m13,m26,cxL,Int.add_one_le_of_lt haRootPrice,fu,m27,df,pcH208,p78uDgP78,auxuDgPPa,splitCr.2,revl,polesl,rv644rr,det656rl,dy79rrl]
          ·rcases dy79rrr with dy79rrrl|dy79rrrr
           ·linarith only[nz,n1,nv,parts,m8,m11,m13,tight249,cap249,Int.add_one_le_of_lt eighthPrice,ee69,fu,df,m30,bb,splitCr.1,splitCr.2,revl,polesl,dy79rrrl]
           ·linarith only[ee,n0,n1,nv,parts,m8,m11,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt nqFourPrice,fu,m27,df,pcH208,p78uDgP78,splitCr.1,polesl,det656rl,dy79rrrr]
       ·linarith only[n0,n1,parts,m9,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,ss,df,bb,pcH208,p78uDgP78,splitCr.2,revl,polesl,rv644rr,det656rr]
   ·linarith only[n0,n1,parts,m8,m9,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,ee69,fu,ss,m27,df,bb,pcH208,p78uDgP78,splitCr.1,polesr]
  ·rcases rv644 with rv644l|rv644r
   ·linarith only[n0,n1,parts,m6,m8,m9,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,ss,m27,df,pcH208,p78uDgP78,splitCr.1,splitCr.2,rv644l]
   ·rcases rv644r with rv644rl|rv644rr
    ·linarith only[ee,n0,n1,parts,m6,m8,m9,m11,m13,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,m27,pcH208,p78uDgP78,zDgJ0,splitCr.1,revr,rv644rl]
    ·rcases det656 with det656l|det656r
     ·linarith only[ee,n0,n1,parts,m8,m11,m13,m14,m15,m26,cxL,Int.add_one_le_of_lt nqFourPrice,fu,ss,m27,df,bb,p78uDgP78,zDgJ0,splitCr.2,rv644rr,det656l]
     ·rcases det656r with det656rl|det656rr
      ·rcases dy79 with dy79l|dy79r
       ·linarith only[n0,n1,parts,m6,m8,m11,m13,m14,m15,cxL,Int.add_one_le_of_lt eighthPrice,Int.add_one_le_of_lt haRootPrice,fu,ss,m27,df,pcH208,p78uDgP78,splitCr.1,splitCr.2,det656rl,dy79l]
       ·rcases dy79r with dy79rl|dy79rr
        ·linarith only[ee,n0,n1,parts,m8,m11,m13,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,m27,df,bb,pcH208,p78uDgP78,zDgJ0,splitCr.1,revr,det656rl,dy79rl]
        ·rcases dy79rr with dy79rrl|dy79rrr
         ·linarith only[ee,n0,n1,parts,m8,m11,m13,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,m27,df,bb,pcH208,p78uDgP78,zDgJ0,splitCr.1,splitCr.2,det656rl,dy79rrl]
         ·rcases dy79rrr with dy79rrrl|dy79rrrr
          ·linarith only[nz,n1,nv,parts,m8,m11,m13,m14,m15,m26,tight249,cap249,Int.add_one_le_of_lt eighthPrice,ee69,fu,df,m30,bb,splitCr.1,splitCr.2,dy79rrrl]
          ·linarith only[ee,n0,n1,parts,m8,m11,m13,m14,m15,m26,Int.add_one_le_of_lt nqFourPrice,fu,m27,df,bb,pcH208,p78uDgP78,zDgJ0,splitCr.1,revr,det656rl,dy79rrrr]
      ·linarith only[n0,n1,parts,m8,m9,m12,m13,m14,m15,m26,cxL,fu,ss,df,bb,pcH208,p78uDgP78,zDgJ0,splitCr.2,rv644rr,det656rr]
theorem mJL{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (n0:0<=n₀)
 (nv:0<=v)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (m26:524288+4*v<=r+k+3*p)
 (uADBB:0<=281506349797+-1000000*t+1080019*v+124132*z+-2149203*n₀+-1074423*n₁)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj3:1000000*t+2244772*n₀+1122289*n₁-1101832*v-109671*z+128*E<285150*1000000)
 (obj8:1000000*t+2276421*n₀+1138094*n₁-1113172*v-105408*z+125*E<286466*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (df:d<=fo)
 (m30:0<=6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH210:0<=-29360128+320*p+-16*o+4*r+-2*j+12*y+32*d+16*P+3*b+-144*v+-52*Zz+-16*z+-100*n₁+19*a+3*h+68*k+16*e)
 (p79uDgQ0:0<=-71303168+960*p+-576*v+-64*z+-448*n₁+64*a+144*k+84*r+64*j+128*P+17*b+-136*Zz)
 (bNy:0<=-4194304+44*p-32*v-4*z-12*n₁+4*a+8*k+4*r+4*j+8*P+b-8*Zz)
 :False:=by
 rcases comp with comp|comp
 ·linarith only[ee,n0,nv,m8,m9,m11,m14,m15,comp,m26,uADBB,fu,Int.add_one_le_of_lt obj3,pcH8,pcH18,m27,m30,bb,p79uDgQ0,bNy]
 ·rcases Bk with Bk|Bk
  ·linarith only[ee,n0,m8,m9,m11,m14,m15,comp,Bk,m26,fu,Int.add_one_le_of_lt obj3,Int.add_one_le_of_lt obj8,pcH8,pcH18,m27,m30,bb,pcH210,p79uDgQ0,bNy]
  ·linarith only[ee,n0,nv,m8,m11,m14,m15,comp,Bk,m26,fu,ss,Int.add_one_le_of_lt obj3,Int.add_one_le_of_lt obj8,pcH8,pcH18,df,m30,bb,p79uDgQ0,bNy]
theorem mJM{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (n0:0<=n₀)
 (n1:0<=n₁)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m12:2*o+c+3<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (m26:524288+4*v<=r+k+3*p)
 (den:fo<=d+2*u)
 (a4:1000000*t+2294668*n₀+1147192*n₁-1103801*v-96674*z<288648000000)
 (cxL:0<=283268068882+-1000000*t+1059403*v+116374*z+-2170494*n₀+-1085083*n₁)
 (nqFourPrice:1000000*t+2282276*n₀+1140995*n₁-1098913*v-99221*z+95*E<287865304889)
 (pcH212:0<=291073285075+-1000000*t+1087569*v+89769*z+-2308008*n₀+-1153875*n₁)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (df:d<=fo)
 (p7b:0<=4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH209:0<=-6291456+131*p+-6*o+-1*r+-6*j+4*y+22*d+6*P+-152*v+-44*Zz+-10*z+-15*n₁+11*a+h+38*k+6*e)
 (ct_price77DgR:0<=17*p+-1*z+-6*n₁+a+2*k+2*e+-2*o+2*r+-2*j+y+8*u+4*d+3*P+4*fo+-3145728)
 :False:=by
 rcases comp with comp|comp
 ·linarith only[ee,n0,n1,m8,m9,m11,m12,m14,m15,comp,den,Int.add_one_le_of_lt a4,Int.add_one_le_of_lt nqFourPrice,ee69,fu,ss,pcH8,pcH18,m27,pcH209,ct_price77DgR]
 ·rcases Bk with Bk|Bk
  ·linarith only[ee,n0,n1,m8,m9,m11,m14,m15,comp,Bk,den,Int.add_one_le_of_lt a4,Int.add_one_le_of_lt nqFourPrice,ee69,fu,ss,pcH8,pcH18,m27,pcH209,ct_price77DgR]
  ·linarith only[n0,m8,m9,m11,m14,m15,comp,Bk,m26,cxL,pcH212,ee69,fu,ss,pcH8,pcH18,df,p7b,bb,pcH209,ct_price77DgR]
theorem mJN{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz:ℤ}
 (n0:0<=n₀)
 (n1:0<=n₁)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m12:2*o+c+3<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (m26:524288+4*v<=r+k+3*p)
 (den:fo<=d+2*u)
 (cxL:0<=283268068882+-1000000*t+1059403*v+116374*z+-2170494*n₀+-1085083*n₁)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (df:d<=fo)
 (p7b:0<=4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH210:0<=-29360128+320*p+-16*o+4*r+-2*j+12*y+32*d+16*P+3*b+-144*v+-52*Zz+-16*z+-100*n₁+19*a+3*h+68*k+16*e)
 (pcH632:0<=16*p+-16*v+-4*z+5*a+1*h+4*k+-2*j+4*y+8*u+4*d+4*fo+-8*Zz)
 (pcH1912:0<=-6291456+131*p-152*v-10*z-15*n₁+11*a+h+38*k+6*e-6*o-r-6*j+4*y+22*d+6*P-44*Zz)
 (ct_price77DgS:0<=16*p+-16*v+-2*z+3*a+h+4*k+2*e+-2*o+-2*r+-2*j+4*y+6*u+7*d+2*P+3*fo+-6*Zz+-2097152)
 (zDgJ0:0<=4*p-4*v-z+a+k+d+P-2*Zz)
 :False:=by
 rcases comp with compl|compr
 ·rcases Bk with poll|polr
  ·linarith only[n0,n1,m8,m9,m11,m14,m15,m26,den,cxL,fu,pcH8,pcH18,m27,pcH210,pcH632,pcH1912,ct_price77DgS,zDgJ0,compl,poll]
  ·linarith only[n0,n1,m8,m9,m11,m12,m14,m15,m26,cxL,fu,ss,pcH8,pcH18,df,p7b,bb,pcH632,ct_price77DgS,compl,polr]
 ·rcases Bk with poll|polr
  ·linarith only[n0,n1,m8,m9,m11,m14,m15,m26,den,cxL,fu,pcH8,pcH18,m27,pcH210,pcH632,pcH1912,ct_price77DgS,zDgJ0,compr,poll]
  ·linarith only[n0,n1,m8,m9,m11,m14,m15,m26,cxL,ee69,fu,ss,pcH8,pcH18,df,p7b,bb,ct_price77DgS,zDgJ0,compr,polr]
theorem mJO{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (n0:0<=n₀)
 (n1:0<=n₁)
 (nv:0<=v)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (Bk:e<=k\/e<=2*a+4*r)
 (m26:524288+4*v<=r+k+3*p)
 (cxL:0<=283268068882+-1000000*t+1059403*v+116374*z+-2170494*n₀+-1085083*n₁)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (df:d<=fo)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH216:0<=-12582912+144*p+-4*o+-8*r+10*j+20*y+12*d+8*P+2*b+-96*v+-40*Zz+-8*z+12*n₁+13*a+5*h+36*k+4*e)
 (pcH217:0<=-20971520+240*p+-8*o+8*r+-2*j+12*y+40*d+28*P+3*b+-192*v+-68*Zz+-24*z+-36*n₁+27*a+3*h+64*k+8*e)
 (ct_price77DgT:0<=20*p+-24*v+-1*z+a+6*k+2*j+-8*Zz)
 (p79uDgT0:0<=-8388608+56*p+-48*v+-4*z+-12*n₁+6*a+2*h+12*k+4*e+-4*o+-4*r+8*y+12*d+4*P+1*b+-8*Zz+-4*E)
 (auxuDgTTa:0<=0+8*p-8*v-z+a+2*k+2*j-2*d+2*P-4*Zz)
 (auxuDgTTb:0<=0+4*p-4*v-z+a+k+d+P-2*Zz)
 (g_new6800000:10000000000*t+22495389151*n₀+11246434167*n₁-10897119515*v-1038770340*z<2864771466851823)
 :False:=by
 rcases Bk with poll|polr
 ·linarith only[ee,n0,n1,nv,m8,m9,m11,m14,m15,m26,fu,pcH8,pcH18,m27,pcH216,pcH217,ct_price77DgT,p79uDgT0,auxuDgTTa,auxuDgTTb,Int.add_one_le_of_lt g_new6800000,poll]
 ·linarith only[ee,n0,n1,nv,m8,m9,m11,m14,m15,cxL,fu,ss,pcH8,pcH18,df,bb,p79uDgT0,auxuDgTTa,auxuDgTTb,Int.add_one_le_of_lt g_new6800000,polr]
theorem mJP{t p v z n₀ n₁ a h k e c o r j y u d P b Zz E:ℤ}
 (ee:0<=E)
 (za:z<=a)
 (n0:0<=n₀)
 (nv:0<=v)
 (m6:0<=u)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (ru:4*r<=b)
 (tight249:0<=324779000+-1000*t+-1317*n₀+-1317*n₁+1145*v)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (obj7:1000000*t+2460846*n₀+1230349*n₁-1146553*v-75293*z+144*E<298224*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH218:0<=-2097152+32*p+-2*o+-2*r+2*j+4*y+2*d+2*P+-32*v+-10*Zz+-2*z+-8*n₁+3*a+h+8*k+2*e)
 (p78uDgU0:0<=24*p+-16*v+-8*n₁+4*k+4*r+4*d+4*P+b+-4194304)
 :False:=by
 linarith only[ee,za,n0,nv,m6,m9,m11,m14,m15,ru,tight249,ee69,fu,Int.add_one_le_of_lt obj7,pcH8,pcH18,m27,bb,pcH218,p78uDgU0]
theorem mJQ{t p v z n₀ n₁ a h k e c o r j y u d P fo b Zz E:ℤ}
 (ee:0<=E)
 (zt:z<=t)
 (n0:0<=n₀)
 (m6:0<=u)
 (m8:a<=t)
 (m9:h+2<=t)
 (m11:k+c+5<=2*t)
 (m14:2097152-b-4*u<=4*Zz)
 (m15:4*u+2*d<=j)
 (comp:e<=o+t-4\/e<=2*o+2*c-2)
 (Bk:e<=k\/e<=2*a+4*r)
 (m26:524288+4*v<=r+k+3*p)
 (cap249:0<=299639+-1*E+-3*v)
 (SP9002:0<=-1155390593+3280*t+5404*v+126*E\/0<=-20061409+126*E\/0<=306618607974773-1000000000*t-2515587737*n₀-1257721869*n₁+1097925405*v-7185745*E+59042735*z)
 (ee69:e<=2*t+c-5)
 (fu:b-t+a-4*c+4<=0)
 (ss:4*(a+r+fo-j-y-t)+2*o+c+7<=0)
 (obj0:1000000*t+2436490*n₀+1218181*n₁-1087331*v-67688*z<300866*1000000)
 (obj1:1000000*t+2490636*n₀+1245221*n₁-1108016*v-63613*z<303531*1000000)
 (obj10:1000000*t+2434298*n₀+1217079*n₁-1122903*v-74742*z+31034*E<297478*1000000)
 (obj18:1000000*t+2418879*n₀+1209322*n₁-1118652*v-76475*z+30003*E<296536*1000000)
 (pcH8:0<=-1*p+n₀+n₁)
 (pcH18:0<=o+-1*j+-2*y)
 (m27:2*P+j+1<=a+h)
 (df:d<=fo)
 (m30:0<=6*(k-4*v)-4*(1048576+o-e)-2*Zz+a+11*d-4*j-z+28*p-6*n₁+3*P)
 (poles:2097152-b-2*(fo-d)<=4*Zz\/524288-r-u<=Zz)
 (p7b:0<=4*(k-4*v)-(1048576+o-e)-4*Zz+a+3*d-j-z+14*p+P)
 (bb:4*(P+r-y-t)+2*o+c+11<=0)
 (pcH221:0<=-6291456+32*p+-6*o+6*j+2*d+14*P+-20*v+-4*Zz+-2*z+-4*a+5*k+6*e)
 (zDgV0:0<=7*p-8*v+a+2*k+j+2*P-4*Zz)
 :False:=by
 rcases comp with compl|compr
 ·linarith only[ee,n0,m8,m9,m11,m14,m15,m26,fu,Int.add_one_le_of_lt obj0,Int.add_one_le_of_lt obj1,Int.add_one_le_of_lt obj10,pcH8,pcH18,m27,p7b,bb,pcH221,zDgV0,compl]
 ·rcases Bk with poll|polr
  ·rcases poles with polesl|polesr
   ·rcases SP9002 with SP9002l|SP9002r
    ·linarith only[ee,n0,m6,m8,m9,m11,m14,m15,m26,fu,ss,Int.add_one_le_of_lt obj0,Int.add_one_le_of_lt obj18,pcH8,pcH18,m27,df,p7b,pcH221,compr,poll,SP9002l]
    ·rcases SP9002r with SP9002rl|SP9002rr
     ·linarith only[zt,n0,m8,m9,m11,m14,m15,m26,cap249,fu,ss,Int.add_one_le_of_lt obj10,pcH8,pcH18,m27,m30,pcH221,zDgV0,compr,poll,polesl,SP9002rl]
     ·linarith only[ee,n0,m8,m9,m11,m14,m15,m26,fu,ss,Int.add_one_le_of_lt obj1,pcH8,pcH18,m27,m30,p7b,pcH221,zDgV0,compr,poll,polesl,SP9002rr]
   ·linarith only[ee,n0,m8,m9,m11,m14,m15,ee69,fu,Int.add_one_le_of_lt obj0,Int.add_one_le_of_lt obj10,Int.add_one_le_of_lt obj18,pcH8,pcH18,m27,p7b,bb,pcH221,zDgV0,compr,polesr]
  ·rcases poles with polesl|polesr
   ·rcases SP9002 with SP9002l|SP9002r
    ·linarith only[ee,n0,m11,m14,m15,m26,fu,ss,Int.add_one_le_of_lt obj0,Int.add_one_le_of_lt obj18,pcH8,pcH18,df,p7b,bb,pcH221,zDgV0,compr,polr,polesl,SP9002l]
    ·rcases SP9002r with SP9002rl|SP9002rr
     ·linarith only[zt,n0,m8,m9,m11,m26,cap249,fu,ss,Int.add_one_le_of_lt obj10,pcH8,pcH18,m27,m30,bb,pcH221,zDgV0,compr,polr,polesl,SP9002rl]
     ·linarith only[ee,n0,m9,m11,m14,m15,m26,fu,ss,Int.add_one_le_of_lt obj1,pcH8,pcH18,m27,m30,p7b,bb,pcH221,zDgV0,compr,polr,polesl,SP9002rr]
   ·linarith only[ee,n0,m8,m9,m11,m14,m15,ee69,fu,Int.add_one_le_of_lt obj0,Int.add_one_le_of_lt obj10,Int.add_one_le_of_lt obj18,pcH8,pcH18,m27,p7b,bb,pcH221,zDgV0,compr,polesr]
end ProximityPrize.SubmissionBinaryLower.ujG
