import Mathlib.Tactic.Linarith
namespace ProximityPrize.SubmissionBinaryLower
set_option maxHeartbeats 9000000 in
theorem gapBill51 (t n m v b u z i J l gap hG off τ E tags h:ℤ)
    (hn:0 ≤ n)
    (hm:0 ≤ m)
    (hv:0 ≤ v)
    (hu:0 ≤ u)
    (hi:0 ≤ i)
    (hJ:0 ≤ J)
    (hl:0 ≤ l)
    (hgap:0 ≤ gap)
    (hhG:0 ≤ hG)
    (hoff:0 ≤ off)
    (hE:0 ≤ E)
    (du:u ≤ b)
    (jG:J ≤ hG)
    (gT:hG ≤ z)
    (lm:l ≤ n)
    (cap:12*b+3*u+18*z+18*i+11*v+5*J+5*hG+E ≤ 7*t-2097166+8*(n+m))
    (wide:12*b+3*u+18*z+18*i+10*v+off+5*J+5*hG+E ≤ 7*t-2097166+8*(n+m))
    (tail:1000000*t+2417031*n+1208394*m-1109437*v-74473*τ+23848*(tags-v) ≤ 280020000000)
    (pole:τ+4*z+4*i ≤ t)
    (badGraph:1352000000*(z-hG)+5160000000000+12460000000*gap+2783000000*J+200000000*(m-J-E) ≤ 325223020740072-1085524375*t-3997480318*n-1214000000*m+1302626789*v+7000000*(n+m+v)+8223387500*b+9665000000*z+8578710000*i+1086000000*u+8451200000*(320+l+J))
    (parG:gap ≤ b)
    (short:1000*t+1310*(2*n+m) ≤ 302400759+1195*v)
    (pulse:100000000*t+165490000*n+130230000*m+84298*(5224*l+6640*b-5312*gap)+241260000*J+150200000*z+165600000*i ≤ 30239150000000+120220000*v+415600000*b)
    (hh:0 ≤ h)
    (hit:h+J ≤ m)
    (alt:1352000000*(z-hG)+5160000000000+12460000000*gap+2783000000*J+200000000*(m-J-E) ≤ 325223020740072-1085524375*t-3997480318*n-1214000000*m+1302626789*v+7000000*(n+m+v)+8223387500*b+9665000000*z+8578710000*i+1086000000*u+8451200000*(320+l+J)+1775430000*m-3000000000*(m-J-h))
    : 285000 ≤ t ∧
    t ≤ 309126 ∧
    b+z ≤ 1800 ∧
    i ≤ 1000 ∧
    2*(408*(22*(n+J)+8*(u+hG)+z+5)+2400*v+168*off+2400*i+100000)+661491969+18984*b+49309*z+21385*i ≤ 2281*t+22272*z+2*(2280*z+720*hG+600*u+2286*n+580*m+3412*J)+17952*(n-l-20)+13872*(gap-20) ∧
    22*(n+J)+8*(u+hG)+z+5 ≤ 39800 ∧
    22*(n+J)+8*(u+hG)+z+5+t+4*n+2*m+2*J+4*b+u+z ≤ 362163 ∧
    2400*t+62400*n+13320*m+51042*b+51042*z+30281*i+36200*J < 805501425+36200*n+51042*(gap-20)+21720*(h-50) ∧
    98000*t+217438*n+155720*m+2000*tags < 29668409600+148000*v+94500*b+148500*z+120250*i+19000*u+160000*J+61700*(h-50) ∧
    101385*t+246478*n+165208*m+2000*tags < 30707184400+148000*v+66000*b+120000*z+113795*i+19000*u+160000*J+81270*(h-50) ∧
    t+2*n+m ≤ 362163:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_ ⟩
  · linarith only [hn,hv,hu,hi,hJ,hgap,hhG,hoff,hE,gT,lm,wide,badGraph,pulse]
  · linarith only [hn,hu,hi,hJ,hl,hgap,hhG,hE,gT,cap,badGraph,pulse,hh,hit]
  · linarith only [hn,hv,hu,hi,hJ,hhG,hE,gT,cap,short,hh,hit]
  · linarith only [hn,hv,hu,hJ,hl,hhG,hE,gT,cap,badGraph,parG,pulse,hit,alt]
  · linarith only [hv,hi,hJ,hl,hoff,hE,du,jG,gT,lm,wide,badGraph,short,pulse]
  · linarith only [hv,hi,hl,hgap,hhG,hE,du,jG,gT,cap,badGraph,pulse,hit,alt]
  · linarith only [hv,hi,hl,hgap,hhG,hE,du,jG,gT,cap,badGraph,pulse,hh,hit]
  · linarith only [hn,hv,hu,hi,hJ,hl,hhG,hE,gT,cap,short,pulse,hh,alt]
  · linarith only [hm,hv,hu,hi,hJ,hl,hgap,hhG,hoff,gT,lm,wide,tail,pole,badGraph,pulse,alt]
  · linarith only [hv,hu,hi,hJ,hl,hgap,hhG,hoff,hE,gT,lm,wide,tail,pole,pulse,hh,alt]
  · linarith only [hn,hu,hi,hJ,hl,hgap,hhG,hE,gT,cap,badGraph,pulse,hh,hit]
end ProximityPrize.SubmissionBinaryLower
