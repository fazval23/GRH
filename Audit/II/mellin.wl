ClearAll["Global`*"];
(* t = n/P. The integration bounds reverse and dP/P becomes dt/t. *)
jac = ((p^(-1/2) (n/p)^(-1/2-I u) p^(1/2-s)/p) /. p -> n/t) (-D[n/t,t]);
power = FullSimplify[jac/(n^(-s) t^(s-1/2-I u)/t), n>0 && t>0];
energy = FullSimplify[Exp[v] (Exp[v])^(-2 b) / Abs[Exp[(1/2-b-I g) v]]^2,
                      Element[{v,b,g},Reals]];
gap = Reduce[1/2<a<b<1 && 2 a-1-2 b >= -1,{a,b},Reals];
(* Scalar Cauchy weight, h -> 0 from above. *)
cs = Integrate[p^(-1-2 h),{p,2,Infinity},Assumptions->h>0];
csLimit = Limit[FullSimplify[h Sqrt[cs],h>0], h->0,Direction->"FromAbove"];
(* Model of a projected pole, with and without damping by P^(-r). *)
polar = Integrate[-m q p^(-1-h),{p,2,Infinity},Assumptions->h>0];
damped = Integrate[-m q p^(-1-h-r),{p,2,Infinity},Assumptions->h>0 && r>0];
poleLimit = Limit[Cancel[h polar],h->0,Direction->"FromAbove"];
dampedLimit = Limit[h damped,h->0,Direction->"FromAbove",Assumptions->r>0];
mass = Integrate[m^2 q/p,{p,2,x},Assumptions->x>2];
finiteMass = Integrate[m^2 q p^(-1-2 r),{p,2,Infinity},Assumptions->r>0];
(* Ratio squared in Cauchy for the damped model. *)
ratio = FullSimplify[damped^2/(q finiteMass cs),m>0 && q>0 && r>0 && h>0];
failure = Reduce[h>0 && r>0 && 4 h r > (h+r)^2,{h,r},Reals];
(* A vanishing bilinear pairing need not imply zero projected residue. *)
vec = {1,I};
projection = {vec.vec,vec.Conjugate[vec]}/2;
tests = {power==1,energy==1,gap===False,cs==2^(-2 h)/(2 h),csLimit==0,
         poleLimit==-m q,dampedLimit==0,mass==m^2 q Log[x/2],
         finiteMass==m^2 q 2^(-2 r)/(2 r),ratio==4 h r/(h+r)^2,
         failure===False,projection=={0,1}};
{Map[FullSimplify,tests],
 {power,energy,gap,cs,csLimit,poleLimit,dampedLimit,mass,finiteMass,ratio,failure,projection}}
