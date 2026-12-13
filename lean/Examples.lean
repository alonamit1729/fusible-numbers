import Results
open ENX.Scan
-- Check actual execution independently of the theorem statements.
#guard [(-1:Rat),0,1/2,1,17/16,9/8,5/4,7/8,1/3,5/3,2].map member ==
  [false,true,true,true,false,true,true,true,false,false,true]
#guard [(-1:Rat),0,1/2,1,17/16,9/8,5/4,7/8,1/3,5/3,2].map weak ==
  [0,0,1/2,1,9/8,9/8,5/4,7/8,1/2,427/256,2]
#guard [(-1:Rat),0,1/2,1,17/16,9/8,5/4,7/8,1/3,5/3,2].map strict ==
  [0,1/2,3/4,9/8,9/8,19/16,21/16,15/16,1/2,427/256,2049/1024]
#guard member (2^100+1/4)

namespace ENX.Ord
-- The canonical sequence of omega has entry t, not t+1.
example : down 5 (tower 1) = nat 5 := rfl
-- At a power with limit exponent, descend inside that exponent.
example : down 5 (tower 2) = pow (nat 5) := rfl
-- Removing a copy at the right leaves the other copies intact.
example : down 5 (node (nat 2) 2 z) = node (nat 2) 1 (node (nat 1) 4 z) := rfl
example : down 5 (node (nat 2) 2 (nat 3)) = node (nat 2) 2 (nat 2) := rfl
example : fast (nat 2) 3 = 24 :=
  (fast_eq two_ok (by decide : 0 < 3)).trans (F_two 3 (by decide))
end ENX.Ord
