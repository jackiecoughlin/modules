functor BignumFn(structure N : NATURAL) :> BIGNUM =
  struct 

    (* A sign is either positive or negative *)
    datatype sign = POS | NEG   

    (* A big int is either 0 or (s * m), where s is a sign and m is a 
       natural num.
    *
    *  Invariants on our representation:
    *   In values of the form ZERO,
    *     - there are no invariants to maintain
    *   In values of the form SIGN_NAT (s, m),
    *     - m cannot be zero   
    *     - m follows all natural number invariants
    *)
    datatype bigint = BIG_ZERO 
                    | SIGN_NAT of sign * N.nat 

    exception BadDivision 

    val /+/ = N./+/  
    val /-/ = N./-/
    val /*/ = N./*/
    infix 6 /+/ /-/
    infix 7 /*/

    (* converts a nonnegative machine integer into a big int *) 
    fun ofInt 0 = BIG_ZERO 
      | ofInt n = 
          if n > 0 then 
            SIGN_NAT (POS, N.ofInt n)
          else 
            let val num = ~1 * (n + 1) 
                val nat_num = N.ofInt num /+/ N.ofInt 1
            in  SIGN_NAT (NEG, nat_num)
            end

    (* negated n returns the negated version of the given big int *)
    fun negated BIG_ZERO = BIG_ZERO 
      | negated (SIGN_NAT (POS, m)) = SIGN_NAT (NEG, m)
      | negated (SIGN_NAT (NEG, m)) = SIGN_NAT (POS, m)  

    infix 6 <+> <->   
    infix 7 <*> sdiv

    (* Addition on two big ints x and y *)
    fun n <+> BIG_ZERO = n    
      | BIG_ZERO <+> n = n
      | (SIGN_NAT (POS, m1)) <+> (SIGN_NAT (POS, m2)) = 
          SIGN_NAT (POS, m1 /+/ m2)    
      | (SIGN_NAT (NEG, m1)) <+> (SIGN_NAT (NEG, m2)) = 
          SIGN_NAT (NEG, m1 /+/ m2)
      | (SIGN_NAT (POS, m1)) <+> (SIGN_NAT (NEG, m2)) = 
          (case N.compare (m1, m2)
            of EQUAL => BIG_ZERO
             | GREATER => SIGN_NAT (POS, m1 /-/ m2)
             | LESS => SIGN_NAT (NEG, m2 /-/ m1) )
      | (SIGN_NAT (NEG, m1)) <+> (SIGN_NAT (POS, m2)) = 
          (SIGN_NAT (POS, m2)) <+> (SIGN_NAT (NEG, m1))

    (* Subtraction on two big ints x and y *)
    fun x <-> y = x <+> negated y

    (* Multiplication on two big ints x and y *)
    fun (SIGN_NAT (s1, m1)) <*> (SIGN_NAT (s2, m2)) = 
          let val product = SIGN_NAT (POS, m1 /*/ m2) 
          in if s1 = s2 then product
             else negated product
          end 
      | _ <*> _ = BIG_ZERO

    (* Compare two big ints x and y *) 
    fun compare (BIG_ZERO, BIG_ZERO) = EQUAL 
      | compare (SIGN_NAT (POS, m1), SIGN_NAT (POS, m2)) = N.compare (m1, m2) 
      | compare (SIGN_NAT (NEG, m1), SIGN_NAT (NEG, m2)) = N.compare (m2, m1) 
      | compare (SIGN_NAT (POS, _), _) = GREATER
      | compare (SIGN_NAT (NEG, _), _) = LESS 
      | compare (_, SIGN_NAT (POS, _)) = LESS 
      | compare (_, SIGN_NAT (NEG, _)) = GREATER 

    (* sdiv (n, d) nonnegative bigint n by nonnegative machine integer d
       using short division. The return value is a record of the form

         { quotient = q, remainder = r}

       where q and r satisfy these laws:

        n == q /*/ ofInt d /+/ ofInt r
        0 <= r < d

       Given a negative n or d <= 0, sdiv (n, d) raises BadDivision.
    *)
    fun BIG_ZERO sdiv d = 
          if d <= 0 then raise BadDivision
          else { quotient = BIG_ZERO, remainder = 0 }    
      | (SIGN_NAT (NEG, _)) sdiv _ = raise BadDivision
      | (SIGN_NAT (POS, m)) sdiv d =
          let val { quotient = q, remainder = r } = 
            (N.sdiv (m, d)) handle N.BadDivisor => raise BadDivision 
          in  { quotient = SIGN_NAT (POS, q), remainder = r }
          end  

    (* toString n returns a string giving the natural
       representation of n in the decimal system.  If n is
       negative, toString should use the conventional minus sign "-".

       And when toString returns a string containing two or more digits,
       the first digit must not be zero.
    *)
    fun toString BIG_ZERO = "0"
      | toString (SIGN_NAT (s, m)) =
          let val decimal_str = map (fn (d) => Int.toString d) (N.decimal m) 
              val str = concat decimal_str
          in  if s = POS then str else "-" ^ str
          end

  end 