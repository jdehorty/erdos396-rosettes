import PrimeCircle.Twists
import Main


/-! # Supply Dirichlet nonvanishing from the compact proof by Alpöge and Claude -/
namespace PrimeCircle

theorem available : ZeroFree := LFunction_ne_zero_of_half_lt_re
theorem prime_estimates : Chowla.PrimeControl := control available

end PrimeCircle
#print axioms LFunction_ne_zero_of_half_lt_re
#print axioms PrimeCircle.available
#print axioms PrimeCircle.prime_estimates
