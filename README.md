# formal-verification-mod-exp


In cryptography, modular exponentiation is a fundamental operation used in protocols such as the Diffie–Hellman key exchange. A direct implementation based on the mathematical definition, which repeatedly multiplies the base, is computationally inefficient for large exponents. Instead, practical implementations use the Binary Square-and-Multiply algorithm, which computes modular exponentiation efficiently in logarithmic time with respect to the exponent.

This repository contains a formal verification that these two methods are equivalent. We first define the Binary Square-and-Multiply algorithm as a recursive function over Rocq's `positive` datatype. We then prove that this implementation computes the same result as the mathematical definition of modular exponentiation. Because the recursive function carries auxiliary variables whose values change during the computation, we first establish a more general lemma stating the correctness of the algorithm for arbitrary values of these variables. The main theorem then follows as a special case of this lemma.
