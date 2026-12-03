# On the lifting of quadratic cycles

Let $f_c(x)=x^2+c$, and let $a$ have exact period $n$ modulo $p$. Set

```math
 M=\partial_x f_c^n(a)\bmod p,\qquad
 R=\partial_c f_c^n(a)\bmod p,\qquad
 T=(f_c^n(a)-a)/p\bmod p.
```

Every return modulo $p^2$ reduces to a return modulo $p$, so its length is divisible by $n$. For $x=a+pb$ and parameter $c+pv$, the return on $b$ is $b\mapsto T+Mb+Rv$. This follows by iterating the square-zero identity $(x+pb)^2=x^2+2pxb$ modulo $p^2$. When $M=1$, the exact period is $n$ if $T+Rv=0$, and $np$ otherwise. When $R\ne0$, precisely one parameter lift gives period $n$. At a point of exact period $n$, all the factors from proper divisors of $n$ are units. Thus $M=1$ and $R=0$ make both first derivatives of the $n$-th dynatomic polynomial vanish. [DesJardins and Zieve](https://arxiv.org/abs/math/0103046) · [Doyle et al.](https://arxiv.org/abs/1703.04172)

## A six-cycle

For the quadratic map with parameter $6033011$, the point $7165658$ has exact period $6$ modulo $8029187$, multiplier one, and parameter derivative zero. Its first-return displacement is $2127075$ modulo $8029187$. Thus every first-order lift of this point and parameter has exact period $48175122$ modulo $8029187^2$.

Lean verifies the return law and the exact period dichotomy, including this instance.
