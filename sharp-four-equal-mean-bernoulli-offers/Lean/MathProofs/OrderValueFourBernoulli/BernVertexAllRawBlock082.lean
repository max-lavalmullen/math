import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r111011100000 : BernAllVtxCert := (.splitE (.splitP (.vertex 922222591) (.splitQ (.vertex 1459092479) (.vertex 385348607))) (.splitP (.splitQ (.vertex 1727528447) (.vertex 653784575)) (.splitQ (.vertex 1190656511) (.vertex 1995964415))))
theorem AllVertexPart_r111011100000 : eq4AllCover ⟨⟨211106232532992,246290604621824⟩,⟨211106232532992,246290604621824⟩,⟨211106232532992,246290604621824⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111011100000 _ (by decide +kernel)
#print axioms AllVertexPart_r111011100000
private def cert_AllVertexPart_r1110111000010 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 1995964415) (.vertex 4294967295)) (.splitZ (.vertex 846723071) (.vertex 3145725951))) (.splitQ (.splitZ (.vertex 1425275903) (.vertex 3724278783)) (.splitZ (.vertex 510915583) (.vertex 2575037439))))
theorem AllVertexPart_r1110111000010 : eq4AllCover ⟨⟨211106232532992,228698418577408⟩,⟨211106232532992,246290604621824⟩,⟨211106232532992,246290604621824⟩,⟨35184372088832,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110111000010 _ (by decide +kernel)
#print axioms AllVertexPart_r1110111000010
end FourBernoulliIntervals
